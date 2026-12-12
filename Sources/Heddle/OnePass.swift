/// Captures without a thread list, when one thread suffices — heddle's
/// onepass.lisp (RE2's OnePass, Rust's onepass DFA), lazily.
///
/// A match whose span is known, or that is anchored, wants its groups. Most
/// such patterns, like `^(\d{4})-(\d{2})$`, never have two consuming threads
/// alive that agree on the next character: the next character alone decides
/// which way the match goes. Then a match is one state per character and a
/// fixed list of row writes per step; nothing is closed over and nothing is
/// copied per thread.
///
/// A state is the closure of one NFA state, walked as the Pike VM walks it
/// (priority order, the (state, K) dedup, the empty-iteration rule), and its
/// step on each alphabet class is cached the first time a match takes it. At
/// each character the consuming entries ahead of the first accept are
/// tested: one passing, the match takes it; none, the match ends; two or
/// more, this input is not one-pass here, and the caller asks another engine.
///
/// Why it is the Pike VM's answer: with one consuming thread passing a step,
/// the Pike VM's next list is that thread's closure, and its row the
/// thread's row with the closure's writes applied. An accept ends a step,
/// dropping the entries after it; pinned, every thread has one start, so a
/// later accept replaces an earlier one. Outside a capture zone that is also
/// the backtracker's answer; in one, the caller does not ask this engine.
///
/// Row writes are recorded relative: the closure is walked from a row whose
/// cell i holds a marker for "cell i as it was", and each cell that comes out
/// holding "here" or another cell's marker is a write (cell, source).
struct OnePass {
    static let maxInsts = 4096
    static let budget = 4096
    /// A run that finds two threads competing this many times in a regex's
    /// first 64 runs says the pattern is not one-pass: stop asking.
    static let probeRuns = 64
    static let maxFallbacks = 8

    let program: Program
    let alphabet: Alphabet
    private let stride: Int
    private let width: Int
    private(set) var off = false
    private var runs = 0
    private var fallbacks = 0
    private var clears = 0

    // states: (NFA state, kind before) interned
    private var keys: [Int64: Int32] = [:]
    private var ids: [Int32] = []
    private var prevs: [SearchDFA.Kind] = []
    /// per state and class: the step, an index into `steps`; -1 not yet
    private var trans: [Int32] = []
    /// per state: what happens at the end of the input, a step; -1 not yet
    private var ends: [Int32] = []

    // The steps, flat (an array per field), so a run allocates nothing: a
    // step is whether a match ends before the character, with the writes
    // that make its row, and the one consuming entry taken — the next state,
    // -1 none (the match ends), -2 not one-pass — with its writes.
    private var stepNext: [Int32] = []
    private var stepAccept: [Int32] = []        // first write, or -1: no accept
    private var stepAcceptCount: [Int32] = []
    private var stepWrites: [Int32] = []
    private var stepWritesCount: [Int32] = []
    /// whether the step's writes may be made to the row in place: none reads
    /// a cell an earlier one wrote (%ONEPASS-IN-PLACE-P)
    private var stepInPlace: [Bool] = []
    private var writeCell: [Int32] = []
    private var writeSource: [Int32] = []        // -1: the position

    // the run's rows, kept
    private var current: [Int] = []
    private var old: [Int] = []
    private var bestRow: [Int] = []

    // the closure's scratch
    private var marks: [UInt32]
    private var generation: UInt32 = 0
    private var row: [Int]
    private var emitted: [(state: Int, row: [Int])] = []
    private static let here = Int.max / 2

    init(program: Program, alphabet: Alphabet) {
        self.program = program
        self.alphabet = alphabet
        self.stride = program.loopDepth + 1
        self.width = 3 * (program.groupCount + 1)
        self.marks = Array(repeating: 0, count: program.insts.count * (program.loopDepth + 1))
        self.row = Array(repeating: 0, count: 3 * (program.groupCount + 1))
        if program.insts.count > OnePass.maxInsts { off = true }
    }

    private mutating func state(_ id: Int, _ prev: SearchDFA.Kind) -> Int32 {
        let key = Int64(id) << 8 | Int64(prev.rawValue)
        if let s = keys[key] { return s }
        if ids.count >= OnePass.budget {
            keys.removeAll(keepingCapacity: true); ids.removeAll(keepingCapacity: true)
            prevs.removeAll(keepingCapacity: true); trans.removeAll(keepingCapacity: true)
            ends.removeAll(keepingCapacity: true)
            stepNext.removeAll(keepingCapacity: true); stepAccept.removeAll(keepingCapacity: true)
            stepAcceptCount.removeAll(keepingCapacity: true); stepWrites.removeAll(keepingCapacity: true)
            stepWritesCount.removeAll(keepingCapacity: true); stepInPlace.removeAll(keepingCapacity: true)
            writeCell.removeAll(keepingCapacity: true); writeSource.removeAll(keepingCapacity: true)
            clears += 1
        }
        let s = Int32(ids.count)
        keys[key] = s
        ids.append(Int32(id)); prevs.append(prev)
        trans.append(contentsOf: repeatElement(-1, count: alphabet.count))
        ends.append(-1)
        return s
    }

    // MARK: - The closure, with relative row writes

    private func holds(_ a: Node.Anchor, prev: SearchDFA.Kind, next: UInt32?) -> Bool {
        let multiline = program.multiline
        switch a {
        case .start: return prev == .start
        case .end: return next == nil
        case .lineStart: return prev == .start || (multiline && prev == .newline && next != nil)
        case .lineEnd: return next == nil || (multiline && next == 0x0A)
        case .revLineStart: return next == nil || (multiline && prev != .start && next == 0x0A)
        case .revLineEnd: return prev == .start || (multiline && prev == .newline)
        case .wordBoundary, .nonWordBoundary:
            let before = prev == .word
            let after = next.map { UnicodeClasses.word.contains($0) } ?? false
            return a == .wordBoundary ? before != after : before == after
        }
    }

    private mutating func close(_ id: Int, prev: SearchDFA.Kind, next: UInt32?) {
        generation &+= 1
        if generation == 0 { for i in marks.indices { marks[i] = 0 }; generation = 1 }
        for i in 0..<width { row[i] = -2 - i }
        emitted.removeAll(keepingCapacity: true)
        add(id, k: 0, prev: prev, next: next)
    }

    private mutating func add(_ s: Int, k: Int, prev: SearchDFA.Kind, next: UInt32?) {
        let inst = program.insts[s]
        let emits: Bool
        switch inst {
        case .char, .accept: emits = true
        default: emits = false
        }
        let key = s * stride + (emits ? 0 : k)
        if marks[key] == generation { return }
        marks[key] = generation
        switch inst {
        case .char, .accept: emitted.append((s, row))
        case .epsilon(let n): add(n, k: k, prev: prev, next: next)
        case .split(let a, let b):
            add(a, k: k, prev: prev, next: next)
            add(b, k: k, prev: prev, next: next)
        case .loopEnter(_, let n): add(n, k: k + 1, prev: prev, next: next)
        case .loopExit(let n): add(n, k: Swift.max(0, k - 1), prev: prev, next: next)
        case .loopBack(let split, let exit):
            if k > 0 { add(exit, k: k, prev: prev, next: next) } else { add(split, k: 1, prev: prev, next: next) }
        case .assert(let a, let n):
            if holds(a, prev: prev, next: next) { add(n, k: k, prev: prev, next: next) }
        case .groupOpen(let g, let n):
            let old = row[g]
            row[g] = OnePass.here
            add(n, k: k, prev: prev, next: next)
            row[g] = old
        case .groupClose(let g, let n):
            let base = program.groupCount + 1 + 2 * g
            let oldStart = row[base], oldEnd = row[base + 1]
            row[base] = row[g]
            row[base + 1] = OnePass.here
            add(n, k: k, prev: prev, next: next)
            row[base] = oldStart
            row[base + 1] = oldEnd
        case .backref, .groupReset, .look, .countInit, .countTop:
            preconditionFailure("one-pass is not given back-references, look-arounds or counters")
        }
    }

    /// The writes that turn a row into `out`: (cell, -1) for "here", (cell,
    /// j) for "cell j as it was".
    private func writes(_ out: [Int]) -> [(cell: Int, source: Int)] {
        var w: [(cell: Int, source: Int)] = []
        for cell in 0..<width {
            let v = out[cell]
            if v == OnePass.here { w.append((cell, -1)) }
            else if v != -2 - cell { w.append((cell, -2 - v)) }
        }
        return w
    }

    /// Append writes; their first index and count.
    private mutating func store(_ w: [(cell: Int, source: Int)]) -> (Int32, Int32) {
        let first = Int32(writeCell.count)
        for (cell, source) in w { writeCell.append(Int32(cell)); writeSource.append(Int32(source)) }
        return (first, Int32(w.count))
    }

    /// The step from state `s` on a character `c` of class `k`, or at the end.
    private mutating func compute(_ s: Int32, _ c: UInt32?, _ k: Int) -> Int32 {
        let id = Int(ids[Int(s)]), prev = prevs[Int(s)]
        close(id, prev: prev, next: c)
        var accept: [(cell: Int, source: Int)]? = nil
        var next: Int32 = -1
        var taken: [(cell: Int, source: Int)] = []
        var count = 0
        let found = emitted
        for (inst, out) in found {
            if case .accept = program.insts[inst] { accept = writes(out); break }
            guard let c, case .char(let set, let n) = program.insts[inst], set.contains(c) else { continue }
            count += 1
            if count > 1 { next = -2; break }
            taken = writes(out)
            next = state(n, alphabet.kinds[k])
        }
        let index = Int32(stepNext.count)
        stepNext.append(next)
        if let accept {
            let (first, n) = store(accept)
            stepAccept.append(first); stepAcceptCount.append(n)
        } else {
            stepAccept.append(-1); stepAcceptCount.append(0)
        }
        let (first, n) = store(taken)
        stepWrites.append(first); stepWritesCount.append(n)
        var written = Set<Int>()
        var inPlace = true
        for w in taken {
            if w.source >= 0 && written.contains(w.source) { inPlace = false }
            written.insert(w.cell)
        }
        stepInPlace.append(inPlace)
        return index
    }

    /// Make writes [first, first + count) to `row`, reading sources from
    /// `from` (the row as it was; `row` itself when in place).
    @inline(__always)
    private static func apply(_ cells: [Int32], _ sources: [Int32], _ first: Int32, _ count: Int32,
                              to row: inout [Int], from: [Int]?, at pos: Int) {
        var i = Int(first)
        let end = i + Int(count)
        while i < end {
            let source = Int(sources[i])
            row[Int(cells[i])] = source < 0 ? pos : (from?[source] ?? row[source])
            i += 1
        }
    }

    // MARK: - The run

    /// The match pinned at `start`: its end, and per group number its
    /// (start, end) or -1s written in `out`; or nil when this input is not one-pass there
    /// (or one-pass is off): the caller then asks another engine. `prev` is
    /// the kind of the character before `start`.
    mutating func run(_ input: Input, start: Int, prev startPrev: SearchDFA.Kind, into out: inout [Int]) -> Int? {
        if off { return nil }
        runs += 1
        if current.count != width {
            current = [Int](repeating: -1, count: width)
            old = current
            bestRow = current
        }
        for i in 0..<width { current[i] = -1 }
        var bestEnd = -1
        var s = state(program.start, startPrev)
        var pos = start
        while true {
            let at = pos < input.count ? input.scalar(at: pos) : nil
            let slot: Int
            let clearsBefore = clears
            if let (c, _) = at {
                let k = alphabet.classOf(c)
                let index = Int(s) * alphabet.count + k
                if trans[index] >= 0 { slot = Int(trans[index]) }
                else {
                    let t = compute(s, c, k)
                    // a clear while building made S stale: another engine answers
                    if clears != clearsBefore { return nil }
                    trans[index] = t
                    slot = Int(t)
                }
            } else {
                if ends[Int(s)] >= 0 { slot = Int(ends[Int(s)]) }
                else {
                    let t = compute(s, nil, 0)
                    if clears != clearsBefore { return nil }
                    ends[Int(s)] = t
                    slot = Int(t)
                }
            }
            if stepAccept[slot] >= 0 {
                for i in 0..<width { bestRow[i] = current[i] }
                OnePass.apply(writeCell, writeSource, stepAccept[slot], stepAcceptCount[slot],
                              to: &bestRow, from: current, at: pos)
                bestEnd = pos
            }
            let next = stepNext[slot]
            if next == -2 { return fallback() }
            guard next >= 0, let (_, length) = at else { break }
            if stepWritesCount[slot] > 0 {
                if stepInPlace[slot] {
                    OnePass.apply(writeCell, writeSource, stepWrites[slot], stepWritesCount[slot],
                                  to: &current, from: nil, at: pos)
                } else {
                    for i in 0..<width { old[i] = current[i] }
                    OnePass.apply(writeCell, writeSource, stepWrites[slot], stepWritesCount[slot],
                                  to: &current, from: old, at: pos)
                }
            }
            s = next
            pos += length
        }
        guard bestEnd >= 0 else { return nil }
        let g = program.groupCount + 1
        for n in 1..<g {
            if bestRow[g + 2 * n] >= 0 {
                out[2 * n] = bestRow[g + 2 * n]
                out[2 * n + 1] = bestRow[g + 2 * n + 1]
            } else {
                out[2 * n] = -1
                out[2 * n + 1] = -1
            }
        }
        return bestEnd
    }

    private mutating func fallback() -> Int? {
        fallbacks += 1
        if runs <= OnePass.probeRuns && fallbacks >= OnePass.maxFallbacks { off = true }
        return nil
    }
}
