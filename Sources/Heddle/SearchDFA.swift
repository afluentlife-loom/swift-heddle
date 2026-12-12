/// An unanchored search on DFAs — heddle's search-dfa.lisp: forward for the
/// end, reverse for the start, as RE2 and Rust's regex answer it.
///
/// FORWARD, for the END. A state is an ORDERED list of NFA states, in thread
/// priority, plus whether new threads are still being seeded and the kind of
/// the character before. A step does what the Pike VM's step does: an
/// `accept` ends it and drops every lower-priority thread, and seeding a new
/// thread at each position, lowest priority, stops once a match is in hand.
/// Each later accept then comes from a higher-priority thread, which the
/// Pike VM would let replace the match in hand; so the LAST accept the
/// forward pass sees is where the Pike VM's match ends.
///
/// REVERSE, for the START. The leftmost-first match starts at the leftmost
/// position any match starts at, so from its end E the start is the
/// LONGEST match of the reversed pattern, anchored at E, read right to left.
///
/// CONTEXT. `^`, `$`, their multiline forms and `\b` read the characters
/// beside a position. A state carries the KIND of the character before it
/// (start of input, newline, word, other), and whether a match ends at a
/// position is decided by the step that reads the next character, whose
/// kind the alphabet makes a function of its class.
///
/// Built lazily, transition by transition, and cached by alphabet class. A
/// DFA lives in a search's scratch (ScratchPool), so the hot loop takes no
/// lock; a thread that finds the scratch taken builds its own, as Rust's
/// regex keeps a cache per thread. Past `budget` states the cache is
/// cleared; a pattern that keeps clearing it, `maxClears` times, is no case
/// for a DFA, and gives up (the Pike VM answers).
struct SearchDFA {
    static let budget = 4096
    static let maxClears = 16

    enum Kind: UInt8 { case start = 0, any, newline, word, other }

    let program: Program
    /// leftmost-first (forward) or longest (reverse)
    let firstMode: Bool
    /// the program reads context: states carry the full kind
    let context: Bool
    let alphabet: Alphabet
    private let stride: Int
    private(set) var gaveUp = false
    private var clears = 0

    // the states, by index
    private var keys: [StateKey: Int32] = [:]
    private var raws: [[Int32]] = []
    private var seedings: [Bool] = []
    private var prevs: [Kind] = []
    /// per state and class: the next state, -1 not yet built, -2 dead
    private var trans: [Int32] = []
    /// per state and class: whether a match ends before a character of it
    private var accepts: [Bool] = []
    /// per state: whether a match ends at the end of the input; -1 unknown
    private var atEnd: [Int8] = []
    private var initials: [Int32]          // by kind; -1 not yet built
    private var anchoredInitials: [Int32]

    /// The idle skip (heddle's %SD-SKIP-TABLE and %SKIP-RUN): for a state
    /// with nothing alive that is still seeding, the classes that lead back
    /// to it with no match ending — a bit per ASCII code and a flag per
    /// class — or none when no class does. Built on a state's first visit.
    /// Each state's skip, by state: hashed, finding it was a tenth of R10,
    /// whose every line meets the idle state anew (2026-10-17).
    private var skips: [Skip?] = []
    struct Skip { var low: UInt64; var high: UInt64; var classes: [Bool] }
    /// The idle state the last walk met, its skip, and the clears it was
    /// met at (an index means another state after a clear): kept from
    /// search to search, as a scan's searches all begin there.
    private var idleState: Int32 = -1
    private var idleClears = -1
    private var idleSkip: Skip? = nil
    /// The probe (%SKIP-RUN's): the first `skipProbe` runs and the characters
    /// they passed, and off once they showed the skip does not pay — runs
    /// averaging under `skipMinAverage` characters. heddle's 3 turned it off
    /// for misses it was saving 30% on (R03 172 -> 243 us) to win 7% on a
    /// many-match scan (2026-10-16): here a skipped character costs much
    /// less than a step, so only a skip that passes almost nothing goes.
    static let skipProbe = 256
    static let skipMinAverage = 1
    private var skipRuns = 0
    private var skipChars = 0
    private var skipOff = false

    // the closure's scratch
    private var marks: [UInt32]
    private var generation: UInt32 = 0
    private var dense: [Int32] = []

    struct StateKey: Hashable { let raw: [Int32]; let seeding: Bool; let prev: UInt8 }

    init(program: Program, firstMode: Bool) {
        self.program = program
        self.firstMode = firstMode
        self.context = program.insts.contains {
            if case .assert(let kind, _) = $0 { return kind != .start && kind != .end }
            return false
        }
        self.alphabet = Alphabet(program: program, context: context)
        self.stride = program.loopDepth + 1
        self.marks = Array(repeating: 0, count: program.insts.count * (program.loopDepth + 1))
        self.initials = Array(repeating: -1, count: 5)
        self.anchoredInitials = Array(repeating: -1, count: 5)
    }

    /// The kind a state remembers for character `c`.
    @inline(__always)
    private func kind(ofClass k: Int) -> Kind { context ? alphabet.kinds[k] : .any }

    /// The kind before position `pos` of `input`. Mutating, though it
    /// changes nothing, as skipRun: a plain method copied the whole DFA to
    /// the stack, 328 bytes, at every search's start (R07's profile).
    mutating func kind(before pos: Int, in input: Input) -> Kind {
        if pos == 0 { return .start }
        guard context else { return .any }
        return alphabet.kinds[alphabet.classOf(input.scalar(before: pos))]
    }

    // MARK: - States

    private mutating func intern(_ raw: [Int32], seeding: Bool, prev: Kind) -> Int32 {
        let key = StateKey(raw: raw, seeding: seeding, prev: prev.rawValue)
        if let index = keys[key] { return index }
        if raws.count >= SearchDFA.budget { clear() }
        let index = Int32(raws.count)
        keys[key] = index
        raws.append(raw)
        seedings.append(seeding)
        prevs.append(prev)
        trans.append(contentsOf: repeatElement(-1, count: alphabet.count))
        accepts.append(contentsOf: repeatElement(false, count: alphabet.count))
        atEnd.append(-1)
        return index
    }

    /// Clear the cache when it fills; give up after `maxClears`.
    mutating func clear() {   // internal: the tests clear at will
        keys.removeAll(keepingCapacity: true)
        raws.removeAll(keepingCapacity: true)
        seedings.removeAll(keepingCapacity: true)
        prevs.removeAll(keepingCapacity: true)
        trans.removeAll(keepingCapacity: true)
        accepts.removeAll(keepingCapacity: true)
        atEnd.removeAll(keepingCapacity: true)
        for i in initials.indices { initials[i] = -1; anchoredInitials[i] = -1 }
        skips.removeAll(keepingCapacity: true)
        idleState = -1
        clears += 1
        if clears >= SearchDFA.maxClears { gaveUp = true }
    }

    /// The state a pass begins in: nothing alive and seeding, leftmost-first;
    /// the start state itself, unseeded, longest — or when anchored.
    mutating func initial(_ prev: Kind, anchored: Bool) -> Int32 {
        let slot = Int(prev.rawValue)
        if !anchored && firstMode {
            if initials[slot] < 0 { initials[slot] = intern([], seeding: true, prev: prev) }
            return initials[slot]
        }
        if anchoredInitials[slot] < 0 { anchoredInitials[slot] = intern([Int32(program.start)], seeding: false, prev: prev) }
        return anchoredInitials[slot]
    }

    // MARK: - The closure

    /// Whether an assertion holds between a character of kind `prev` and
    /// `next` (nil: the end of the input) — CHECK-ASSERT by kinds.
    private func holds(_ a: Node.Anchor, prev: Kind, next: UInt32?) -> Bool {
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

    /// RAW, then the start when SEEDING, closed at a position between `prev`
    /// and `next`: the consuming states and accepts, in priority order, in
    /// `dense` — %ADD-THREAD-FN with no captures.
    private mutating func close(_ raw: [Int32], seeding: Bool, prev: Kind, next: UInt32?) {
        generation &+= 1
        if generation == 0 { for i in marks.indices { marks[i] = 0 }; generation = 1 }
        dense.removeAll(keepingCapacity: true)
        for id in raw { add(Int(id), k: 0, prev: prev, next: next) }
        if seeding { add(program.start, k: 0, prev: prev, next: next) }
    }

    private mutating func add(_ state: Int, k: Int, prev: Kind, next: UInt32?) {
        let inst = program.insts[state]
        let emits: Bool
        switch inst {
        case .char, .accept: emits = true
        default: emits = false
        }
        let key = state * stride + (emits ? 0 : k)
        if marks[key] == generation { return }
        marks[key] = generation
        switch inst {
        case .char, .accept: dense.append(Int32(state))
        case .epsilon(let n), .groupOpen(_, let n), .groupClose(_, let n): add(n, k: k, prev: prev, next: next)
        case .split(let first, let second):
            add(first, k: k, prev: prev, next: next)
            add(second, k: k, prev: prev, next: next)
        case .loopEnter(_, let n): add(n, k: k + 1, prev: prev, next: next)
        case .loopExit(let n): add(n, k: Swift.max(0, k - 1), prev: prev, next: next)
        case .loopBack(let split, let exit):
            if k > 0 { add(exit, k: k, prev: prev, next: next) } else { add(split, k: 1, prev: prev, next: next) }
        case .assert(let a, let n):
            if holds(a, prev: prev, next: next) { add(n, k: k, prev: prev, next: next) }
        case .backref, .groupReset, .look, .countInit, .countTop:
            preconditionFailure("a search DFA is not given back-references, look-arounds or counters")
        }
    }

    // MARK: - Steps

    /// The state after reading `c` of class `k` from `state`, or -2 dead, and
    /// whether a match ends before it.
    @inline(__always)
    mutating func step(_ state: Int32, _ c: UInt32, _ k: Int) -> (Int32, Bool) {
        let slot = Int(state) * alphabet.count + k
        let next = trans[slot]
        if next != -1 { return (next, accepts[slot]) }
        return compute(state, c, k)
    }

    private mutating func compute(_ state: Int32, _ c: UInt32, _ k: Int) -> (Int32, Bool) {
        let s = Int(state)
        let raw = raws[s], seeding = seedings[s], prev = prevs[s]
        close(raw, seeding: seeding, prev: prev, next: c)
        var accepted = false
        var nextRaw: [Int32] = []
        for id in dense {
            switch program.insts[Int(id)] {
            case .accept:
                accepted = true
            case .char(let set, let n):
                if set.contains(c), !nextRaw.contains(Int32(n)) { nextRaw.append(Int32(n)) }
            default: break
            }
            if accepted && firstMode { break }
        }
        let nextSeeding = firstMode && seeding && !accepted
        let clearsBefore = clears
        let next: Int32 = nextRaw.isEmpty && !nextSeeding
            ? -2 : intern(nextRaw, seeding: nextSeeding, prev: kind(ofClass: k))
        // a clear while interning made STATE's index stale: not cached
        if clears == clearsBefore {
            trans[s * alphabet.count + k] = next
            accepts[s * alphabet.count + k] = accepted
        }
        return (next, accepted)
    }

    /// Whether a match ends at the end of the input, in `state`.
    mutating func acceptsAtEnd(_ state: Int32) -> Bool {
        let s = Int(state)
        if atEnd[s] >= 0 { return atEnd[s] == 1 }
        close(raws[s], seeding: seedings[s], prev: prevs[s], next: nil)
        let yes = dense.contains { if case .accept = program.insts[Int($0)] { return true } else { return false } }
        atEnd[s] = yes ? 1 : 0
        return yes
    }

    // MARK: - The idle skip

    /// The skip for `state` when it is idle (nothing alive, seeding), built
    /// by stepping it on a character of each class; nil when it is not idle
    /// or nothing passes it by.
    private mutating func skip(for state: Int32) -> Skip? {
        let s = Int(state)
        if s < skips.count, let known = skips[s] { return known.classes.isEmpty ? nil : known }
        if s >= skips.count { skips.append(contentsOf: repeatElement(nil, count: max(s + 1, raws.count) - skips.count)) }
        guard raws[s].isEmpty && seedings[s] else {
            skips[s] = Skip(low: 0, high: 0, classes: [])
            return nil
        }
        // stepping on every class interns at most a state each: near the
        // budget that could clear the cache under the walk's own state, so
        // no skip is built there (and none remembered: it may be later)
        guard raws.count + alphabet.count < SearchDFA.budget else { return nil }
        var classes = [Bool](repeating: false, count: alphabet.count)
        for k in 0..<alphabet.count {
            let (next, accepted) = step(state, alphabet.representatives[k], k)
            classes[k] = next == state && !accepted
        }
        var low: UInt64 = 0, high: UInt64 = 0
        for code in 0..<128 where classes[Int(alphabet.ascii[code])] {
            if code < 64 { low |= 1 << UInt64(code) } else { high |= 1 << UInt64(code - 64) }
        }
        let skip = Skip(low: low, high: high, classes: classes.contains(true) ? classes : [])
        skips[s] = skip
        return skip.classes.isEmpty ? nil : skip
    }

    /// From `pos`, past every character `skip` passes by: where the walk must
    /// step again. No match ends among them, and the state stays.
    /// Mutating, though it changes nothing: as a plain method on a mutating
    /// walk's self, every call copied the whole DFA, 312 bytes, to the stack.
    @inline(__always)
    private mutating func skipRun(_ skip: Skip, _ input: Input, from pos: Int, to end: Int) -> Int {
        var p = pos
        let bytes = input.bytes
        while p < end {
            let b = bytes[p]
            if b < 64 { if skip.low & (1 << UInt64(b)) == 0 { return p }; p += 1; continue }
            if b < 128 { if skip.high & (1 << UInt64(b - 64)) == 0 { return p }; p += 1; continue }
            let (c, length) = input.scalar(at: p)
            if !skip.classes[alphabet.classOf(c)] { return p }
            p += length
        }
        return p
    }

    // MARK: - The walks

    /// The end of the leftmost-first match in input[start, end), or nil; with
    /// `firstOnly`, the first place any match ends (enough for match-p).
    /// `anchored`: only a match starting at `start`.
    mutating func forward(_ input: Input, from start: Int, anchored: Bool, firstOnly: Bool) -> Int? {
        var state = initial(kind(before: start, in: input), anchored: anchored)
        var pos = start
        var lastEnd: Int? = nil
        let end = input.count
        while pos < end {
            if !skipOff && raws[Int(state)].isEmpty && seedings[Int(state)] {
                if state != idleState || clears != idleClears {
                    idleSkip = skip(for: state)
                    idleState = state
                    idleClears = clears
                }
                if let idleSkip {
                    let from = pos
                    pos = skipRun(idleSkip, input, from: pos, to: end)
                    if skipRuns < SearchDFA.skipProbe {
                        skipRuns += 1
                        skipChars += pos - from
                        if skipRuns == SearchDFA.skipProbe
                            && skipChars < SearchDFA.skipMinAverage * SearchDFA.skipProbe { skipOff = true }
                    }
                    if pos >= end { break }
                }
            }
            let (c, length) = input.scalar(at: pos)
            let (next, accepted) = step(state, c, alphabet.classOf(c))
            if accepted {
                lastEnd = pos
                if firstOnly { return pos }
            }
            if next == -2 { return lastEnd }
            state = next
            pos += length
        }
        return acceptsAtEnd(state) ? end : lastEnd
    }

    /// The leftmost s >= floor at which the pattern matches input[s, e)
    /// exactly: this is the reversed pattern's longest-mode machine, read
    /// from e leftwards.
    mutating func reverse(_ input: Input, floor: Int, end e: Int) -> Int? {
        let prev: Kind = e == input.count ? .start
            : (context ? alphabet.kinds[alphabet.classOf(input.scalar(at: e).value)] : .any)
        var state = initial(prev, anchored: true)
        var i = e
        var best: Int? = nil
        while i > floor {
            let p = input.start(before: i)
            let c = input.scalar(at: p).value
            let (next, accepted) = step(state, c, alphabet.classOf(c))
            if accepted { best = i }
            if next == -2 { return best }
            state = next
            i = p
        }
        // at floor: a match ending there is decided by what lies before it
        if floor == 0 { return acceptsAtEnd(state) ? 0 : best }
        let p = input.start(before: floor)
        let c = input.scalar(at: p).value
        let (_, accepted) = step(state, c, alphabet.classOf(c))
        return accepted ? floor : best
    }
}

/// The alphabet a program's character sets divide the code points into
/// (charset.lisp's BUILD-ALPHABET): maximal sets every test treats alike,
/// and, when the program reads context, the newline and the word characters
/// too, so that a character's kind is its class's.
struct Alphabet {
    /// the start of every interval, ascending from 0, and its class
    let starts: [UInt32]
    let classes: [Int32]
    let ascii: [Int32]
    let count: Int
    /// per class, the kind a search DFA state remembers
    let kinds: [SearchDFA.Kind]
    /// per class, a code point in it
    let representatives: [UInt32]
    /// below `lowLimit` (Latin through Arabic), the class of each code point;
    /// past it, per block of 256, the class when the whole block is one, else
    /// -1 (charset.lisp's ALPHA-LOW and blocks): one load a character where
    /// a binary search took about eleven
    static let lowLimit = 2048
    let low: [Int32]
    let blocks: [Int32]

    init(program: Program, context: Bool) {
        var sets: [CharSet] = []
        for inst in program.insts { if case .char(let set, _) = inst { sets.append(set) } }
        if context { sets.append(CharSet([0x0A])); sets.append(UnicodeClasses.word) }
        var cuts: Set<UInt32> = [0]
        for set in sets {
            for r in set.ranges {
                cuts.insert(r.lowerBound)
                if r.upperBound < CharSet.maxCodePoint { cuts.insert(r.upperBound + 1) }
            }
        }
        let starts = cuts.sorted()
        var ids: [[Bool]: Int32] = [:]
        var classes: [Int32] = []
        var kinds: [SearchDFA.Kind] = []
        var representatives: [UInt32] = []
        for code in starts {
            let signature = sets.map { $0.contains(code) }
            if let id = ids[signature] { classes.append(id); continue }
            let id = Int32(ids.count)
            ids[signature] = id
            classes.append(id)
            kinds.append(code == 0x0A ? .newline : UnicodeClasses.word.contains(code) ? .word : .other)
            representatives.append(code)
        }
        self.representatives = representatives
        self.starts = starts
        self.classes = classes
        self.count = ids.count
        self.kinds = kinds
        var ascii = [Int32](repeating: 0, count: 128)
        var i = 0
        for code in 0..<128 {
            while i + 1 < starts.count && starts[i + 1] <= UInt32(code) { i += 1 }
            ascii[code] = classes[i]
        }
        self.ascii = ascii
        var low = [Int32](repeating: 0, count: Alphabet.lowLimit)
        i = 0
        for code in 0..<Alphabet.lowLimit {
            while i + 1 < starts.count && starts[i + 1] <= UInt32(code) { i += 1 }
            low[code] = classes[i]
        }
        self.low = low
        let blockCount = Int(CharSet.maxCodePoint >> 8) + 1
        var blocks = [Int32](repeating: -1, count: blockCount)
        i = 0
        for b in 0..<blockCount {
            let base = UInt32(b) << 8
            while i + 1 < starts.count && starts[i + 1] <= base { i += 1 }
            if i + 1 == starts.count || starts[i + 1] > base + 255 { blocks[b] = classes[i] }
        }
        self.blocks = blocks
    }

    @inline(__always)
    func classOf(_ code: UInt32) -> Int {
        if code < 128 { return Int(ascii[Int(code)]) }
        if code < UInt32(Alphabet.lowLimit) { return Int(low[Int(code)]) }
        let block = blocks[Int(code >> 8)]
        if block >= 0 { return Int(block) }
        var lo = 0, hi = starts.count - 1
        while lo < hi {
            let mid = (lo + hi + 1) / 2
            if starts[mid] <= code { lo = mid } else { hi = mid - 1 }
        }
        return Int(classes[lo])
    }
}
