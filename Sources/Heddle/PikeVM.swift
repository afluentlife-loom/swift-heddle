/// The Pike VM — heddle's THOMPSON-RUN without its fast paths: a thread list
/// kept in priority order, so the first thread to accept is the
/// leftmost-first answer the backtracker gives, in time linear in the input.
///
/// The empty-iteration rule rides in K, how many innermost loops began their
/// current iteration in this closure (%ADD-THREAD-FN): an epsilon state is
/// visited once per (state, K), a consuming state or `accept` once per state.
/// Captures ride with each thread as a row, the path's own.
///
/// Reused: a scan keeps one for all its searches, and a regex keeps the
/// last one put back for the next call (ScratchPool), so a search allocates
/// nothing once its lists have grown. `rebind` points it at the next input.
/// It holds the input's pointer only while a search runs; unchecked
/// Sendable because a pool hands it between threads, one at a time.
struct PikeVM: @unchecked Sendable {
    let program: Program
    private(set) var input: Input
    /// Whether captures are carried at all.
    private(set) var captures: Bool

    private let stride: Int
    private var width: Int
    private var marks: [UInt32]
    private var generation: UInt32 = 0

    // Two lists: state ids, match starts and capture rows, in priority order.
    private var currentStates: [Int] = []
    private var currentStarts: [Int] = []
    private var currentRows: [Int] = []
    private var nextStates: [Int] = []
    private var nextStarts: [Int] = []
    private var nextRows: [Int] = []

    /// The row the closure writes through: per group a pending start, then
    /// per group a committed (start, end).
    private var row: [Int]

    init(program: Program, input: Input, captures: Bool) {
        self.program = program
        self.input = input
        self.captures = captures
        self.stride = program.loopDepth + 1
        self.width = captures ? 3 * (program.groupCount + 1) : 0
        self.marks = Array(repeating: 0, count: program.insts.count * (program.loopDepth + 1))
        self.row = Array(repeating: -1, count: 3 * (program.groupCount + 1))
    }

    /// The same engine for another input, and with or without captures.
    mutating func rebind(_ input: Input, captures: Bool) {
        self.input = input
        self.captures = captures
        self.width = captures ? 3 * (program.groupCount + 1) : 0
    }

    /// The first match at or after `from`: its start, its end and, when
    /// captures are carried, per group number its (start, end) or -1s.
    /// `anchored` pins the start to `from`.
    mutating func search(from: Int, anchored: Bool) -> (start: Int, end: Int, groups: [Int])? {
        currentStates.removeAll(keepingCapacity: true)
        currentStarts.removeAll(keepingCapacity: true)
        currentRows.removeAll(keepingCapacity: true)
        var best: (start: Int, end: Int, row: ArraySlice<Int>)?
        var pos = from
        let end = input.count
        while true {
            // seed a thread here, unless a match is in hand or the start is pinned
            if best == nil && (!anchored || pos == from) {
                generation &+= 1
                for state in currentStates { marks[state * stride] = generation }
                if captures { for i in 0..<width { row[i] = -1 } }
                addThread(program.start, start: pos, pos: pos, k: 0, into: .current)
            }
            if currentStates.isEmpty && (best != nil || anchored) { break }
            // step every thread over the character at pos, in priority order
            generation &+= 1
            nextStates.removeAll(keepingCapacity: true)
            nextStarts.removeAll(keepingCapacity: true)
            nextRows.removeAll(keepingCapacity: true)
            let scalar = pos < end ? input.scalar(at: pos) : nil
            for index in currentStates.indices {
                let state = currentStates[index]
                let threadStart = currentStarts[index]
                if case .accept = program.insts[state] {
                    // an accept outranks every thread after it
                    if best == nil || threadStart < best!.start || (threadStart == best!.start && pos > best!.end) {
                        best = (threadStart, pos,
                                captures ? currentRows[(index * width)..<((index + 1) * width)] : [])
                    }
                    break
                }
                guard let (c, length) = scalar, case .char(let set, let next) = program.insts[state],
                      set.contains(c) else { continue }
                if captures {
                    for i in 0..<width { row[i] = currentRows[index * width + i] }
                }
                addThread(next, start: threadStart, pos: pos + length, k: 0, into: .next)
            }
            if pos >= end { break }
            pos += scalar!.length
            swap(&currentStates, &nextStates)
            swap(&currentStarts, &nextStarts)
            swap(&currentRows, &nextRows)
        }
        guard let best else { return nil }
        var groups: [Int] = []
        if captures {
            let g = program.groupCount + 1
            groups = program.blankGroups
            let base = best.row.startIndex
            for n in 1..<g where best.row[base + g + 2 * n] >= 0 {
                groups[2 * n] = best.row[base + g + 2 * n]
                groups[2 * n + 1] = best.row[base + g + 2 * n + 1]
            }
        }
        return (best.start, best.end, groups)
    }

    private enum List { case current, next }

    private mutating func emit(_ state: Int, start: Int, into list: List) {
        switch list {
        case .current:
            currentStates.append(state); currentStarts.append(start)
            if captures { currentRows.append(contentsOf: row) }
        case .next:
            nextStates.append(state); nextStarts.append(start)
            if captures { nextRows.append(contentsOf: row) }
        }
    }

    /// %ADD-THREAD-FN: the epsilon closure from `state`, depth first, first
    /// branch before second, so the list stays in priority order.
    private mutating func addThread(_ state: Int, start: Int, pos: Int, k: Int, into list: List) {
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
        case .char, .accept:
            emit(state, start: start, into: list)
        case .epsilon(let next):
            addThread(next, start: start, pos: pos, k: k, into: list)
        case .split(let first, let second):
            addThread(first, start: start, pos: pos, k: k, into: list)
            addThread(second, start: start, pos: pos, k: k, into: list)
        case .loopEnter(_, let next):
            addThread(next, start: start, pos: pos, k: k + 1, into: list)
        case .loopExit(let next):
            addThread(next, start: start, pos: pos, k: Swift.max(0, k - 1), into: list)
        case .loopBack(let split, let exit):
            // K >= 1: the iteration consumed nothing — exit; else iterate again
            if k > 0 { addThread(exit, start: start, pos: pos, k: k, into: list) }
            else { addThread(split, start: start, pos: pos, k: 1, into: list) }
        case .assert(let kind, let next):
            if input.check(kind, at: pos, multiline: program.multiline) {
                addThread(next, start: start, pos: pos, k: k, into: list)
            }
        case .groupOpen(let g, let next):
            guard captures else { return addThread(next, start: start, pos: pos, k: k, into: list) }
            let old = row[g]
            row[g] = pos
            addThread(next, start: start, pos: pos, k: k, into: list)
            row[g] = old
        case .groupClose(let g, let next):
            guard captures else { return addThread(next, start: start, pos: pos, k: k, into: list) }
            let base = program.groupCount + 1 + 2 * g
            let oldStart = row[base], oldEnd = row[base + 1]
            row[base] = row[g]
            row[base + 1] = pos
            addThread(next, start: start, pos: pos, k: k, into: list)
            row[base] = oldStart
            row[base + 1] = oldEnd
        case .backref, .groupReset, .look, .countInit, .countTop:
            preconditionFailure("the Pike VM is not given back-references, look-arounds or counters")
        }
    }
}
