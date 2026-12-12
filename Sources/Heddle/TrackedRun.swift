/// Captures for a match with several threads alive: the Pike VM's steps,
/// made once and kept — heddle's tracked.lisp (TRACKED-RUN).
///
/// A pinned match whose groups one-pass cannot read (two threads alive at a
/// character: XPath's \S and \w take `=`, so `(\S+)\s*=\s*(.*)` is ambiguous
/// at every `=`) went to the bounded backtracker, a state at a time. The
/// Pike VM answers it in time linear in the match: a list of threads in
/// priority order, a row of captures to each, and at each character a new
/// list made by walking the closures of the threads that take it. What it
/// does at a character depends only on which NFA states are on the list and
/// on the character's class, not on what the rows hold. So that work is done
/// once for each (list, class, whether the character is the input's last)
/// and kept:
///
///  - a STATE is a thread list, its NFA states in priority order up to and
///    with its first accept (the Pike VM drops what comes after one);
///  - a TRANSITION is the next state and a MAP: for each cell of each of the
///    next list's rows, the cell of the current rows it copies, the
///    position, or unset.
///
/// The closure is the Pike VM's own, walked from rows of markers, so the
/// priority order, the dedup and the empty-iteration rule are the Pike VM's.
/// A pinned run's threads all start together, so the accept at the span's
/// end, which the search DFAs found, is the match, and its row the groups.
///
/// SEEDED (TRACKED-SEARCH). The same lists, seeded as the Pike VM seeds a
/// search: until a match is in hand a thread from the program's start joins
/// the list at every position, after the others; once one is, none does.
/// Each thread carries where it began in a cell of its own, so the match's
/// start is read off the row that accepts: the leftmost-first match and its
/// groups in one pass, for matches that come close together.
///
/// SCOPE. Pinned, after the DFAs (warm, with their alphabet); asserts only
/// `^` and `$` (they read the position alone); not a capture zone, whose
/// groups are the backtracker's by promise. Past `maxStates` lists it stops.
struct TrackedRun {
    static let maxStates = 1024

    let program: Program
    let alphabet: Alphabet
    /// seeded: a search (TRACKED-SEARCH); else a pinned run
    let seeded: Bool
    private let stride: Int
    private let width: Int
    /// a row's cells: the groups', and in a seeded table where its thread began
    private let rowWidth: Int
    private(set) var off = false

    // states: thread lists, interned
    private var keys: [[Int32]: Int32] = [:]
    private var lists: [[Int32]] = []
    private var consuming: [Int32] = []       // entries before the accept
    private var entries: [Int32] = []         // entries, the accept included
    private var accepting: [Bool] = []
    private var seedings: [Bool] = []
    /// per state, per class and last-or-not: a transition, -1 not yet, -2 dead
    private var trans: [Int32] = []
    // transitions
    private var nextState: [Int32] = []
    private var mapStart: [Int32] = []
    /// per cell of the next rows: a current cell, -1 the position, -2 unset
    private var maps: [Int32] = []
    /// per transition, its MOVES (%TRACKED-MOVES): the map's writes made one
    /// after another in the rows themselves, self-copies dropped, ordered so
    /// that no cell is written before a later move reads it, and a ring
    /// broken through the spare cell. In a loop's run the list stays and most
    /// cells copy themselves: a few moves where the map has dozens.
    private var moveStart: [Int32] = []
    private var moveCount: [Int32] = []
    private var moveTarget: [Int32] = []
    private var moveSource: [Int32] = []       // a cell, -1 the position, -2 unset
    /// per transition from a list to itself (a loop's run: the \S+ of a word,
    /// a `.*` to the line's end), the moves of its VOLATILE cells only — those
    /// whose chain of sources reaches the position or goes round — and the
    /// longest chain among the cells that settle (%TRACKED-LOOP-CELLS). Taken
    /// that many times running, the settled cells hold what they will go on
    /// holding, and a step makes only the volatile moves: one or two where
    /// the map has dozens. -1: none (not a loop).
    private var volatileStart: [Int32] = []
    private var volatileCount: [Int32] = []
    private var loopDepth: [Int32] = []
    /// the spare cell, past every row a list can hold
    private var spare: Int { program.insts.count * rowWidth }
    /// the first state and map, by (at the input's start, at its end)
    private var initials: [Int32] = [-1, -1, -1, -1]

    // the closure's scratch
    private var marks: [UInt32]
    private var generation: UInt32 = 0
    private var row: [Int]
    private var emitted: [(state: Int, row: [Int])] = []
    private static let here = Int.max / 2

    // the run's rows, kept from run to run
    private var current: [Int] = []
    // a seeded search's match in hand, kept too: made per search it was,
    // with the lookup of its array type, a tenth of G4 (2026-10-17)
    private var bestKept: [Int] = []

    init(program: Program, alphabet: Alphabet, seeded: Bool = false) {
        self.program = program
        self.alphabet = alphabet
        self.seeded = seeded
        self.stride = program.loopDepth + 1
        self.width = 3 * (program.groupCount + 1)
        self.rowWidth = 3 * (program.groupCount + 1) + (seeded ? 1 : 0)
        self.marks = Array(repeating: 0, count: program.insts.count * (program.loopDepth + 1))
        self.row = Array(repeating: 0, count: self.rowWidth)
    }

    /// Whether a program's asserts are all ones this reads: `^` and `$`.
    static func eligible(_ program: Program) -> Bool {
        !program.insts.contains {
            if case .assert(let a, _) = $0 { return a != .start && a != .end }
            return false
        }
    }

    // MARK: - The closure

    private mutating func add(_ s: Int, k: Int, atStart: Bool, atEnd: Bool) {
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
        case .epsilon(let n): add(n, k: k, atStart: atStart, atEnd: atEnd)
        case .split(let a, let b):
            add(a, k: k, atStart: atStart, atEnd: atEnd)
            add(b, k: k, atStart: atStart, atEnd: atEnd)
        case .loopEnter(_, let n): add(n, k: k + 1, atStart: atStart, atEnd: atEnd)
        case .loopExit(let n): add(n, k: Swift.max(0, k - 1), atStart: atStart, atEnd: atEnd)
        case .loopBack(let split, let exit):
            if k > 0 { add(exit, k: k, atStart: atStart, atEnd: atEnd) }
            else { add(split, k: 1, atStart: atStart, atEnd: atEnd) }
        case .assert(let a, let n):
            if (a == .start && atStart) || (a == .end && atEnd) { add(n, k: k, atStart: atStart, atEnd: atEnd) }
        case .groupOpen(let g, let n):
            let old = row[g]
            row[g] = TrackedRun.here
            add(n, k: k, atStart: atStart, atEnd: atEnd)
            row[g] = old
        case .groupClose(let g, let n):
            let base = program.groupCount + 1 + 2 * g
            let oldStart = row[base], oldEnd = row[base + 1]
            row[base] = row[g]
            row[base + 1] = TrackedRun.here
            add(n, k: k, atStart: atStart, atEnd: atEnd)
            row[base] = oldStart
            row[base + 1] = oldEnd
        case .backref, .groupReset, .look, .countInit, .countTop:
            preconditionFailure("tracked runs are not given back-references, look-arounds or counters")
        }
    }

    /// The emitted entries as a state and its map; `live` threads were
    /// walked from (markers past them are unset). `seeding`: the list walked
    /// from was seeded, and the next is too unless it holds an accept. Nil:
    /// the list is empty, or the table is full.
    private mutating func collect(live: Int, seeding: Bool) -> (Int32, Int32)? {
        var n = emitted.count
        if let a = emitted.firstIndex(where: { if case .accept = program.insts[$0.state] { return true } else { return false } }) {
            n = a + 1
        }
        guard n > 0 else { return nil }
        let ids = emitted[..<n].map { Int32($0.state) }
        let accept = { if case .accept = program.insts[Int(ids[n - 1])] { return true } else { return false } }()
        let nextSeeding = seeding && !accept
        let key = nextSeeding ? ids + [-1] : ids
        let state: Int32
        if let known = keys[key] { state = known }
        else {
            if lists.count >= TrackedRun.maxStates { off = true; return nil }
            state = Int32(lists.count)
            keys[key] = state
            lists.append(ids)
            accepting.append(accept)
            seedings.append(nextSeeding)
            consuming.append(Int32(accept ? n - 1 : n))
            entries.append(Int32(n))
            trans.append(contentsOf: repeatElement(-1, count: 2 * alphabet.count))
        }
        let start = Int32(maps.count)
        for j in 0..<n {
            let out = emitted[j].row
            for c in 0..<rowWidth {
                let v = out[c]
                if v == TrackedRun.here { maps.append(-1); continue }
                let index = -2 - v
                maps.append(index / rowWidth < live ? Int32(index) : -2)
            }
        }
        return (state, start)
    }

    private mutating func newGeneration() {
        generation &+= 1
        if generation == 0 { for i in marks.indices { marks[i] = 0 }; generation = 1 }
        emitted.removeAll(keepingCapacity: true)
    }

    /// Walk a new thread from the program's start: its cells unset (markers
    /// past the `live` threads), and in a seeded table its origin here.
    private mutating func seed(live: Int, atStart: Bool, atEnd: Bool) {
        for c in 0..<rowWidth { row[c] = -2 - (live * rowWidth + c) }
        if seeded { row[width] = TrackedRun.here }
        add(program.start, k: 0, atStart: atStart, atEnd: atEnd)
    }

    /// The first state and map of a run (or search) from the program's start.
    private mutating func initial(atStart: Bool, atEnd: Bool) -> Int32 {
        let slot = (atStart ? 2 : 0) + (atEnd ? 1 : 0)
        if initials[slot] >= 0 { return initials[slot] }
        newGeneration()
        seed(live: 0, atStart: atStart, atEnd: atEnd)
        guard let (state, start) = collect(live: 0, seeding: seeded) else { return -2 }
        let t = Int32(nextState.count)
        nextState.append(state); mapStart.append(start)
        makeMoves(start, cells: Int(entries[Int(state)]) * rowWidth)
        makeLoop(start, cells: 0, loop: false)
        initials[slot] = t
        return t
    }

    /// The transition of `state` on `c` of class `k`, the input's last or not:
    /// each thread that takes `c` walked from a row of its own markers, and in
    /// a seeding list a new thread after them all.
    private mutating func transition(_ state: Int32, _ c: UInt32, _ k: Int, last: Bool) -> Int32 {
        let slot = Int(state) * 2 * alphabet.count + 2 * k + (last ? 1 : 0)
        if trans[slot] != -1 { return trans[slot] }
        newGeneration()
        let ids = lists[Int(state)]
        let live = Int(consuming[Int(state)])
        for i in 0..<live {
            guard case .char(let set, let n) = program.insts[Int(ids[i])], set.contains(c) else { continue }
            for cell in 0..<rowWidth { row[cell] = -2 - (i * rowWidth + cell) }
            add(n, k: 0, atStart: false, atEnd: last)
        }
        let seeding = seedings[Int(state)]
        if seeding { seed(live: live, atStart: false, atEnd: last) }
        let t: Int32
        if let (to, start) = collect(live: live, seeding: seeding) {
            t = Int32(nextState.count)
            nextState.append(to); mapStart.append(start)
            makeMoves(start, cells: Int(entries[Int(to)]) * rowWidth)
            makeLoop(start, cells: Int(entries[Int(to)]) * rowWidth, loop: to == state)
        } else {
            t = -2
        }
        if !off { trans[slot] = t }
        return t
    }

    /// The moves of the map at `start` over `cells` cells (%TRACKED-MOVES).
    private mutating func makeMoves(_ start: Int32, cells: Int) {
        let (first, count) = orderMoves(start, Array(0..<cells))
        moveStart.append(first)
        moveCount.append(count)
    }

    /// The moves of the map at `start` for `cells`, ordered; their first
    /// index and count.
    private mutating func orderMoves(_ start: Int32, _ cells: [Int]) -> (Int32, Int32) {
        var pending: [(target: Int, source: Int)] = []
        for cell in cells {
            let source = Int(maps[Int(start) + cell])
            if source != cell { pending.append((cell, source)) }
        }
        let first = moveTarget.count
        while !pending.isEmpty {
            // a move whose cell no move still to come reads
            if let i = pending.firstIndex(where: { move in !pending.contains { $0.source == move.target } }) {
                moveTarget.append(Int32(pending[i].target)); moveSource.append(Int32(pending[i].source))
                pending.remove(at: i)
            } else {
                // a ring: save one cell in the spare, and point its readers there
                let cell = pending[0].target
                moveTarget.append(Int32(spare)); moveSource.append(Int32(cell))
                for j in pending.indices where pending[j].source == cell { pending[j].source = spare }
            }
        }
        return (Int32(first), Int32(moveTarget.count - first))
    }

    /// For a transition at `start` from a list of `cells` cells to itself:
    /// its volatile moves and settling depth; else none.
    private mutating func makeLoop(_ start: Int32, cells: Int, loop: Bool) {
        guard loop else { volatileStart.append(-1); volatileCount.append(0); loopDepth.append(0); return }
        var volatile: [Int] = []
        var depth = 0
        for x in 0..<cells {
            var y = x, steps = 0
            while true {
                let source = Int(maps[Int(start) + y])
                if source == -1 { volatile.append(x); break }                 // the position
                if source == -2 { depth = Swift.max(depth, steps + 1); break } // unset
                if source == y { depth = Swift.max(depth, steps); break }      // copies itself
                if steps > cells { volatile.append(x); break }                 // goes round
                y = source
                steps += 1
            }
        }
        let (first, count) = orderMoves(start, volatile)
        volatileStart.append(first); volatileCount.append(count); loopDepth.append(Int32(depth))
    }

    /// Make transition `t`'s moves in `rows`, at position `pos`.
    @inline(__always)
    private static func move(_ t: Int, moveStart: [Int32], moveCount: [Int32], targets: [Int32], sources: [Int32],
                             rows: inout [Int], at pos: Int) {
        let first = Int(moveStart[t]), n = Int(moveCount[t])
        targets.withUnsafeBufferPointer { tp in
            sources.withUnsafeBufferPointer { sp in
                rows.withUnsafeMutableBufferPointer { rp in
                    for i in first..<(first + n) {
                        let source = Int(sp[i])
                        rp[Int(tp[i])] = source == -1 ? pos : (source == -2 ? -1 : rp[source])
                    }
                }
            }
        }
    }

    /// Make transition `t`'s moves: only its volatile ones once it has been
    /// taken its depth times running, all of them otherwise.
    @inline(__always)
    private func step(_ t: Int, _ lastT: inout Int, _ reps: inout Int, rows: inout [Int], at pos: Int) {
        let again = t == lastT
        if again && volatileStart[t] >= 0 && reps >= Int(loopDepth[t]) {
            TrackedRun.move(t, moveStart: volatileStart, moveCount: volatileCount, targets: moveTarget,
                            sources: moveSource, rows: &rows, at: pos)
        } else {
            TrackedRun.move(t, moveStart: moveStart, moveCount: moveCount, targets: moveTarget,
                            sources: moveSource, rows: &rows, at: pos)
        }
        if again { reps += 1 } else { lastT = t; reps = 1 }
    }

    // MARK: - The run

    /// The groups of the match input[start, end), per group number its
    /// (start, end) or -1s — the Pike VM's, pinned at `start` — or nil when
    /// this engine is off or could not keep its states.
    mutating func run(_ input: Input, start: Int, end: Int, into out: inout [Int]) -> Bool {
        if off { return false }
        let t0 = initial(atStart: start == 0, atEnd: start == input.count)
        guard t0 >= 0, !off else { return false }
        // the rows, one set made over in place, moved out of the struct for
        // the run (a method handed one of the struct's own arrays inout made
        // Swift copy it at every character: G4 2.06 -> 8.5 ms, 2026-10-16)
        var rows = current
        current = []
        defer { current = rows }
        if rows.count < spare + 1 { rows = [Int](repeating: -1, count: spare + 1) }
        TrackedRun.move(Int(t0), moveStart: moveStart, moveCount: moveCount, targets: moveTarget,
                        sources: moveSource, rows: &rows, at: start)
        var state = Int(nextState[Int(t0)])
        var pos = start
        var lastT = -1, reps = 0
        while pos < end {
            let (c, length) = input.scalar(at: pos)
            let t = transition(Int32(state), c, alphabet.classOf(c), last: pos + length == input.count)
            if off || t < 0 { return false }
            step(Int(t), &lastT, &reps, rows: &rows, at: pos + length)
            state = Int(nextState[Int(t)])
            pos += length
        }
        guard accepting[state] else { return false }
        let base = (Int(entries[state]) - 1) * rowWidth
        let g = program.groupCount + 1
        for n in 1..<g {
            if rows[base + g + 2 * n] >= 0 {
                out[2 * n] = rows[base + g + 2 * n]
                out[2 * n + 1] = rows[base + g + 2 * n + 1]
            } else {
                out[2 * n] = -1
                out[2 * n + 1] = -1
            }
        }
        return true
    }

    /// What a seeded search found.
    enum Found {
        /// its groups written in the caller's `out`
        case match(start: Int, end: Int)
        case none
        /// not answered here: no match within `budget` characters (a long gap,
        /// for the caller's sums), or the lists could not serve
        case fallback(gap: Bool)
    }

    /// The leftmost-first match at or after `from` and its groups, in one
    /// pass (TRACKED-SEARCH). It is no way to cross text with no match in
    /// it: having read `budget` characters with none in hand it gives up.
    mutating func search(_ input: Input, from: Int, budget: Int, into out: inout [Int]) -> Found {
        precondition(seeded)
        if off { return .fallback(gap: false) }
        let t0 = initial(atStart: from == 0, atEnd: from == input.count)
        guard t0 >= 0, !off else { return .fallback(gap: false) }
        var rows = current
        current = []
        defer { current = rows }
        if rows.count < spare + 1 { rows = [Int](repeating: -1, count: spare + 1) }
        TrackedRun.move(Int(t0), moveStart: moveStart, moveCount: moveCount, targets: moveTarget,
                        sources: moveSource, rows: &rows, at: from)
        var state = Int(nextState[Int(t0)])
        var pos = from
        let end = input.count
        let giveUp = from + budget
        var lastT = -1, reps = 0
        var bestEnd = -1, bestStart = -1
        var bestRow = bestKept
        bestKept = []
        defer { bestKept = bestRow }
        if bestRow.count < width { bestRow = [Int](repeating: -1, count: width) }
        // the match in hand: the list's accept, its row and where it began
        func keep(_ state: Int, _ pos: Int, _ rows: [Int]) {
            guard accepting[state] else { return }
            let base = (Int(entries[state]) - 1) * rowWidth
            for c in 0..<width { bestRow[c] = rows[base + c] }
            bestStart = rows[base + width]
            bestEnd = pos
        }
        while true {
            if pos >= end { keep(state, pos, rows); break }
            if bestEnd < 0 && pos > giveUp && seedings[state] { return .fallback(gap: true) }
            let (c, length) = input.scalar(at: pos)
            let t = transition(Int32(state), c, alphabet.classOf(c), last: pos + length == end)
            if off { return .fallback(gap: false) }
            if t < 0 {
                // nothing left: with a match in hand, nothing can replace it
                keep(state, pos, rows)
                if seedings[state] { return .fallback(gap: false) }
                break
            }
            let next = Int(nextState[Int(t)])
            // an accept is the match in hand, a later one replacing it: kept
            // only where the next list has none
            if !accepting[next] { keep(state, pos, rows) }
            step(Int(t), &lastT, &reps, rows: &rows, at: pos + length)
            state = next
            pos += length
        }
        guard bestEnd >= 0 else { return .none }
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
        return .match(start: bestStart, end: bestEnd)
    }
}
