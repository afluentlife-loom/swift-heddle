/// The backtracker again, on a flat program: what Backtracker answers, it
/// answers, step for step, but its program is a table of Int32s, its
/// classes bitmaps and flat ranges, its stack Ints, and nothing is made per
/// search (ICU's rematch.cpp is built so: one op array, one Int stack).
///
/// Two modes. Exact: one step an instruction, as Backtracker counts, so the
/// step limit (XPDY0130) falls where heddle's does; it serves the patterns
/// only a backtracker can (back-references, look-arounds, counters).
/// Budgeted: a loop over one class is one run (ICU's LOOP_SR: take the
/// whole run, leave one choice point, give a character back per retreat),
/// and past its budget the search gives up quietly for the linear engines
/// to answer; it serves regular patterns whose groups are wanted, where its
/// leftmost-first path is the Pike VM's.

/// Program, flattened (FLAT). Made once per scratch; read only after.
final class FlatProgram: @unchecked Sendable {
    // per state, at 4 × state: op, a, b, c
    static let accept: Int32 = 0, char: Int32 = 1, epsilon: Int32 = 2, split: Int32 = 3,
               groupOpen: Int32 = 4, groupClose: Int32 = 5, assert: Int32 = 6, backref: Int32 = 7,
               loopEnter: Int32 = 8, loopBack: Int32 = 9, look: Int32 = 10, countInit: Int32 = 11,
               countTop: Int32 = 12, groupReset: Int32 = 13

    let code: UnsafeMutableBufferPointer<Int32>
    /// per class (one a character instruction, in order): its ASCII
    /// members, two words, and past ASCII the set itself, searched there
    let ascii: UnsafeMutableBufferPointer<UInt64>
    let classes: [CharSet]
    /// per run (a loop over one class), at 4 × run: class, first required,
    /// lazy, the loop's exit
    let runs: UnsafeMutableBufferPointer<Int32>
    /// per countTop, at 4 × index: counter, min, max (-1 none), lazy
    let counted: UnsafeMutableBufferPointer<Int32>
    /// the groups each groupReset clears, end to end: a groupReset state
    /// holds its offset here and its count
    let resets: UnsafeMutableBufferPointer<Int32>
    let anchors: [Node.Anchor]
    let looks: [Program.Look]
    let states: Int
    let start: Int
    let groupCount: Int
    let counterCount: Int
    let multiline: Bool
    let caseInsensitive: Bool
    /// Where a match may begin, for the budgeted search: every path from the
    /// start meets a line-start assertion before it reads (`^` under m), or
    /// the bytes a match's first character can begin with (nil: any place,
    /// as when a match may be empty).
    let lineStarts: Bool
    let firstBytes: UnsafeMutableBufferPointer<Bool>?

    /// The flat program for `program`, or nil if it fails its verification
    /// (`verify`): a program that fails is never run, the checked engines
    /// answer instead. `tamper`, for the tests only, damages the code and
    /// the runs before they are verified.
    init?(_ program: Program, tamper: ((inout [Int32], inout [Int32]) -> Void)? = nil) {
        states = program.insts.count
        start = program.start
        groupCount = program.groupCount
        counterCount = program.counterCount
        multiline = program.multiline
        caseInsensitive = program.caseInsensitive

        var code = [Int32](repeating: 0, count: 4 * Swift.max(1, states))
        // one class a character instruction, by state: sharing them by hash
        // cost a fresh compile of (\w+)@(\w+) more than its scan (X7)
        var classes: [CharSet] = []
        var classOfState = [Int32](repeating: -1, count: states)
        for (i, inst) in program.insts.enumerated() {
            if case .char(let set, _) = inst { classOfState[i] = Int32(classes.count); classes.append(set) }
        }
        var anchors: [Node.Anchor] = [], looks: [Program.Look] = []
        var counted: [Int32] = []
        var resets: [Int32] = []
        for (i, inst) in program.insts.enumerated() {
            let at = 4 * i
            func put(_ op: Int32, _ a: Int, _ b: Int, _ c: Int = 0) {
                code[at] = op; code[at + 1] = Int32(a); code[at + 2] = Int32(b); code[at + 3] = Int32(c)
            }
            switch inst {
            case .accept: put(FlatProgram.accept, 0, 0)
            case .char(_, let next): put(FlatProgram.char, Int(classOfState[i]), next)
            case .epsilon(let next), .loopExit(let next): put(FlatProgram.epsilon, 0, next)
            case .split(let first, let second): put(FlatProgram.split, first, second)
            case .groupOpen(let g, let next): put(FlatProgram.groupOpen, g, next)
            case .groupClose(let g, let next): put(FlatProgram.groupClose, g, next)
            case .assert(let kind, let next):
                anchors.append(kind)
                put(FlatProgram.assert, anchors.count - 1, next)
            case .backref(let g, let next): put(FlatProgram.backref, g, next)
            case .groupReset(let groups, let next):
                put(FlatProgram.groupReset, resets.count, next, groups.count)
                resets += groups.map { Int32($0) }
            case .loopEnter(let back, let next): put(FlatProgram.loopEnter, back, next, -1)
            case .loopBack(let split, let exit): put(FlatProgram.loopBack, split, exit)
            case .look(let look, let next):
                looks.append(look)
                put(FlatProgram.look, looks.count - 1, next)
            case .countInit(let c, let next): put(FlatProgram.countInit, c, next)
            case .countTop(let c, let min, let max, let lazy, let body, let exit):
                counted += [Int32(c), Int32(min), Int32(max ?? -1), lazy ? 1 : 0]
                put(FlatProgram.countTop, body, exit, counted.count / 4 - 1)
            }
        }

        // a loop over one class: enter → [split →] char → epsilons → back →
        // split(char, exit) (or (exit, char), lazy)
        var runs: [Int32] = []
        for (i, inst) in program.insts.enumerated() {
            guard case .loopEnter(let back, let next) = inst,
                  case .loopBack(let split, let exit) = program.insts[back],
                  case .split(let first, let second) = program.insts[split] else { continue }
            let lazy = first == exit
            let body = lazy ? second : first
            guard lazy ? second != exit : second == exit,
                  case .char(_, var after) = program.insts[body] else { continue }
            while case .epsilon(let n) = program.insts[after] { after = n }
            guard after == back, next == body || next == split else { continue }
            runs += [classOfState[body], next == body ? 1 : 0, lazy ? 1 : 0, Int32(exit)]
            code[4 * i + 3] = Int32(runs.count / 4 - 1)
        }

        var ascii: [UInt64] = []
        ascii.reserveCapacity(2 * classes.count)
        for set in classes { ascii.append(set.asciiLow); ascii.append(set.asciiHigh) }

        tamper?(&code, &runs)
        if let fault = FlatProgram.verify(code: code, states: states, start: program.start, runs: runs,
                                          counted: counted, classCount: classes.count, ascii: ascii,
                                          anchorCount: anchors.count, looks: looks,
                                          groupCount: program.groupCount, counterCount: program.counterCount,
                                          resets: resets) {
            // heddle's bug, unless the tests damaged it on purpose
            if tamper == nil { assertionFailure("a FlatProgram fails its verification: \(fault)") }
            return nil
        }

        func buffer<T>(_ a: [T]) -> UnsafeMutableBufferPointer<T> {
            let p = UnsafeMutableBufferPointer<T>.allocate(capacity: Swift.max(1, a.count))
            _ = p.initialize(from: a)
            return p
        }
        self.code = buffer(code)
        self.ascii = buffer(ascii)
        self.classes = classes
        self.runs = buffer(runs)
        self.counted = buffer(counted)
        self.resets = buffer(resets)
        self.anchors = anchors
        self.looks = looks

        // where a match may begin
        lineStarts = program.multiline && FlatProgram.allPathsMeetLineStart(program)
        if let table = FlatProgram.firstSets(program) { firstBytes = buffer(table) } else { firstBytes = nil }
    }

    deinit {
        code.deallocate(); ascii.deallocate()
        runs.deallocate(); counted.deallocate(); resets.deallocate(); firstBytes?.deallocate()
    }

    /// Whether class `k` holds `c`.
    @inline(__always)
    func has(_ k: Int, _ c: UInt32) -> Bool {
        if c < 64 { return ascii[2 * k] & (1 << UInt64(c)) != 0 }
        if c < 128 { return ascii[2 * k + 1] & (1 << UInt64(c - 64)) != 0 }
        return classes[k].contains(c)
    }

    // MARK: - Verification

    /// The invariants the run loop reads by, unchecked, established here once
    /// (WebAssembly's validation, the JVM's verifier): the first one broken,
    /// or nil. A failure is heddle's bug, never a pattern's.
    ///
    /// - V1 every state's op is one of 0...13; the code has 4 × states cells.
    /// - V2 every state an op names (next, split's two, a loop's back, split
    ///   and exit, a count's body and exit, a look's bodies) is a state; the
    ///   start is a state.
    /// - V3 a class index is a class; `ascii` has two words a class.
    /// - V4 a group number is 0...groupCount (slots 2g, 2g+1 and opens g in
    ///   range); a back-reference's is 1...groupCount.
    /// - V5 an anchor index is an anchor; a look index a look, its bodies'
    ///   lengths not negative.
    /// - V6 a loop's back is a loopBack state (loops[] has a cell a state),
    ///   and its run, if any, is a run.
    /// - V7 a run's class is a class, its flags 0 or 1, its exit a state.
    /// - V8 a count's counter is a counter, its info four cells in
    ///   `counted`, min not negative, max -1 (none) or at least min.
    /// - V9 a group reset's groups are a span of `resets`, each 1...groupCount.
    static func verify(code: [Int32], states: Int, start: Int, runs: [Int32], counted: [Int32],
                       classCount: Int, ascii: [UInt64], anchorCount: Int, looks: [Program.Look],
                       groupCount: Int, counterCount: Int, resets: [Int32] = []) -> String? {
        func isState(_ x: Int32) -> Bool { x >= 0 && Int(x) < states }
        guard code.count == 4 * Swift.max(1, states) else { return "V1: code is \(code.count) cells for \(states) states" }
        guard states > 0, start >= 0, start < states else { return "V2: start \(start) of \(states)" }
        guard ascii.count == 2 * classCount else { return "V3: \(ascii.count) ascii words for \(classCount) classes" }
        guard runs.count % 4 == 0, counted.count % 4 == 0 else { return "V7/V8: a table not of fours" }
        for r in stride(from: 0, to: runs.count, by: 4) {
            guard runs[r] >= 0, Int(runs[r]) < classCount else { return "V7: run \(r / 4)'s class \(runs[r])" }
            guard runs[r + 1] == 0 || runs[r + 1] == 1, runs[r + 2] == 0 || runs[r + 2] == 1 else {
                return "V7: run \(r / 4)'s flags"
            }
            guard isState(runs[r + 3]) else { return "V7: run \(r / 4)'s exit \(runs[r + 3])" }
        }
        for i in 0..<states {
            let op = code[4 * i], a = code[4 * i + 1], b = code[4 * i + 2], c = code[4 * i + 3]
            // described only when one fails: made for every state, the string
            // cost a fresh compile's first search a microsecond (X7 +6%)
            var at: String { "state \(i) (op \(op))" }
            switch op {
            case 0: break
            case 1:
                guard a >= 0, Int(a) < classCount else { return "V3: \(at): class \(a)" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
            case 2: guard isState(b) else { return "V2: \(at): next \(b)" }
            case 3: guard isState(a), isState(b) else { return "V2: \(at): split \(a), \(b)" }
            case 4, 5:
                guard a >= 0, Int(a) <= groupCount else { return "V4: \(at): group \(a)" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
            case 6:
                guard a >= 0, Int(a) < anchorCount else { return "V5: \(at): anchor \(a)" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
            case 7:
                guard a >= 1, Int(a) <= groupCount else { return "V4: \(at): back-reference \(a)" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
            case 8:
                guard isState(a), code[4 * Int(a)] == 9 else { return "V6: \(at): back \(a) not a loopBack" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
                guard c == -1 || (c >= 0 && 4 * Int(c) < runs.count) else { return "V6: \(at): run \(c)" }
            case 9: guard isState(a), isState(b) else { return "V2: \(at): split \(a), exit \(b)" }
            case 10:
                guard a >= 0, Int(a) < looks.count else { return "V5: \(at): look \(a)" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
                for body in looks[Int(a)].bodies {
                    guard body.length >= 0, isState(Int32(body.start)) else { return "V5: \(at): a body" }
                }
            case 11:
                guard a >= 0, Int(a) < counterCount else { return "V8: \(at): counter \(a)" }
                guard isState(b) else { return "V2: \(at): next \(b)" }
            case 12:
                guard isState(a), isState(b) else { return "V2: \(at): body \(a), exit \(b)" }
                guard c >= 0, 4 * Int(c) + 3 < counted.count else { return "V8: \(at): info \(c)" }
                let k = 4 * Int(c)
                guard counted[k] >= 0, Int(counted[k]) < counterCount else { return "V8: \(at): counter \(counted[k])" }
                guard counted[k + 1] >= 0, counted[k + 2] == -1 || counted[k + 2] >= counted[k + 1] else {
                    return "V8: \(at): bounds \(counted[k + 1]), \(counted[k + 2])"
                }
            case 13:
                guard a >= 0, c >= 1, Int(a) + Int(c) <= resets.count else { return "V9: \(at): resets \(a), \(c)" }
                for k in Int(a)..<Int(a + c) where resets[k] < 1 || Int(resets[k]) > groupCount {
                    return "V9: \(at): group \(resets[k])"
                }
                guard isState(b) else { return "V2: \(at): next \(b)" }
            default: return "V1: \(at): no such op"
            }
        }
        return nil
    }

    /// Every path from the start meets `^` (under m) or `\A` before it reads
    /// a character or accepts.
    private static func allPathsMeetLineStart(_ program: Program) -> Bool {
        var seen = [Bool](repeating: false, count: program.insts.count)
        func holds(_ s: Int) -> Bool {
            if seen[s] { return true }   // a cycle reads nothing new
            seen[s] = true
            switch program.insts[s] {
            case .assert(let kind, let next):
                return kind == .lineStart || kind == .start ? true : holds(next)
            case .epsilon(let n), .loopExit(let n), .groupOpen(_, let n), .groupClose(_, let n),
                 .groupReset(_, let n), .loopEnter(_, let n), .countInit(_, let n):
                return holds(n)
            case .split(let a, let b): return holds(a) && holds(b)
            case .loopBack(let split, let exit): return holds(split) && holds(exit)
            default: return false
            }
        }
        return holds(program.start)
    }

    /// The bytes a match's first character can begin with, or nil when a
    /// match may read nothing first (empty, or a back-reference or a look
    /// first, or a counter).
    private static func firstSets(_ program: Program) -> [Bool]? {
        var table = [Bool](repeating: false, count: 256)
        var seen = [Bool](repeating: false, count: program.insts.count)
        func walk(_ s: Int) -> Bool {
            if seen[s] { return true }
            seen[s] = true
            switch program.insts[s] {
            case .char(let set, _):
                for c in 0..<64 where set.asciiLow & (1 << UInt64(c)) != 0 { table[c] = true }
                for c in 0..<64 where set.asciiHigh & (1 << UInt64(c)) != 0 { table[64 + c] = true }
                if set.bounds.last.map({ $0 >= 128 }) ?? false {
                    for b in 0xC2...0xF4 { table[b] = true }
                }
                return true
            case .assert(_, let n), .epsilon(let n), .loopExit(let n), .groupOpen(_, let n),
                 .groupClose(_, let n), .groupReset(_, let n), .loopEnter(_, let n):
                return walk(n)
            case .split(let a, let b): return walk(a) && walk(b)
            case .loopBack(let split, let exit): return walk(split) && walk(exit)
            default: return false
            }
        }
        return walk(program.start) ? table : nil
    }
}

/// A run's cells in memory of their own: frames, groups, pending starts,
/// loop starts, counters. As Swift arrays every write asked whether the
/// array was shared, through a stub call: a fifth of C16 (2026-10-17).
///
/// The frames' pointer and room are kept in Work, a value, where Swift
/// proves exclusive access as it compiles; read from here, a class's vars,
/// each read was a check at run time (13% of X7). This owns the memory.
final class Cells {
    /// the frames' storage, for deinit: Work's copy is the one in use
    private var owned: UnsafeMutablePointer<Int>
    let slots: UnsafeMutablePointer<Int>, opens: UnsafeMutablePointer<Int>
    let loops: UnsafeMutablePointer<Int>, counts: UnsafeMutablePointer<Int>
    let slotCount: Int, openCount: Int, loopCount: Int, counterCount: Int

    static let firstCapacity = 256

    init(groups: Int, states: Int, counters: Int) {
        owned = .allocate(capacity: Cells.firstCapacity)
        slotCount = 2 * (groups + 1); openCount = groups + 1; loopCount = states; counterCount = counters
        slots = .allocate(capacity: slotCount); slots.initialize(repeating: -1, count: slotCount)
        opens = .allocate(capacity: openCount); opens.initialize(repeating: -1, count: openCount)
        loops = .allocate(capacity: Swift.max(1, loopCount)); loops.initialize(repeating: -1, count: Swift.max(1, loopCount))
        counts = .allocate(capacity: Swift.max(1, counters)); counts.initialize(repeating: 0, count: Swift.max(1, counters))
    }

    /// The last match's captures, per group number (start, end) or -1s.
    func copySlots(into out: inout [Int]) {
        let slots = self.slots, n = slotCount
        out.withUnsafeMutableBufferPointer { $0.baseAddress!.update(from: slots, count: n) }
    }

    /// The frames' storage of `capacity` cells, now with room for `needed`,
    /// the frames kept: the new storage and its room.
    func grow(_ capacity: Int, _ needed: Int) -> (UnsafeMutablePointer<Int>, Int) {
        var c = capacity
        while c < needed { c *= 2 }
        let bigger = UnsafeMutablePointer<Int>.allocate(capacity: c)
        bigger.moveInitialize(from: owned, count: capacity)
        owned.deallocate()
        owned = bigger
        return (bigger, c)
    }

    /// The storage when made.
    var first: UnsafeMutablePointer<Int> { owned }

    deinit {
        owned.deallocate(); slots.deallocate(); opens.deallocate(); loops.deallocate(); counts.deallocate()
    }
}

/// Not to be copied while in use: a copy shares its Cells, and the frames'
/// storage one grows the other would still point at. The scratch holds the
/// one there is.
struct FastBacktracker {
    let flat: FlatProgram
    private var work: Work

    /// What a run works in, moved out of `self` for the run and back.
    struct Work {
        let cells: Cells
        // the frames' storage and room (Cells owns it)
        var stack: UnsafeMutablePointer<Int>
        var capacity = Cells.firstCapacity
        // captures saved for look-arounds
        var saves: [Int] = []
        var steps = 0
        var budgeted = false
        /// the frames' height
        var sp = 0
    }

    enum Found { case match(start: Int, end: Int), none, gaveUp }

    /// Nil when the flat program fails its verification: the caller then
    /// uses the checked engines.
    init?(program: Program) {
        guard let flat = FlatProgram(program) else { return nil }
        self.flat = flat
        let cells = Cells(groups: flat.groupCount, states: flat.states, counters: flat.counterCount)
        work = Work(cells: cells, stack: cells.first)
    }

    /// The captures of the last match, per group number (start, end) or
    /// -1s, written in `out` (2 × (groupCount + 1) cells).
    mutating func slots(into out: inout [Int]) { work.cells.copySlots(into: &out) }

    /// The cells, to read the last match's captures from (Cells.copySlots)
    /// without holding this engine: `scratch.fast!.slots(into:
    /// &scratch.caps)` is two overlapping accesses to the scratch, which
    /// Swift settled by copying (8% of R12). Mutating, as a plain getter
    /// read through an optional copies the struct.
    mutating func cellsRef() -> Cells { work.cells }

    /// Backtracker's search, exactly: each start from `from` in turn, steps
    /// counted across them all, past `stepLimit` an error.
    mutating func firstExact(_ input: Input, from: Int, anchored: Bool, stepLimit: Int) throws -> (Int, Int)? {
        work.steps = stepLimit
        work.budgeted = false
        var pos = from
        while pos <= input.count {
            FastBacktracker.reset(&work)
            let end = try FastBacktracker.run(flat, input, &work, state: flat.start, pos: pos, stepLimit: stepLimit)
            if end >= 0 { return (pos, end) }
            if anchored || pos == input.count { break }
            pos += input.scalar(at: pos).length
        }
        return nil
    }

    /// The leftmost-first match at or after `from`, its groups in `slots`,
    /// in at most `budget` steps; past them, gaveUp.
    mutating func firstBudgeted(_ input: Input, from: Int, anchored: Bool, budget: Int) -> Found {
        work.steps = budget
        work.budgeted = true
        let flat = self.flat
        let bytes = input.bytes, end = input.count
        var pos = from
        // once: a failed start leaves every write undone by its frames
        FastBacktracker.reset(&work)
        while pos <= end {
            // to the next place a match may begin
            if !anchored {
                if flat.lineStarts {
                    if pos > 0 && bytes[pos - 1] != 0x0A {
                        while pos < end && bytes[pos - 1] != 0x0A { pos += 1 }
                        if pos > 0 && bytes[pos - 1] != 0x0A { return .none }
                        if pos == end { return .none }   // ^ does not hold after a final newline
                    }
                } else if let first = flat.firstBytes {
                    while pos < end && !first[Int(bytes[pos])] { pos += 1 }
                    if pos == end { return .none }       // a match reads a character first
                }
            }
            let e: Int
            do { e = try FastBacktracker.run(flat, input, &work, state: flat.start, pos: pos, stepLimit: 0) }
            catch { return .gaveUp }
            if e >= 0 { return .match(start: pos, end: e) }
            if e == -2 { return .gaveUp }
            if anchored || pos == end { break }
            pos += input.scalar(at: pos).length
        }
        return .none
    }

    @inline(__always)
    private static func reset(_ w: inout Work) {
        let c = w.cells
        c.slots.update(repeating: -1, count: c.slotCount)
        c.opens.update(repeating: -1, count: c.openCount)
        c.loops.update(repeating: -1, count: c.loopCount)
        w.sp = 0
        w.saves.removeAll(keepingCapacity: true)
    }

    /// Backtracker.run: from `state` at `pos` to the first accept, its end;
    /// -1 when none; -2 when a budgeted run is out of steps. Frames above
    /// the height on entry are this run's, and gone on return.
    ///
    /// Frames (kind, a, b, c): 0 resume (state, pos); 1 slot (group, start,
    /// end); 2 open (group, pos); 3 loop (key, pos); 4 count (counter,
    /// value); 5 iterate (state, pos, counter); 6 captures (saves offset);
    /// 7 run (run, floor, at); 8 lazy run (run, at). Ops by literal, so the
    /// switches are jump tables: FlatProgram's constants name them.
    ///
    /// Why the unchecked reads are safe. From the verification, once per
    /// program (FlatProgram.verify): `code[4 * state ...]` by V1 and V2, as
    /// every state stored or pushed came from the code; a class by V3; slots
    /// and opens by V4 (cells.slotCount = 2 × (groupCount + 1)), and by V9
    /// a reset's; anchors and
    /// looks by V5; loops[] by V2 and V6 (a cell a state); runs by V6 and V7;
    /// counts and counted by V8. From the input: `bytes[pos]` only after
    /// `pos < end`, and a scalar's length never runs past the end, the
    /// bytes being a String's valid UTF-8 (D1); a give-back steps back from
    /// a position above its floor, so stays at or above it (D2). The one
    /// bound that moves, the frames' room, is checked where frames are
    /// pushed (D3).
    private static func run(_ f: FlatProgram, _ input: Input, _ w: inout Work, state s0: Int, pos p0: Int,
                            stepLimit: Int) throws -> Int {
        let code = f.code, runs = f.runs
        let bytes = input.bytes, end = input.count
        let cells = w.cells
        let slots = cells.slots, opens = cells.opens, loops = cells.loops, counts = cells.counts
        var stack = w.stack, cap = w.capacity
        let base = w.sp
        var sp = base
        var steps = w.steps
        let budgeted = w.budgeted
        @inline(__always) func push(_ k: Int, _ a: Int, _ b: Int, _ c: Int) {
            if sp + 4 > cap { (stack, cap) = cells.grow(cap, sp + 4); w.stack = stack; w.capacity = cap }
            stack[sp] = k; stack[sp + 1] = a; stack[sp + 2] = b; stack[sp + 3] = c
            sp += 4
        }
        push(0, s0, p0, 0)
        while sp > base {
            sp -= 4
            let kind = stack[sp], a = stack[sp + 1], b = stack[sp + 2], c = stack[sp + 3]
            var state: Int, pos: Int
            switch kind {
            case 0: state = a; pos = b
            case 1: slots[2 * a] = b; slots[2 * a + 1] = c; continue
            case 2: opens[a] = b; continue
            case 3: loops[a] = b; continue
            case 4: counts[a] = b; continue
            case 5:
                push(4, c, counts[c], 0)
                counts[c] += 1
                state = a; pos = b
            case 6:
                for i in 0..<cells.slotCount { slots[i] = w.saves[a + i] }
                for i in 0..<cells.openCount { opens[i] = w.saves[a + cells.slotCount + i] }
                w.saves.removeLast(w.saves.count - a)
                continue
            case 7:
                // greedy: give one character back; b the floor, c where it stands
                let back = input.start(before: c)
                if back > b { push(7, a, b, back) }
                state = Int(runs[4 * a + 3]); pos = back
            default:
                // lazy: take one more; b where it stands
                guard b < end else { continue }
                let (ch, length) = scalarAt(bytes, b, input)
                guard f.has(Int(runs[4 * a]), ch) else { continue }
                push(8, a, b + length, 0)
                steps -= 1
                state = Int(runs[4 * a + 3]); pos = b + length
            }
            path: while true {
                steps -= 1
                if steps < 0 {
                    w.sp = base; w.steps = steps
                    if budgeted { return -2 }
                    throw HeddleError.backtrackLimitExceeded(limit: stepLimit)
                }
                let at = 4 * state
                switch code[at] {
                case 0: // accept
                    w.sp = base; w.steps = steps
                    return pos
                case 1: // char
                    guard pos < end else { break path }
                    let b0 = bytes[pos]
                    if b0 < 0x80 {
                        guard f.has(Int(code[at + 1]), UInt32(b0)) else { break path }
                        pos += 1
                    } else {
                        let (ch, length) = input.scalar(at: pos)
                        guard f.has(Int(code[at + 1]), ch) else { break path }
                        pos += length
                    }
                    state = Int(code[at + 2])
                case 2: // epsilon
                    state = Int(code[at + 2])
                case 3: // split
                    push(0, Int(code[at + 2]), pos, 0)
                    state = Int(code[at + 1])
                case 4: // group open
                    let g = Int(code[at + 1])
                    push(2, g, opens[g], 0)
                    opens[g] = pos
                    state = Int(code[at + 2])
                case 5: // group close
                    let g = Int(code[at + 1])
                    push(1, g, slots[2 * g], slots[2 * g + 1])
                    slots[2 * g] = opens[g]
                    slots[2 * g + 1] = pos
                    state = Int(code[at + 2])
                case 6: // assert
                    guard input.check(f.anchors[Int(code[at + 1])], at: pos, multiline: f.multiline) else { break path }
                    state = Int(code[at + 2])
                case 7: // back-reference; to a group that captured nothing,
                    // the zero-length string (F&O 3.1 §5.6.1.4)
                    let g = Int(code[at + 1])
                    let gs = slots[2 * g], ge = slots[2 * g + 1]
                    if gs < 0 || ge < 0 { state = Int(code[at + 2]); continue path }
                    guard let e = repeats(f, input, gs, ge, at: pos) else { break path }
                    state = Int(code[at + 2]); pos = e
                case 8: // loop enter
                    let r = Int(code[at + 3])
                    if budgeted && r >= 0 {
                        // the loop over one class as one run
                        let k = Int(runs[4 * r])
                        var p = pos
                        if runs[4 * r + 1] != 0 {
                            guard p < end else { break path }
                            let (ch, length) = scalarAt(bytes, p, input)
                            guard f.has(k, ch) else { break path }
                            p += length
                        }
                        if runs[4 * r + 2] != 0 {
                            push(8, r, p, 0)
                        } else {
                            let floor = p
                            while p < end {
                                let b0 = bytes[p]
                                if b0 < 0x80 {
                                    if !f.has(k, UInt32(b0)) { break }
                                    p += 1
                                } else {
                                    let (ch, length) = input.scalar(at: p)
                                    if !f.has(k, ch) { break }
                                    p += length
                                }
                            }
                            steps -= p - floor
                            if p > floor { push(7, r, floor, p) }
                        }
                        state = Int(runs[4 * r + 3]); pos = p
                        continue path
                    }
                    let back = Int(code[at + 1])
                    push(3, back, loops[back], 0)
                    loops[back] = pos
                    state = Int(code[at + 2])
                case 9: // loop back
                    if loops[state] == pos {
                        // the iteration consumed nothing: move on (PCRE2)
                        state = Int(code[at + 2])
                    } else {
                        push(3, state, loops[state], 0)
                        loops[state] = pos
                        state = Int(code[at + 1])
                    }
                case 11: // count init
                    let c = Int(code[at + 1])
                    push(4, c, counts[c], 0)
                    counts[c] = 0
                    state = Int(code[at + 2])
                case 12: // count top
                    let info = 4 * Int(code[at + 3])
                    let c = Int(f.counted[info]), min = Int(f.counted[info + 1]), max = Int(f.counted[info + 2])
                    let lazy = f.counted[info + 3] != 0
                    let body = Int(code[at + 1]), exit = Int(code[at + 2])
                    let n = counts[c]
                    if n < min {
                        push(4, c, n, 0)
                        counts[c] = n + 1
                        state = body
                    } else if max >= 0 && n >= max {
                        state = exit
                    } else if lazy {
                        push(5, body, pos, c)
                        state = exit
                    } else {
                        push(0, exit, pos, 0)
                        push(4, c, n, 0)
                        counts[c] = n + 1
                        state = body
                    }
                default: // 10, look; 13, group reset
                    // the reset shares the look's case and runs out of line:
                    // inline, its own case or this one, it cost the
                    // back-reference rows ~9% (C16, C20), and so did a
                    // never-reached placebo of it (plan-1054)
                    if code[at] == 13 {
                        // an iteration's start (%COMPILE-ITERATION), out of
                        // line, as a look is
                        w.sp = sp
                        resetGroups(f, &w, from: Int(code[at + 1]), count: Int(code[at + 3]))
                        sp = w.sp; stack = w.stack; cap = w.capacity
                        state = Int(code[at + 2])
                        continue path
                    }
                    w.sp = sp; w.steps = steps
                    let held = try lookHolds(f, input, &w, f.looks[Int(code[at + 1])], at: pos, stepLimit: stepLimit)
                    sp = w.sp; steps = w.steps
                    stack = w.stack; cap = w.capacity
                    guard held else { break path }
                    state = Int(code[at + 2])
                }
            }
        }
        w.sp = base; w.steps = steps
        return steps < 0 ? -2 : -1
    }

    /// A group reset (op 13): clear the groups `f.resets[from..<from+count]`,
    /// a slot frame (kind 1) pushed for each, so backtracking restores them.
    @inline(never)
    private static func resetGroups(_ f: FlatProgram, _ w: inout Work, from: Int, count: Int) {
        let slots = w.cells.slots
        for k in from..<from + count {
            let g = Int(f.resets[k])
            if w.sp + 4 > w.capacity { (w.stack, w.capacity) = w.cells.grow(w.capacity, w.sp + 4) }
            w.stack[w.sp] = 1; w.stack[w.sp + 1] = g
            w.stack[w.sp + 2] = slots[2 * g]; w.stack[w.sp + 3] = slots[2 * g + 1]
            w.sp += 4
            slots[2 * g] = -1; slots[2 * g + 1] = -1
        }
    }

    @inline(__always)
    private static func scalarAt(_ bytes: UnsafeBufferPointer<UInt8>, _ p: Int, _ input: Input) -> (UInt32, Int) {
        let b0 = bytes[p]
        if b0 < 0x80 { return (UInt32(b0), 1) }
        let (c, length) = input.scalar(at: p)
        return (c, length)
    }

    /// Backtracker.repeats.
    private static func repeats(_ f: FlatProgram, _ input: Input, _ gs: Int, _ ge: Int, at pos: Int) -> Int? {
        if !f.caseInsensitive {
            let length = ge - gs
            guard pos + length <= input.count else { return nil }
            for k in 0..<length where input.bytes[pos + k] != input.bytes[gs + k] { return nil }
            return pos + length
        }
        var p = pos, q = gs
        while q < ge {
            guard p < input.count else { return nil }
            let (a, la) = input.scalar(at: p)
            let (b, lb) = input.scalar(at: q)
            guard UnicodeClasses.fold(a) == UnicodeClasses.fold(b) else { return nil }
            p += la
            q += lb
        }
        return p
    }

    /// Backtracker.lookHolds, its saved captures on `saves`.
    private static func lookHolds(_ f: FlatProgram, _ input: Input, _ w: inout Work, _ look: Program.Look,
                                  at pos: Int, stepLimit: Int) throws -> Bool {
        let cells = w.cells
        let n = cells.slotCount, m = cells.openCount
        func save() -> Int {
            let at = w.saves.count
            w.saves.append(contentsOf: UnsafeBufferPointer(start: cells.slots, count: n))
            w.saves.append(contentsOf: UnsafeBufferPointer(start: cells.opens, count: m))
            return at
        }
        func restore(_ at: Int) {
            for i in 0..<n { cells.slots[i] = w.saves[at + i] }
            for i in 0..<m { cells.opens[i] = w.saves[at + n + i] }
        }
        if look.behind {
            var held = false
            for body in look.bodies {
                guard let from = input.back(body.length, from: pos) else { continue }
                let at = save()
                let e = try run(f, input, &w, state: body.start, pos: from, stepLimit: stepLimit)
                restore(at)
                w.saves.removeLast(w.saves.count - at)
                if e == -2 { return false }
                if e == pos { held = true; break }
            }
            return held != look.negated
        }
        let at = save()
        let savedLoops = Array(UnsafeBufferPointer(start: cells.loops, count: cells.loopCount))
        let e = try run(f, input, &w, state: look.bodies[0].start, pos: pos, stepLimit: stepLimit)
        for i in 0..<cells.loopCount { cells.loops[i] = savedLoops[i] }
        if e == -2 { restore(at); w.saves.removeLast(w.saves.count - at); return false }
        let matched = e >= 0
        if look.negated {
            restore(at)
            w.saves.removeLast(w.saves.count - at)
            return !matched
        }
        if matched {
            // the frame that puts the captures back if what follows fails
            if w.sp + 4 > w.capacity { (w.stack, w.capacity) = cells.grow(w.capacity, w.sp + 4) }
            let s = w.stack
            s[w.sp] = 6; s[w.sp + 1] = at; s[w.sp + 2] = 0; s[w.sp + 3] = 0
            w.sp += 4
        } else {
            w.saves.removeLast(w.saves.count - at)
        }
        return matched
    }
}
