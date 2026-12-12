/// The backtracking executor — heddle's EXECUTE-BACKTRACKING — the reference
/// for every answer, and the engine for back-references and look-arounds.
///
/// heddle recurses; this keeps an explicit stack, so a long input cannot run
/// the thread's stack out. A choice point is a state and position to resume
/// at; every other entry undoes one write (a capture, a group's pending
/// start, a loop iteration's start) when the path through it fails, as
/// heddle's recursion undoes them on return.
struct Backtracker {
    let program: Program
    let input: Input
    /// Steps left in this search, across every start position it tries.
    var stepsLeft: Int
    let stepLimit: Int

    /// Per group number: the committed (start, end), or -1s.
    var slots: [Int]
    /// Per group number: a pending start.
    var opens: [Int]
    /// Per loop (its loopBack index): where its current iteration began.
    var loopStarts: [Int: Int] = [:]
    /// Per counted repetition: the iterations taken on this path.
    var counts: [Int]

    private enum Frame {
        case resume(state: Int, pos: Int)
        case restoreSlot(group: Int, start: Int, end: Int)
        case restoreOpen(group: Int, pos: Int)
        case restoreLoop(key: Int, pos: Int?)
        case restoreCount(counter: Int, value: Int)
        /// A lazy counted repetition's choice to iterate once more.
        case resumeIteration(state: Int, pos: Int, counter: Int)
        /// Put the captures back as they were before a positive lookahead's
        /// body matched, when what follows it fails.
        case restoreCaptures(slots: [Int], opens: [Int])
    }

    init(program: Program, input: Input, stepLimit: Int) {
        self.program = program
        self.input = input
        self.stepLimit = stepLimit
        self.stepsLeft = stepLimit
        self.slots = Array(repeating: -1, count: 2 * (program.groupCount + 1))
        self.opens = Array(repeating: -1, count: program.groupCount + 1)
        self.counts = Array(repeating: 0, count: program.counterCount)
    }

    /// The end of the first match from `start`, by the pattern's priority,
    /// with the captures in `slots`; nil when none starts there.
    mutating func match(at start: Int) throws -> Int? {
        for i in slots.indices { slots[i] = -1 }
        for i in opens.indices { opens[i] = -1 }
        loopStarts.removeAll(keepingCapacity: true)
        return try run(from: program.start, at: start)
    }

    /// Run the machine from `state` at `pos` to its first `accept`. On
    /// success the captures stand as that path left them; on failure they
    /// are as they were.
    private mutating func run(from state: Int, at pos: Int) throws -> Int? {
        var stack: [Frame] = [.resume(state: state, pos: pos)]
        let multiline = program.multiline
        while let frame = stack.popLast() {
            var state: Int
            var pos: Int
            switch frame {
            case .resume(let s, let p): state = s; pos = p
            case .restoreSlot(let g, let s, let e): slots[2 * g] = s; slots[2 * g + 1] = e; continue
            case .restoreOpen(let g, let p): opens[g] = p; continue
            case .restoreLoop(let key, let p): loopStarts[key] = p; continue
            case .restoreCount(let c, let v): counts[c] = v; continue
            case .resumeIteration(let s, let p, let c):
                stack.append(.restoreCount(counter: c, value: counts[c]))
                counts[c] += 1
                state = s; pos = p
            case .restoreCaptures(let s, let o): slots = s; opens = o; continue
            }
            // follow this path until it fails (back to the stack) or accepts
            path: while true {
                stepsLeft -= 1
                if stepsLeft < 0 { throw HeddleError.backtrackLimitExceeded(limit: stepLimit) }
                switch program.insts[state] {
                case .accept:
                    return pos
                case .epsilon(let next), .loopExit(let next):
                    state = next
                case .char(let set, let next):
                    guard pos < input.count else { break path }
                    let (c, length) = input.scalar(at: pos)
                    guard set.contains(c) else { break path }
                    state = next
                    pos += length
                case .split(let first, let second):
                    stack.append(.resume(state: second, pos: pos))
                    state = first
                case .groupOpen(let g, let next):
                    stack.append(.restoreOpen(group: g, pos: opens[g]))
                    opens[g] = pos
                    state = next
                case .groupClose(let g, let next):
                    stack.append(.restoreSlot(group: g, start: slots[2 * g], end: slots[2 * g + 1]))
                    slots[2 * g] = opens[g]
                    slots[2 * g + 1] = pos
                    state = next
                case .assert(let kind, let next):
                    guard input.check(kind, at: pos, multiline: multiline) else { break path }
                    state = next
                case .loopEnter(let back, let next):
                    // %BACKTRACK-LOOP-STATE: record where the iteration began
                    stack.append(.restoreLoop(key: back, pos: loopStarts[back]))
                    loopStarts[back] = pos
                    state = next
                case .loopBack(let split, let exit):
                    if loopStarts[state] == pos {
                        // the iteration consumed nothing: move on (PCRE2)
                        state = exit
                    } else {
                        stack.append(.restoreLoop(key: state, pos: loopStarts[state]))
                        loopStarts[state] = pos
                        state = split
                    }
                case .backref(let g, let next):
                    // a group that captured nothing: the zero-length string
                    // (F&O 3.1 §5.6.1.4), where Perl's rule fails
                    let gs = slots[2 * g], ge = slots[2 * g + 1]
                    if gs < 0 || ge < 0 { state = next; continue path }
                    guard let end = repeats(gs, ge, at: pos) else { break path }
                    state = next
                    pos = end
                case .groupReset(let groups, let next):
                    // an iteration's start: its back-references see none of
                    // an earlier iteration's captures (%COMPILE-ITERATION)
                    for g in groups {
                        stack.append(.restoreSlot(group: g, start: slots[2 * g], end: slots[2 * g + 1]))
                        slots[2 * g] = -1
                        slots[2 * g + 1] = -1
                    }
                    state = next
                case .countInit(let c, let next):
                    stack.append(.restoreCount(counter: c, value: counts[c]))
                    counts[c] = 0
                    state = next
                case .countTop(let c, let min, let max, let lazy, let body, let exit):
                    let n = counts[c]
                    if n < min {
                        stack.append(.restoreCount(counter: c, value: n))
                        counts[c] = n + 1
                        state = body
                    } else if let max, n >= max {
                        state = exit
                    } else if lazy {
                        // try leaving first; the choice point iterates
                        stack.append(.resumeIteration(state: body, pos: pos, counter: c))
                        state = exit
                    } else {
                        stack.append(.resume(state: exit, pos: pos))
                        stack.append(.restoreCount(counter: c, value: n))
                        counts[c] = n + 1
                        state = body
                    }
                case .look(let look, let next):
                    guard try lookHolds(look, at: pos, stack: &stack) else { break path }
                    state = next
                }
            }
        }
        return nil
    }

    /// Does the text at `pos` repeat input[gs, ge)? Under the i flag by the
    /// fold, character by character. The end of the repeat, or nil.
    private func repeats(_ gs: Int, _ ge: Int, at pos: Int) -> Int? {
        if !program.caseInsensitive {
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

    /// %BACKTRACK-LOOK. A lookahead's body is asked once, its first way of
    /// matching the only one; a positive one's captures stay for what
    /// follows, and are put back if that fails. A lookbehind's alternatives
    /// each read a fixed number of characters ending here.
    private mutating func lookHolds(_ look: Program.Look, at pos: Int, stack: inout [Frame]) throws -> Bool {
        if look.behind {
            var held = false
            for body in look.bodies {
                guard let from = input.back(body.length, from: pos) else { continue }
                let savedSlots = slots, savedOpens = opens
                let end = try run(from: body.start, at: from)
                slots = savedSlots; opens = savedOpens
                if end == pos { held = true; break }
            }
            return held != look.negated
        }
        let savedSlots = slots, savedOpens = opens
        let savedLoops = loopStarts
        let matched = try run(from: look.bodies[0].start, at: pos) != nil
        loopStarts = savedLoops
        if look.negated {
            slots = savedSlots; opens = savedOpens
            return !matched
        }
        if matched { stack.append(.restoreCaptures(slots: savedSlots, opens: savedOpens)) }
        return matched
    }
}
