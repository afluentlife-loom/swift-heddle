import Testing
@testable import Heddle

/// FastBacktracker against Backtracker, the reference it stands in for: on
/// every recorded pattern, from every start, the same match, the same
/// groups and the same step limit; budgeted, the same answer whenever it
/// answers; and through the API, allMatches with it and without.

extension FastBacktracker {
    /// The last match's groups as an array, for comparing.
    mutating func slotsArray() -> [Int] {
        var out = [Int](repeating: -1, count: 2 * (flat.groupCount + 1))
        slots(into: &out)
        return out
    }
}

/// Backtracker's search from `from`, as XPathRegex.first ran it.
private func reference(_ program: Program, _ input: Input, from: Int, anchored: Bool, limit: Int) -> String {
    var engine = Backtracker(program: program, input: input, stepLimit: limit)
    var pos = from
    do {
        while pos <= input.count {
            if let end = try engine.match(at: pos) { return "\(pos)..<\(end) \(engine.slots)" }
            if anchored || pos == input.count { break }
            pos += input.scalar(at: pos).length
        }
        return "none"
    } catch { return "limit" }
}

/// Every start for a short input; for a long one the first 24, the last 8
/// and one in 16 between (each search from a start reads to the end).
private func starts(_ input: Input) -> [Int] {
    var all: [Int] = [], p = 0
    while p < input.count { all.append(p); p += input.scalar(at: p).length }
    all.append(input.count)
    guard all.count > 48 else { return all }
    return all.enumerated().filter { i, _ in i < 24 || i >= all.count - 8 || i % 16 == 0 }.map(\.1)
}

private func eachCase(_ body: (XPathRegex, String) -> Void) throws {
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  let regex = try? XPathRegex(c["pattern"]!.string!, flags: flags) else { continue }
            body(regex, c["input"]!.string!)
        }
    }
}

@Test func fastExactAgreesWithBacktracker() throws {
    var asked = 0, limits = 0
    var diffs: [String] = []
    try eachCase { regex, text in
        let bytes = Array(text.utf8)
        bytes.withUnsafeBufferPointer { buffer in
            let input = Input(bytes: buffer)
            var fast = FastBacktracker(program: regex.program)!
            // a small limit, so that where it falls is compared too
            for limit in [10_000_000, 200] {
                for from in starts(input) {
                    let expected = reference(regex.program, input, from: from, anchored: regex.anchored, limit: limit)
                    let got: String
                    do {
                        if let (s, e) = try fast.firstExact(input, from: from, anchored: regex.anchored, stepLimit: limit) {
                            got = "\(s)..<\(e) \(fast.slotsArray())"
                        } else { got = "none" }
                    } catch { got = "limit" }
                    asked += 1
                    if got == "limit" { limits += 1 }
                    if got != expected {
                        diffs.append("/\(regex.pattern)/ on \(JSON.string(text)) from \(from), limit \(limit): backtracker \(expected), fast \(got)")
                    }
                }
            }
        }
    }
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(asked):\n" + diffs.prefix(20).joined(separator: "\n")))
    #expect(asked > 10_000 && limits > 0)
}

@Test func fastBudgetedAgreesWithBacktracker() throws {
    var asked = 0, answered = 0
    var diffs: [String] = []
    try eachCase { regex, text in
        guard regex.routing == .linearTime || regex.routing == .captureZone else { return }
        let bytes = Array(text.utf8)
        bytes.withUnsafeBufferPointer { buffer in
            let input = Input(bytes: buffer)
            var fast = FastBacktracker(program: regex.program)!
            for budget in [1_000_000, 300] {
                for from in starts(input) {
                    let expected = reference(regex.program, input, from: from, anchored: regex.anchored, limit: 10_000_000)
                    asked += 1
                    let got: String
                    switch fast.firstBudgeted(input, from: from, anchored: regex.anchored, budget: budget) {
                    case .match(let s, let e): got = "\(s)..<\(e) \(fast.slotsArray())"
                    case .none: got = "none"
                    case .gaveUp: continue
                    }
                    answered += 1
                    if got != expected {
                        diffs.append("/\(regex.pattern)/ on \(JSON.string(text)) from \(from), budget \(budget): backtracker \(expected), fast \(got)")
                    }
                }
            }
        }
    }
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(answered):\n" + diffs.prefix(20).joined(separator: "\n")))
    #expect(answered > 10_000 && answered < asked)
}

/// Through the API: every recorded case's matches with the flat backtracker
/// and without, cold and warm.
@Test func fastAgreesThroughTheAPI() throws {
    var diffs: [String] = []
    try eachCase { regex, text in
        for warm in [false, true] {
            var r = regex
            if warm { r.dfaWarmWork = 0 }
            let with = (try? r.allMatches(in: text).map { [$0.utf8Range] + $0.utf8Groups }).map { "\($0)" } ?? "error"
            r.fastBacktrackerEnabled = false
            let without = (try? r.allMatches(in: text).map { [$0.utf8Range] + $0.utf8Groups }).map { "\($0)" } ?? "error"
            if with != without {
                diffs.append("/\(regex.pattern)/ on \(JSON.string(text))\(warm ? " warm" : ""): with \(with), without \(without)")
            }
        }
    }
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count):\n" + diffs.prefix(20).joined(separator: "\n")))
}

/// The verification (FlatProgram.verify): every recorded pattern's flat
/// program passes it, and each kind of damage to one is refused, so a
/// program the run loop reads unchecked is one whose invariants hold.
@Test func flatProgramsVerify() throws {
    var programs = 0
    var refusedKinds: [String: Int] = [:]
    var unrefused: [String] = []
    try eachCase { regex, _ in
        programs += 1
        #expect(FlatProgram(regex.program) != nil, Comment(rawValue: "/\(regex.pattern)/ fails its verification"))
        let insts = regex.program.insts
        let states = Int32(insts.count)
        func state(where match: (Program.Inst) -> Bool) -> Int? { insts.indices.first { match(insts[$0]) } }
        var damages: [(String, (inout [Int32], inout [Int32]) -> Void)] = [
            ("next out of range", { code, _ in code[4 * regex.program.start + 2] = states }),
            ("no such op", { code, _ in code[4 * regex.program.start] = 13 }),
            ("start's op negative", { code, _ in code[4 * regex.program.start] = -1 }),
        ]
        if let i = state(where: { if case .char = $0 { return true }; return false }) {
            damages.append(("class out of range", { code, _ in code[4 * i + 1] = 1_000_000 }))
            damages.append(("char's next negative", { code, _ in code[4 * i + 2] = -1 }))
        }
        if let i = state(where: { if case .split = $0 { return true }; return false }) {
            damages.append(("split out of range", { code, _ in code[4 * i + 1] = states + 7 }))
        }
        if let i = state(where: { if case .groupOpen = $0 { return true }; return false }) {
            damages.append(("group out of range", { code, _ in code[4 * i + 1] = Int32(regex.program.groupCount + 1) }))
        }
        if let i = state(where: { if case .loopEnter = $0 { return true }; return false }) {
            damages.append(("loop back not a loopBack", { code, _ in code[4 * i + 1] = Int32(regex.program.start) }))
            damages.append(("run out of range", { code, runs in code[4 * i + 3] = Int32(runs.count / 4) }))
        }
        if let i = state(where: { if case .countInit = $0 { return true }; return false }) {
            damages.append(("counter out of range", { code, _ in code[4 * i + 1] = Int32(regex.program.counterCount) }))
        }
        if let i = state(where: { if case .backref = $0 { return true }; return false }) {
            damages.append(("back-reference to group 0", { code, _ in code[4 * i + 1] = 0 }))
        }
        damages.append(("run's exit out of range", { _, runs in if !runs.isEmpty { runs[3] = states } }))
        for (kind, damage) in damages {
            // a damage that changes nothing (no runs to damage) proves nothing
            var probeCode: [Int32] = [], probeRuns: [Int32] = [], changed = false
            _ = FlatProgram(regex.program) { code, runs in
                probeCode = code; probeRuns = runs
                damage(&code, &runs)
                changed = code != probeCode || runs != probeRuns
            }
            guard changed else { continue }
            if FlatProgram(regex.program, tamper: damage) == nil {
                refusedKinds[kind, default: 0] += 1
            } else {
                unrefused.append("/\(regex.pattern)/: \(kind) not refused")
            }
        }
    }
    #expect(unrefused.isEmpty, Comment(rawValue: unrefused.prefix(20).joined(separator: "\n")))
    #expect(programs > 10_000)
    // every kind of damage met at least once
    #expect(refusedKinds.count == 12, Comment(rawValue: "\(refusedKinds)"))
}
