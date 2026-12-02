import Foundation
import Testing
@testable import Heddle

/// The search DFAs (SearchDFA.swift) against the Pike VM: every case of the
/// recorded corpora whose pattern they can run, matched with them and
/// without — the same matches, groups, replacements and tokens.
@Test func searchDFAAgreesWithPikeVM() throws {
    var eligible = 0
    var diffs: [String] = []
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  var regex = try? XPathRegex(c["pattern"]!.string!, flags: flags),
                  regex.routing == .linearTime || regex.routing == .captureZone else { continue }
            eligible += 1
            regex.dfaWarmWork = 0
            let input = c["input"]!.string!
            func run(_ r: XPathRegex) -> String {
                let all = (try? r.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }).map { "\($0)" } ?? "error"
                return "\((try? r.matches(input)).map { "\($0)" } ?? "error") \(all) \((try? r.split(input)) ?? [])"
            }
            let dfa = run(regex)
            regex.searchDFAEnabled = false
            let pike = run(regex)
            if dfa != pike { diffs.append("/\(regex.pattern)/\(c["flags"]!.string!) on \(JSON.string(input)): dfa \(dfa), pike \(pike)") }
        }
    }
    #expect(eligible > 15_000, "the corpora reach the search DFAs \(eligible) times")
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(eligible):\n" + diffs.prefix(20).joined(separator: "\n")))
}

/// Text far past a DFA's state budget gives up nothing it should not: a
/// pattern whose states keep growing still answers as the Pike VM does.
@Test func searchDFAManyStates() throws {
    var regex = try XPathRegex("(a|b)*a(a|b){12}")
    regex.dfaWarmWork = 0
    var text = ""
    var x: UInt64 = 1
    for _ in 0..<20_000 { x = x &* 6364136223846793005 &+ 1; text.append(x >> 63 == 0 ? "a" : "b") }
    let dfa = try regex.allMatches(in: text).map(\.utf8Range)
    regex.searchDFAEnabled = false
    #expect(try regex.allMatches(in: text).map(\.utf8Range) == dfa)
}

/// The idle skips across a clear: states are numbered afresh after one, so
/// a skip kept by number would be another state's. Here state 0 is first
/// the idle state after an ordinary character, whose skip passes `c`; after
/// the clear it is the idle state after a newline, where `^c` matches.
@Test func searchDFASkipsAcrossClears() throws {
    let regex = try XPathRegex("^c", flags: XPathRegexFlags("m")!)
    var dfa = SearchDFA(program: regex.program, firstMode: true)
    func forward(_ text: String, from: Int) -> Int? {
        Array(text.utf8).withUnsafeBufferPointer { dfa.forward(Input(bytes: $0), from: from, anchored: false, firstOnly: false) }
    }
    #expect(forward("xcc", from: 1) == nil)
    dfa.clear()
    #expect(forward("\nc", from: 1) == 2)
}

/// One-pass (OnePass.swift) against the bounded backtracker it stands in
/// front of: every warm case with groups, outside a capture zone, read
/// with one-pass and without.
@Test func onePassAgreesWithBounded() throws {
    var grouped = 0
    var diffs: [String] = []
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  var regex = try? XPathRegex(c["pattern"]!.string!, flags: flags),
                  regex.routing == .linearTime, regex.groupCount > 0 else { continue }
            grouped += 1
            regex.dfaWarmWork = 0
            let input = c["input"]!.string!
            let one = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            regex.onePassEnabled = false
            let bounded = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            if "\(String(describing: one))" != "\(String(describing: bounded))" {
                diffs.append("/\(regex.pattern)/ on \(JSON.string(input)): one-pass \(String(describing: one)), bounded \(String(describing: bounded))")
            }
        }
    }
    #expect(grouped > 3000, "the corpora reach one-pass \(grouped) times")
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(grouped):\n" + diffs.prefix(20).joined(separator: "\n")))
}

/// The alphabet's tables (below 2048 by code point, past it by block of
/// 256) give every code point the class the interval search gives it.
@Test func alphabetTablesAgreeWithSearch() throws {
    for pattern in ["\\p{L}+", "[à-ÿ]+", "\\w+\\b", "[一-龥]x", "\\p{IsGreek}|\\d"] {
        let regex = try XPathRegex(pattern)
        let alphabet = Alphabet(program: regex.program, context: true)
        var wrong = 0
        for code in UInt32(0)...CharSet.maxCodePoint {
            var lo = 0, hi = alphabet.starts.count - 1
            while lo < hi {
                let mid = (lo + hi + 1) / 2
                if alphabet.starts[mid] <= code { lo = mid } else { hi = mid - 1 }
            }
            if alphabet.classOf(code) != Int(alphabet.classes[lo]) { wrong += 1 }
        }
        #expect(wrong == 0, "\(pattern): \(wrong) code points")
    }
}

/// Literal groups (LiteralGroups.swift) against the groups path behind them:
/// every warm case whose pattern has a plan, read with them and without.
@Test func literalGroupsAgree() throws {
    #expect(try XPathRegex("(\\w+)=(\\d+)").literalGroups?.fromLast == true)
    #expect(try XPathRegex("(.+)/([^/]+)").literalGroups?.fromLast == true)
    #expect(try XPathRegex("(\\w+) (\\d+)").literalGroups?.fromLast == false)
    #expect(try XPathRegex("(\\w+)=(\\w+)").literalGroups == nil)
    var planned = 0
    var diffs: [String] = []
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  var regex = try? XPathRegex(c["pattern"]!.string!, flags: flags),
                  regex.literalGroups != nil else { continue }
            planned += 1
            regex.dfaWarmWork = 0
            let input = c["input"]!.string!
            let lit = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            regex.literalGroupsEnabled = false
            let other = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            if "\(String(describing: lit))" != "\(String(describing: other))" {
                diffs.append("/\(regex.pattern)/ on \(JSON.string(input)): literal \(String(describing: lit)), other \(String(describing: other))")
            }
        }
    }
    // and generated: splits at a first or a last literal, inputs holding
    // several occurrences of it
    var x: UInt64 = 7
    func pick(_ n: Int) -> Int { x = x &* 6364136223846793005 &+ 1442695040888963407; return Int(x >> 33) % n }
    let patterns = ["(\\w+)=(\\d+)", "(.+)/([^/]+)", "(\\w+) (\\d+)", "(\\w+)@x(\\w+)", "((\\w+)=(\\d+))",
                    "(\\w+)=\\d+", "\\w+=(\\d+)", "([a=]+)=([^=]*)", "(\\S+) ([^ ]+)", "(é+)/(\\d)"]
    let alphabet = Array("ab=1/ @x9é")
    for p in patterns {
        var regex = try XPathRegex(p)
        guard regex.literalGroups != nil else { diffs.append("no plan for /\(p)/"); continue }
        regex.dfaWarmWork = 0
        for _ in 0..<200 {
            let input = String((0..<pick(16)).map { _ in alphabet[pick(alphabet.count)] })
            planned += 1
            regex.literalGroupsEnabled = true
            let lit = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            regex.literalGroupsEnabled = false
            let other = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            if "\(String(describing: lit))" != "\(String(describing: other))" {
                diffs.append("/\(p)/ on \(JSON.string(input)): literal \(String(describing: lit)), other \(String(describing: other))")
            }
        }
    }
    #expect(planned > 2000, "literal groups were asked \(planned) times")
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(planned):\n" + diffs.prefix(20).joined(separator: "\n")))
}

/// The cached thread lists (TrackedRun.swift) against the bounded
/// backtracker, each alone (literal groups and one-pass off): every warm case
/// with groups outside a capture zone, and generated patterns where two
/// threads are alive, as `(\S+)\s*=\s*(.*)` is at every `=`.
@Test func trackedAgreesWithBounded() throws {
    var asked = 0
    var diffs: [String] = []
    func compare(_ regex: XPathRegex, _ input: String) {
        var r = regex
        r.dfaWarmWork = 0
        r.literalGroupsEnabled = false
        r.onePassEnabled = false
        let tracked = try? r.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
        r.trackedEnabled = false
        let bounded = try? r.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
        if "\(String(describing: tracked))" != "\(String(describing: bounded))" {
            diffs.append("/\(regex.pattern)/ on \(JSON.string(input)): tracked \(String(describing: tracked)), bounded \(String(describing: bounded))")
        }
    }
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  let regex = try? XPathRegex(c["pattern"]!.string!, flags: flags),
                  regex.routing == .linearTime, regex.groupCount > 0, regex.trackedEligible else { continue }
            asked += 1
            compare(regex, c["input"]!.string!)
        }
    }
    var x: UInt64 = 11
    func pick(_ n: Int) -> Int { x = x &* 6364136223846793005 &+ 1442695040888963407; return Int(x >> 33) % n }
    let patterns = ["(\\S+)\\s*=\\s*(.*)", "(\\w+)=(\\w+)", "(a|ab)(c|bcd)(d*)", "(.*)=(.*)", "^(\\S+) (\\S+)$",
                    "(a+?)(a*)", "((a)|b)+=", "(\\w*)(\\w)=(.?)", "(x|xy)*(y?)z"]
    let alphabet = Array("ab= cdxyz\n")
    for p in patterns {
        let regex = try XPathRegex(p)
        for _ in 0..<200 {
            asked += 1
            compare(regex, String((0..<pick(18)).map { _ in alphabet[pick(alphabet.count)] }))
        }
    }
    #expect(asked > 4000, "the cached thread lists were asked \(asked) times")
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(asked):\n" + diffs.prefix(20).joined(separator: "\n")))
}

/// The seeded lists (TRACKED-SEARCH) against the search DFAs and the groups
/// path after them: every warm case with groups the seeded lists can serve
/// (one-pass off, so they are reached), and generated ones where two
/// threads are alive and matches come close together.
@Test func trackedSearchAgreesWithDFAs() throws {
    var asked = 0
    var diffs: [String] = []
    func compare(_ regex: XPathRegex, _ input: String) {
        var r = regex
        r.dfaWarmWork = 0
        r.onePassEnabled = false
        let seeded = try? r.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
        r.trackedSearchEnabled = false
        let dfas = try? r.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
        if "\(String(describing: seeded))" != "\(String(describing: dfas))" {
            diffs.append("/\(regex.pattern)/ on \(JSON.string(input)): seeded \(String(describing: seeded)), dfas \(String(describing: dfas))")
        }
    }
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  let regex = try? XPathRegex(c["pattern"]!.string!, flags: flags),
                  regex.routing == .linearTime, regex.groupCount > 0, regex.trackedEligible,
                  regex.literalGroups == nil, !regex.anchored else { continue }
            asked += 1
            compare(regex, c["input"]!.string!)
        }
    }
    var x: UInt64 = 13
    func pick(_ n: Int) -> Int { x = x &* 6364136223846793005 &+ 1442695040888963407; return Int(x >> 33) % n }
    let patterns = ["(\\S+)\\s*=\\s*(.*)", "(\\w+)=(\\w+)", "(a|ab)(c|bcd)(d*)", "(.*)=(.*)", "(\\S+) (\\S+)$",
                    "(a+?)(a*)", "((a)|b)+=", "(\\w*)(\\w)=(.?)", "(x|xy)*(y?)z", "(b*)(a|$)"]
    let alphabet = Array("ab= cdxyz\n")
    for p in patterns {
        let regex = try XPathRegex(p)
        for _ in 0..<200 {
            asked += 1
            compare(regex, String((0..<pick(30)).map { _ in alphabet[pick(alphabet.count)] }))
        }
    }
    #expect(asked > 3000, "the seeded lists were asked \(asked) times")
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(asked):\n" + diffs.prefix(20).joined(separator: "\n")))
}
