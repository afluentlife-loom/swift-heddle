import Foundation
import Testing
@testable import Heddle

/// Replays heddle's recorded answers (Tools/oracle.lisp) and compares every
/// one: whether the pattern compiles under each dialect tier and under the
/// default, fn:matches, every match with its groups (UTF-8 offsets),
/// fn:replace and fn:tokenize.

/// A JSON value. Read with JSONDecoder: JSONSerialization drops a U+FEFF that
/// begins a string, and the suite has one.
indirect enum JSON: Decodable, CustomStringConvertible {
    case null, bool(Bool), number(Int), string(String), array([JSON]), object([String: JSON])

    init(from decoder: Decoder) throws {
        let c = try decoder.singleValueContainer()
        if c.decodeNil() { self = .null }
        else if let b = try? c.decode(Bool.self) { self = .bool(b) }
        else if let n = try? c.decode(Int.self) { self = .number(n) }
        else if let s = try? c.decode(String.self) { self = .string(s) }
        else if let a = try? c.decode([JSON].self) { self = .array(a) }
        else { self = .object(try c.decode([String: JSON].self)) }
    }

    var description: String {
        switch self {
        case .null: return "null"
        case .bool(let b): return b ? "true" : "false"
        case .number(let n): return "\(n)"
        case .string(let s):
            return "\"" + s.unicodeScalars.map { $0.value < 0x20 || (0x7F...0xA0).contains($0.value) || $0.value == 0xFEFF
                ? "\\u{\(String($0.value, radix: 16))}" : String($0) }.joined() + "\""
        case .array(let a): return "[" + a.map(\.description).joined(separator: ",") + "]"
        case .object(let o): return "{" + o.keys.sorted().map { "\($0):\(o[$0]!)" }.joined(separator: ",") + "}"
        }
    }

    subscript(key: String) -> JSON? { if case .object(let o) = self { return o[key] } else { return nil } }
    var string: String? { if case .string(let s) = self { return s } else { return nil } }
}

func loadOracle(_ name: String) throws -> [JSON] {
    let url = try #require(Bundle.module.url(forResource: name, withExtension: "json", subdirectory: "Oracle"))
    guard case .array(let rows) = try JSONDecoder().decode(JSON.self, from: Data(contentsOf: url)) else { return [] }
    return rows
}

/// What this port answers for a case, in the oracle's shape.
/// `warm`: every regex warm from its first search (heddle's warm0), so the
/// search DFAs and one-pass answer what they can.
func answer(pattern: String, flags flagText: String, input: String, replacement: String?, warm: Bool = false) -> [String: JSON]? {
    guard let flags = XPathRegexFlags(flagText) else { return nil }   // FORX0001 is the caller's
    func attempt(_ body: () throws -> JSON) -> JSON {
        do { return try body() } catch HeddleError.backtrackLimitExceeded { return .string("limit") } catch { return .string("error") }
    }
    let tiers = JSON.array(RegexDialect.allCases.map { dialect in
        .string((try? XPathRegex(pattern, flags: flags, dialect: dialect)) == nil ? "error" : "ok")
    })
    var regex: XPathRegex
    do { regex = try XPathRegex(pattern, flags: flags) } catch { return ["compile": .string("error"), "tiers": tiers] }
    if warm { regex.dfaWarmWork = 0 }
    return [
        "tiers": tiers,
        "compile": .string("ok"),
        "matches": attempt { .bool(try regex.matches(input)) },
        "all": attempt {
            .array(try regex.allMatches(in: input).map { m in
                .array([.number(m.utf8Range.lowerBound), .number(m.utf8Range.upperBound)]
                       + m.utf8Groups.dropFirst().map { r in
                           r.map { .array([.number($0.lowerBound), .number($0.upperBound)]) } ?? .null
                       })
            })
        },
        "replace": attempt { .string(try regex.replace(in: input, with: replacement ?? "[$1]")) },
        "tokenize": attempt { .array(try regex.split(input).map { .string($0) }) },
    ]
}

func replay(_ name: String, warm: Bool = false) throws -> (checked: Int, diffs: [String]) {
    var diffs: [String] = []
    var checked = 0
    for c in try loadOracle(name) {
        let pattern = c["pattern"]!.string!, flags = c["flags"]!.string!, input = c["input"]!.string!
        let replacement = c["replacement"]?.string
        guard let mine = answer(pattern: pattern, flags: flags, input: input, replacement: replacement, warm: warm) else { continue }
        checked += 1
        for key in ["tiers", "compile", "matches", "all", "replace", "tokenize"] {
            let expected = c[key].map(\.description) ?? "nil", actual = mine[key].map(\.description) ?? "nil"
            if expected != actual {
                diffs.append("\(key) of /\(pattern)/\(flags) on \(JSON.string(input))"
                             + (replacement.map { " with \(JSON.string($0))" } ?? "")
                             + ": heddle \(expected), swift \(actual)")
            }
        }
    }
    return (checked, diffs)
}

func expectAgreement(_ name: String, warm: Bool = false) throws {
    let (checked, diffs) = try replay(name, warm: warm)
    let report = "\(diffs.count) differences over \(checked) cases:\n" + diffs.prefix(40).joined(separator: "\n")
    #expect(diffs.count == 0, Comment(rawValue: report))
    #expect(checked > 0)
}

@Test func oracleQT3() throws { try expectAgreement("qt3") }
@Test func oracleSuite() throws { try expectAgreement("suite") }
@Test func oracleFuzz() throws { try expectAgreement("fuzz") }
@Test func oracleFuzz40() throws { try expectAgreement("fuzz40") }
/// A digit past ASCII where the grammar says [0-9] (`$٣`, `(a)\١`, `a{٣}`, …),
/// beside its ASCII control; recorded with heddle cc753ed (plan-1053).
@Test func oracleDigits() throws { try expectAgreement("digits") }

// warm0: the same corpora with the search DFAs and one-pass answering
@Test func oracleQT3Warm() throws { try expectAgreement("qt3", warm: true) }
@Test func oracleSuiteWarm() throws { try expectAgreement("suite", warm: true) }
@Test func oracleFuzzWarm() throws { try expectAgreement("fuzz", warm: true) }
@Test func oracleFuzz40Warm() throws { try expectAgreement("fuzz40", warm: true) }
@Test func oracleDigitsWarm() throws { try expectAgreement("digits", warm: true) }
