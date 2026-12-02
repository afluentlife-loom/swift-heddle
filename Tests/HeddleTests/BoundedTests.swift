import Foundation
import Testing
@testable import Heddle

/// The bounded backtracker (BoundedBacktracker.swift): a capture zone's
/// groups are the plain backtracker's, found in polynomial time.

/// Every capture-zone case in the recorded corpora, matched with the bounded
/// backtracker and without it: the same matches and groups.
@Test func boundedAgreesWithBacktracker() throws {
    var zones = 0
    var diffs: [String] = []
    for name in ["qt3", "suite", "fuzz", "fuzz40"] {
        for c in try loadOracle(name) {
            guard let flags = XPathRegexFlags(c["flags"]!.string!),
                  var regex = try? XPathRegex(c["pattern"]!.string!, flags: flags),
                  regex.routing == .captureZone else { continue }
            zones += 1
            let input = c["input"]!.string!
            let bounded = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            regex.boundedBacktrackerEnabled = false
            let plain = try? regex.allMatches(in: input).map { [$0.utf8Range] + $0.utf8Groups }
            if bounded.map({ "\($0)" }) != plain.map({ "\($0)" }) {
                diffs.append("/\(regex.pattern)/ on \(JSON.string(input)): bounded \(String(describing: bounded)), plain \(String(describing: plain))")
            }
        }
    }
    #expect(zones > 200, "the corpora reach the capture zone \(zones) times")
    #expect(diffs.isEmpty, Comment(rawValue: "\(diffs.count) of \(zones):\n" + diffs.prefix(20).joined(separator: "\n")))
}

/// `(?:(a*)*b|a*c)` against a's then c: a capture zone (a group in a repeat
/// whose body can match empty). The span is found first, by the Pike VM;
/// pinned there, the first branch fails only after every way of splitting
/// the a's, which the plain backtracker tries and gives up on at its step
/// limit, and the bounded one visits each place once.
@Test func boundedIsPolynomial() throws {
    var regex = try XPathRegex("(?:(a*)*b|a*c)")
    #expect(regex.routing == .captureZone)
    let input = String(repeating: "a", count: 40) + "c"
    let m = try #require(try regex.firstMatch(in: input))
    #expect(m.utf8Range == 0..<41)
    #expect(m.utf8Groups[1] == nil)
    regex.boundedBacktrackerEnabled = false
    regex.backtrackStepLimit = 1_000_000
    #expect(throws: HeddleError.backtrackLimitExceeded(limit: 1_000_000)) {
        _ = try regex.firstMatch(in: input)
    }
}
