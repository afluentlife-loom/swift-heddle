import Testing
@testable import Heddle

/// XPath's two back-reference rules, ported from heddle 0cc6c88 and 99120d6
/// (TEST-BACKREF-UNSET, TEST-BACKREF-ITERATION). Each is asked of both
/// backtrackers, the flat one (FastBacktracker) and the plain one
/// (Backtracker), since a back-reference routes every pattern to them.

private func regex(_ pattern: String, fast: Bool, dialect: RegexDialect = .maximal) throws -> XPathRegex {
    var r = try XPathRegex(pattern, dialect: dialect)
    r.fastBacktrackerEnabled = fast
    return r
}

/// The first match's span and groups, in UTF-8 offsets; nil when none.
private func firstMatch(_ pattern: String, _ input: String, fast: Bool) throws -> [[Int]?]? {
    guard let m = try regex(pattern, fast: fast).firstMatch(in: input) else { return nil }
    return m.utf8Groups.map { $0.map { [$0.lowerBound, $0.upperBound] } }
}

/// F&O 3.1 §5.6.1.4: "If no string has been matched by the Nth capturing
/// sub-expression, the back-reference is interpreted as matching a
/// zero-length string." Perl's rule, which this followed, fails it. QT3
/// perl-tests p294 and p295 (`changed MHK: was n'); regexml and Saxon agree.
@Test(arguments: [true, false])
func backrefToUnsetGroupMatchesEmpty(fast: Bool) throws {
    for dialect in [RegexDialect.xpath30, .maximal] {
        #expect(try regex("(a)|\\1", fast: fast, dialect: dialect).matches("x"), "p294")
        #expect(try regex("(?:(b)?a)\\1", fast: fast, dialect: dialect).matches("a"), "p295")
        #expect(try regex("(a)?\\1b", fast: fast, dialect: dialect).matches("b"))
        #expect(try regex("(a)|\\1", fast: fast, dialect: dialect).matches("a"), "p293, unchanged")
        #expect(try !regex("(\\w)?(abc)\\1b", fast: fast, dialect: dialect).matches("abcab"), "p908, unchanged")
    }
    #expect(try regex("(?<n>a)?\\k<n>b", fast: fast).matches("b"), "\\k<name> the same")
    // from 1, group 1 unset; at 0 the group is set and must repeat
    #expect(try firstMatch("(?:(a)|b)+\\1", "abb", fast: fast) == [[1, 3], nil])
    #expect(try firstMatch("(a)?\\1b", "aab", fast: fast) == [[0, 3], [0, 1]])
    #expect(try firstMatch("(a)|\\1", "", fast: fast) == [[0, 0], nil])
}

/// The same rule read per iteration (99120d6): a capture made in an earlier
/// iteration of a repetition is nothing to a back-reference in a later one,
/// when the repetition holds both. QT3 perl-tests p303, changed to true for
/// W3C bug 29253: `bab', then `a' with group 2 cleared, then `dad'.
@Test(arguments: [true, false])
func iterationClearsBackreferencedCaptures(fast: Bool) throws {
    for dialect in [RegexDialect.xpath30, .maximal] {
        var r = try regex("^((.)?a\\2)+$", fast: fast, dialect: dialect)
        r.fastBacktrackerEnabled = fast
        let m = try #require(try r.firstMatch(in: "babadad"), "p303")
        #expect(m.utf8Groups.map { $0.map { [$0.lowerBound, $0.upperBound] } } == [[0, 7], [4, 7], [4, 5]])
    }
    // the group takes part in every iteration: answers and captures unchanged
    #expect(try firstMatch("(([a-c])b*?\\2)*", "ababbbcbc", fast: fast) == [[0, 5], [3, 5], [3, 4]], "p297")
    #expect(try firstMatch("(([a-c])b*?\\2){3}", "ababbbcbc", fast: fast) == [[0, 9], [6, 9], [6, 7]], "p298")
    // the second iteration's \1 no longer sees the first's `a'
    #expect(try firstMatch("(?:(a)|b\\1)+", "ab", fast: fast) == [[0, 2], nil])
    // a back-reference OUTSIDE the repetition still reads its last capture
    #expect(try firstMatch("(?:(a)|b)+\\1", "aba", fast: fast) == [[0, 3], [0, 1]])
    // every kind of repetition: ?, {n}, {n,m}, {n,}, lazy
    #expect(try firstMatch("^(?:(a)|b\\1){2}$", "ab", fast: fast) == [[0, 2], nil])
    #expect(try firstMatch("^(?:(a)|b\\1){1,3}$", "aab", fast: fast) == [[0, 3], nil])
    #expect(try firstMatch("^(?:(a)|b\\1){2,}$", "aab", fast: fast) == [[0, 3], nil])
    #expect(try firstMatch("^(?:(a)|b\\1)+?$", "ab", fast: fast) == [[0, 2], nil])
    #expect(try firstMatch("^(?:(a)|b\\1)?$", "b", fast: fast) == [[0, 1], nil])
}

/// A counted repetition too large to unroll is counted, not copied
/// (Compiler.counted): its one body clears the same groups each iteration.
@Test(arguments: [true, false])
func countedIterationClearsBackreferencedCaptures(fast: Bool) throws {
    let r = try regex("^(?:(a)|b\\1){1,200000}$", fast: fast)
    #expect(r.routing == .backreferences)
    #expect(r.program.counterCount == 1)
    #expect(try r.firstMatch(in: "ab").map { $0.utf8Groups.map { $0.map { [$0.lowerBound, $0.upperBound] } } }
            == [[0, 2], nil])
}

/// Only a repetition holding both a group and a back-reference to it gets
/// the clearing state: every other program is as it was.
@Test func iterationResetOnlyWhereABackreferenceReadsItsOwnBody() throws {
    func resets(_ p: String) throws -> Int {
        try XPathRegex(p).program.insts.filter { if case .groupReset = $0 { return true } else { return false } }.count
    }
    #expect(try resets("^((.)?a\\2)+$") == 1)
    #expect(try resets("(?:(a)|b\\1){3}") == 3)
    #expect(try resets("(?:(a)|b)+\\1") == 0)
    #expect(try resets("^(a|a)*\\1b") == 0)
    #expect(try resets("(\\w+) (\\d+)") == 0)
    #expect(try resets("(a)(?:b\\1)*") == 0)
}
