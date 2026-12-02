import Testing
@testable import Heddle

/// A call's matches share one MatchStore; each is a view of its own slice.
@Test func matchViews() throws {
    let r = try XPathRegex("(a)(b)?")
    let all = try r.allMatches(in: "ab a ab")
    #expect(all.map(\.utf8Range) == [0..<2, 3..<4, 5..<7])
    #expect(all.map(\.groupCount) == [2, 2, 2])
    #expect(all[1].utf8Groups == [3..<4, 3..<4, nil])
    #expect(all[2].utf8Group(2) == 6..<7)
    #expect(all[2].utf8Group(3) == nil && all[2].utf8Group(-1) == nil)
    // without captures every group is nil, and there are still groupCount
    let bare = try r.allMatches(in: "ab", captures: false)
    #expect(bare[0].utf8Groups == [0..<2, nil, nil])
    // no match, and a first match with its own store
    #expect(try r.allMatches(in: "xyz").isEmpty)
    let one = try #require(try r.firstMatch(in: "xxab"))
    #expect(one.utf8Groups == [2..<4, 2..<3, 3..<4])
    // a store outlives the scratch buffer it was copied from
    let first = try r.allMatches(in: "ab")
    _ = try r.allMatches(in: "a a a a a a a a")
    #expect(first[0].utf8Groups == [0..<2, 0..<1, 1..<2])
}
