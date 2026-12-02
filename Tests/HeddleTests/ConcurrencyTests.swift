import Foundation
import Testing
@testable import Heddle

/// One compiled regex searched from many threads at once: the pooled
/// engine (ScratchPool) is handed to one search at a time, so every
/// thread's answers are the single-threaded ones.
@Test func oneRegexManyThreads() throws {
    let regex = try XPathRegex("(\\w+)=(\\d+)")
    let inputs = (0..<64).map { i in (0..<50).map { "k\($0 * i)=\($0)" }.joined(separator: "; ") }
    let expected = try inputs.map { try regex.allMatches(in: $0).map { "\($0.utf8Groups)" } }
    let wrong = Lock(0)   // Heddle's own, portable
    DispatchQueue.concurrentPerform(iterations: 2000) { k in
        let i = k % inputs.count
        let got = (try? regex.allMatches(in: inputs[i]).map { "\($0.utf8Groups)" }) ?? []
        if got != expected[i] { wrong.withLock { $0 += 1 } }
    }
    #expect(wrong.withLock { $0 } == 0)
}
