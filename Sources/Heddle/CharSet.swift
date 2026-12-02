/// A set of code points as sorted, disjoint, non-adjacent inclusive ranges —
/// heddle's charset.lisp. In heddle a charset sits beside each character
/// test; here it IS the test, so every test can be asked for its set, and
/// a DFA's alphabet is there when the DFAs come.
struct CharSet: Equatable, Hashable, Sendable {
    /// lo0, hi0, lo1, hi1, …
    private(set) var bounds: [UInt32]
    /// The ASCII members, a bit each: the common case answered in one load.
    let asciiLow: UInt64
    let asciiHigh: UInt64

    static let maxCodePoint: UInt32 = 0x10FFFF

    init(ranges: [ClosedRange<UInt32>]) {
        let sorted = ranges.sorted { $0.lowerBound < $1.lowerBound }
        var merged: [ClosedRange<UInt32>] = []
        for range in sorted {
            if let last = merged.last, range.lowerBound <= last.upperBound &+ 1 {
                merged[merged.count - 1] = last.lowerBound...Swift.max(last.upperBound, range.upperBound)
            } else {
                merged.append(range)
            }
        }
        var bounds: [UInt32] = []
        bounds.reserveCapacity(merged.count * 2)
        for range in merged { bounds.append(range.lowerBound); bounds.append(range.upperBound) }
        self.init(bounds: bounds)
    }

    private init(bounds: [UInt32]) {
        self.bounds = bounds
        var low: UInt64 = 0, high: UInt64 = 0
        var i = 0
        while i < bounds.count, bounds[i] < 128 {
            for code in bounds[i]...Swift.min(bounds[i + 1], 127) {
                if code < 64 { low |= 1 << UInt64(code) } else { high |= 1 << UInt64(code - 64) }
            }
            i += 2
        }
        asciiLow = low
        asciiHigh = high
    }

    init(_ codes: [UInt32]) { self.init(ranges: codes.map { $0...$0 }) }

    static let empty = CharSet(bounds: [])
    static let all = CharSet(bounds: [0, maxCodePoint])

    var ranges: [ClosedRange<UInt32>] {
        stride(from: 0, to: bounds.count, by: 2).map { bounds[$0]...bounds[$0 + 1] }
    }

    var isEmpty: Bool { bounds.isEmpty }

    @inline(__always)
    func contains(_ code: UInt32) -> Bool {
        if code < 64 { return asciiLow & (1 << UInt64(code)) != 0 }
        if code < 128 { return asciiHigh & (1 << UInt64(code - 64)) != 0 }
        var lo = 0, hi = bounds.count / 2 - 1
        while lo <= hi {
            let mid = (lo + hi) / 2
            if code < bounds[2 * mid] { hi = mid - 1 }
            else if code > bounds[2 * mid + 1] { lo = mid + 1 }
            else { return true }
        }
        return false
    }

    func union(_ other: CharSet) -> CharSet { CharSet(ranges: ranges + other.ranges) }

    var complement: CharSet {
        var out: [UInt32] = []
        var next: UInt32 = 0
        var i = 0
        while i < bounds.count {
            if next < bounds[i] { out.append(next); out.append(bounds[i] - 1) }
            next = bounds[i + 1] &+ 1
            i += 2
        }
        if !(bounds.last == CharSet.maxCodePoint) && next <= CharSet.maxCodePoint {
            out.append(next); out.append(CharSet.maxCodePoint)
        }
        return CharSet(bounds: out)
    }

    func subtracting(_ other: CharSet) -> CharSet { complement.union(other).complement }
}
