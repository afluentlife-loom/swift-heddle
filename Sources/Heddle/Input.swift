/// The text a search reads: valid UTF-8 (a Swift string's own), with
/// positions as byte offsets. Characters are decoded where they are read.
struct Input {
    let bytes: UnsafeBufferPointer<UInt8>

    var count: Int { bytes.count }

    /// The scalar starting at `pos` and its length in bytes. `pos` is on a
    /// scalar boundary and below `count`.
    @inline(__always)
    func scalar(at pos: Int) -> (value: UInt32, length: Int) {
        let b0 = UInt32(bytes[pos])
        if b0 < 0x80 { return (b0, 1) }
        if b0 < 0xE0 {
            return ((b0 & 0x1F) << 6 | UInt32(bytes[pos + 1]) & 0x3F, 2)
        }
        if b0 < 0xF0 {
            return ((b0 & 0x0F) << 12 | (UInt32(bytes[pos + 1]) & 0x3F) << 6
                    | UInt32(bytes[pos + 2]) & 0x3F, 3)
        }
        return ((b0 & 0x07) << 18 | (UInt32(bytes[pos + 1]) & 0x3F) << 12
                | (UInt32(bytes[pos + 2]) & 0x3F) << 6 | UInt32(bytes[pos + 3]) & 0x3F, 4)
    }

    /// Where the scalar before `pos` starts. `pos` is above 0.
    @inline(__always)
    func start(before pos: Int) -> Int {
        var p = pos - 1
        while p > 0 && bytes[p] & 0xC0 == 0x80 { p -= 1 }
        return p
    }

    /// The scalar before `pos`. `pos` is above 0.
    @inline(__always)
    func scalar(before pos: Int) -> UInt32 { scalar(at: start(before: pos)).value }

    /// `n` scalars back from `pos`, or nil when there are fewer.
    func back(_ n: Int, from pos: Int) -> Int? {
        var p = pos
        for _ in 0..<n {
            if p == 0 { return nil }
            p = start(before: p)
        }
        return p
    }

    /// CHECK-ASSERT. A newline is #x0A only (F&O 3.1 §5.6.2.1); multiline `^`
    /// does not hold after a newline that ends the input.
    func check(_ kind: Node.Anchor, at pos: Int, multiline: Bool) -> Bool {
        switch kind {
        case .start: return pos == 0
        case .end: return pos == count
        case .lineStart:
            return pos == 0 || (multiline && pos < count && bytes[pos - 1] == 0x0A)
        case .lineEnd:
            return pos == count || (multiline && bytes[pos] == 0x0A)
        case .revLineStart:
            return pos == count || (multiline && pos > 0 && bytes[pos] == 0x0A)
        case .revLineEnd:
            return pos == 0 || (multiline && bytes[pos - 1] == 0x0A)
        case .wordBoundary, .nonWordBoundary:
            let before = pos > 0 && UnicodeClasses.word.contains(scalar(before: pos))
            let after = pos < count && UnicodeClasses.word.contains(scalar(at: pos).value)
            return kind == .wordBoundary ? before != after : before == after
        }
    }
}
