/// A backtracker that never visits the same place twice — heddle's
/// bounded.lisp, which is RE2's BitState and Rust's BoundedBacktracker.
///
/// A backtracker's first successful path, in priority order, is the
/// leftmost-first answer, captures included. What makes the plain one
/// exponential is coming back to the same (state, position) by different
/// routes. This keeps a bit per (state, K, position) and skips a place it has
/// been: the first visit failed, or the search would have returned. So the
/// work is at most states × positions, and the bitmap is the bound.
///
/// Why a visit's outcome does not depend on the route: with no
/// back-reference, nothing below (state, position) reads a capture. One thing
/// does change the verdict, the empty-iteration rule, and it depends only on
/// K, the innermost loops whose iteration began at this position — the K the
/// Pike VM dedups on — so K is in the key.
///
/// It walks the program in the backtracker's own order, first branch before
/// second, the same loop rule, the same group writes, and skips only
/// subtrees known to fail; its first success is the backtracker's. That
/// makes it the engine for a capture zone, where F&O 3.1 leaves the
/// captured value implementation-dependent and heddle promises its
/// backtracker's.
struct BoundedBacktracker {
    /// The largest visited bitmap a run may use: 256 KB, Rust's default.
    static let maxBits = 8 * 256 * 1024

    let program: Program
    let input: Input
    private let stride: Int

    init(program: Program, input: Input) {
        self.program = program
        self.input = input
        self.stride = program.loopDepth + 1
    }

    /// Whether a run from `start` consuming nothing past `limit` fits.
    func fits(start: Int, limit: Int) -> Bool {
        let positions = limit - start + 1
        return program.insts.count * stride <= BoundedBacktracker.maxBits / Swift.max(positions, 1)
    }

    /// The match pinned at `start`, consuming nothing past `limit` (a known
    /// match end; assertions still read the real end): its end, and per
    /// group number its (start, end) or -1s written in `out`. Nil when
    /// there is none.
    ///
    /// Cutting a route off at `limit` can only make it fail; the route that
    /// wins without the limit ends there, so it survives, and anything above
    /// it fails either way.
    func run(start: Int, limit: Int, into out: inout [Int]) -> Int? {
        let n = program.insts.count
        let g = program.groupCount + 1
        var visited = [UInt64](repeating: 0, count: (n * stride * (limit - start + 1) + 63) / 64)
        // per group a pending start, then per group a committed (start, end)
        var row = program.blankRow
        // (state, pos, k), or a restore: (-1 - cell, old value, 0)
        var stack: [(Int, Int, Int)] = [(program.start, start, 0)]
        let multiline = program.multiline

        while let (a, pos, k) = stack.popLast() {
            if a < 0 { row[-1 - a] = pos; continue }
            let bit = ((pos - start) * n + a) * stride + k
            if visited[bit >> 6] & (1 << UInt64(bit & 63)) != 0 { continue }
            visited[bit >> 6] |= 1 << UInt64(bit & 63)
            switch program.insts[a] {
            case .accept:
                for n in 1..<g {
                    if row[g + 2 * n] >= 0 {
                        out[2 * n] = row[g + 2 * n]
                        out[2 * n + 1] = row[g + 2 * n + 1]
                    } else {
                        out[2 * n] = -1
                        out[2 * n + 1] = -1
                    }
                }
                return pos
            case .char(let set, let next):
                guard pos < limit else { continue }
                let (c, length) = input.scalar(at: pos)
                if set.contains(c) { stack.append((next, pos + length, 0)) }
            case .epsilon(let next):
                stack.append((next, pos, k))
            case .groupOpen(let group, let next):
                stack.append((-1 - group, row[group], 0))
                row[group] = pos
                stack.append((next, pos, k))
            case .groupClose(let group, let next):
                let base = g + 2 * group
                stack.append((-1 - base, row[base], 0))
                stack.append((-1 - (base + 1), row[base + 1], 0))
                row[base] = row[group]
                row[base + 1] = pos
                stack.append((next, pos, k))
            case .split(let first, let second):
                // the second pushed first, so the first is tried first
                stack.append((second, pos, k))
                stack.append((first, pos, k))
            case .loopEnter(_, let next):
                stack.append((next, pos, k + 1))
            case .loopExit(let next):
                stack.append((next, pos, Swift.max(0, k - 1)))
            case .loopBack(let split, let exit):
                if k > 0 { stack.append((exit, pos, k)) } else { stack.append((split, pos, 1)) }
            case .assert(let kind, let next):
                if input.check(kind, at: pos, multiline: multiline) { stack.append((next, pos, k)) }
            case .backref, .groupReset, .look, .countInit, .countTop:
                preconditionFailure("the bounded backtracker is not given back-references, look-arounds or counters")
            }
        }
        return nil
    }
}
