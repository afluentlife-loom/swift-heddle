/// What a search works in: the Pike VM, and the search DFAs with their
/// lazily built states. Reused (heddle's %BORROW-SIM and %PUBLISH): a scan
/// keeps one for all its searches, and a regex keeps the last one put back
/// for the next call, so a search allocates nothing once warm, and the DFAs'
/// states outlive the call that built them. Unchecked Sendable because the
/// pool hands it between threads, one at a time; it holds an input's
/// pointer only while a search runs.
struct Scratch: @unchecked Sendable {
    var vm: PikeVM
    var forward: SearchDFA?
    var reverse: SearchDFA?
    var onePass: OnePass?
    var tracked: TrackedRun?
    /// The seeded lists (TRACKED-SEARCH), and the sums that say whether a
    /// search goes to them: the characters before matches, in them, and how
    /// many, halved now and then so that the text now outweighs the text then.
    var trackedSearch: TrackedRun?
    var searchGaps = 0
    var searchLens = 0
    var searchSeen = 0
    /// Characters this regex has searched while cold (%NOTE-WORK), and
    /// whether it is warm: the DFAs are machinery a regex must earn, as
    /// building their first states cost a regex used once more than its
    /// whole search (a cold QT3 replay 1.25 -> 5.3 ms, 2026-10-16).
    var work = 0
    var warm = false
    /// allMatches' matches as they are found, MatchStore's layout
    var flat: [Int] = []
    /// The groups of the match first() last found, per group number
    /// (start, end) or -1s: every engine writes them here, none makes an
    /// array a match (stage B).
    var caps: [Int] = []
    /// The backtracker on the flat program, and its probe: budgeted
    /// searches, those that gave up, and off once they mostly did.
    var fast: FastBacktracker? = nil
    var fastRuns = 0
    var fastGiveUps = 0
    var fastOff = false
}

/// A regex's spare scratch: a search takes what the last one put back, or
/// makes its own when another thread holds it, and puts it back when done.
/// One spare is enough for one thread; a second pays a fresh scratch, as
/// Rust's regex keeps a cache per thread.
final class ScratchPool: Sendable {
    private let spare = Lock<Scratch?>(nil)

    /// Run `body` on the spare where it lies, under the lock: neither moved
    /// nor copied. Moving it by swap still cost a memmove of the whole
    /// Scratch, its engines inline, in and out — a quarter of a short
    /// firstMatch (R12's profile, 2026-10-17). A thread that finds the lock
    /// held, another search under way (or this one, re-entered), never
    /// waits: it runs on a scratch of its own, `make()`, dropped after.
    func use<R>(_ make: () -> Scratch, _ body: (inout Scratch) throws -> R) rethrows -> R {
        let done: R? = try spare.withLockIfAvailable { stored in
            if stored == nil { stored = make() }
            return try body(&stored!)
        }
        if let done { return done }
        var own = make()
        return try body(&own)
    }
}

/// The reversed pattern's program, compiled on a regex's first search that
/// wants it, so a compile that never searches pays nothing for it.
final class LazyProgram: Sendable {
    private let built = Lock<Program?>(nil)

    func get(_ make: () -> Program) -> Program {
        if let p = built.withLock({ $0 }) { return p }
        let p = make()
        return built.withLock { stored in
            if let existing = stored { return existing }
            stored = p
            return p
        }
    }
}

extension Input {
    /// No input: what a pooled engine points at between searches.
    static var none: Input { Input(bytes: UnsafeBufferPointer(start: nil, count: 0)) }
}
