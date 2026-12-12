/// An XPath regular expression, compiled — heddle's COMPILE-XPATH-REGEX and
/// the protocol over it (match-p, scan, scan-all, replace, split).
public struct XPathRegexFlags: Equatable, Hashable, Sendable {
    /// i
    public var caseInsensitive = false
    /// m
    public var multiline = false
    /// s
    public var dotAll = false
    /// x
    public var extended = false
    /// q: the pattern is a string to find, not a pattern
    public var literal = false
    /// c (4.0): `#…#` comments
    public var comments = false

    public init() {}

    /// The flags string of F&O §5.6.1. An unknown flag is the caller's
    /// err:FORX0001: `nil` here.
    public init?(_ text: String) {
        for c in text {
            switch c {
            case "i": caseInsensitive = true
            case "m": multiline = true
            case "s": dotAll = true
            case "x": extended = true
            case "q": literal = true
            case "c": comments = true
            default: return nil
            }
        }
    }
}

/// The matches of one call in one allocation: per match `width` Ints, its
/// (start, end) and then each group's, -1s for a group that took no part.
/// A scan's thousands of matches were each an array of their own, made and
/// later freed: a quarter of R07 (2026-10-17). Written once, then only read.
final class MatchStore: ManagedBuffer<MatchStore.Header, Int> {
    struct Header { let width: Int; let count: Int }

    /// A store of `count` matches, its Ints written by `fill`.
    static func make(width: Int, count: Int, _ fill: (UnsafeMutablePointer<Int>) -> Void) -> MatchStore {
        let made = create(minimumCapacity: Swift.max(1, width * count)) { _ in Header(width: width, count: count) }
        let store = unsafeDowncast(made, to: MatchStore.self)
        store.withUnsafeMutablePointerToElements(fill)
        return store
    }

    @inline(__always)
    func at(_ i: Int) -> Int { withUnsafeMutablePointerToElements { $0[i] } }
}

/// A match: where it is, and each group's capture, as UTF-8 offsets into
/// the string searched and as that string's indices. A view of its call's
/// MatchStore.
public struct XPathRegexMatch: Sendable {
    /// ManagedBuffer is never Sendable; a store is, being written once,
    /// before any match of it is handed out, and only read after.
    private struct Shared: @unchecked Sendable { let store: MatchStore }
    private let shared: Shared
    private var store: MatchStore { shared.store }
    private let base: Int
    /// The match, in UTF-8 offsets.
    public let utf8Range: Range<Int>

    init(store: MatchStore, index: Int) {
        shared = Shared(store: store)
        base = index * store.header.width
        utf8Range = store.at(base)..<store.at(base + 1)
    }

    public var groupCount: Int { store.header.width / 2 - 1 }

    /// Group N's capture (group 0 is the match); nil for a group that took
    /// no part, or past the last.
    public func utf8Group(_ n: Int) -> Range<Int>? {
        guard n >= 0 && n <= groupCount else { return nil }
        let s = store.at(base + 2 * n), e = store.at(base + 2 * n + 1)
        return s >= 0 && e >= 0 ? s..<e : nil
    }

    /// Group N's capture at index N (index 0 is the match); nil for a group
    /// that took no part. Made when asked for: utf8Group(_:) makes nothing.
    public var utf8Groups: [Range<Int>?] { (0...groupCount).map(utf8Group) }

    public func range(in string: String) -> Range<String.Index> { Self.indices(utf8Range, in: string) }

    public func group(_ n: Int, in string: String) -> Range<String.Index>? {
        utf8Group(n).map { Self.indices($0, in: string) }
    }

    static func indices(_ r: Range<Int>, in s: String) -> Range<String.Index> {
        let lo = s.utf8.index(s.utf8.startIndex, offsetBy: r.lowerBound)
        let hi = s.utf8.index(lo, offsetBy: r.count)
        return lo..<hi
    }
}

public struct XPathRegex: Sendable {
    /// What a compile made, shared by every copy: copying a regex is one
    /// retain. As a dozen stored arrays, a closure that captured the regex
    /// copied them all, a retain and release each, whenever Swift did not
    /// inline through it — and whether it did tipped on small changes
    /// (stage B made R11 +157%, 2026-10-17). The tuning knobs stay values.
    final class Core: Sendable {
        let pattern: String
        let flags: XPathRegexFlags
        let dialect: RegexDialect
        let groupCount: Int
        let groupNames: [(name: String, group: Int)]
        let routing: Routing
        let program: Program
        let anchored: Bool
        let ast: Node
        let literalGroups: LiteralGroups?
        let trackedEligible: Bool
        let scratch = ScratchPool()
        let reverseProgram = LazyProgram()

        init(pattern: String, flags: XPathRegexFlags, dialect: RegexDialect, groupCount: Int,
             groupNames: [(name: String, group: Int)], routing: Routing, program: Program, anchored: Bool,
             ast: Node, literalGroups: LiteralGroups?, trackedEligible: Bool) {
            self.pattern = pattern; self.flags = flags; self.dialect = dialect; self.groupCount = groupCount
            self.groupNames = groupNames; self.routing = routing; self.program = program
            self.anchored = anchored; self.ast = ast; self.literalGroups = literalGroups
            self.trackedEligible = trackedEligible
        }
    }
    private let core: Core

    public var pattern: String { core.pattern }
    public var flags: XPathRegexFlags { core.flags }
    public var dialect: RegexDialect { core.dialect }
    /// The number of capturing groups.
    public var groupCount: Int { core.groupCount }
    /// 4.0's named groups: (name, group number).
    public var groupNames: [(name: String, group: Int)] { core.groupNames }
    /// Which engine answers, and why (REGEX-ROUTING-INFO): reported, never silent.
    public var routing: Routing { core.routing }

    public enum Routing: Sendable, Equatable {
        /// The Pike VM: linear time.
        case linearTime
        /// The backtracker, for a back-reference.
        case backreferences
        /// The backtracker, for a look-around.
        case lookaround
        /// The backtracker, which counts a repetition too large to unroll.
        case expansion
        /// Captures F&O leaves implementation-dependent: the backtracker's
        /// own, when captures are read; the Pike VM otherwise.
        case captureZone
    }

    var program: Program { core.program }
    var anchored: Bool { core.anchored }
    /// The pattern as compiled (under m, multiline's anchors), for the
    /// reversed program.
    var ast: Node { core.ast }
    /// Groups from where a literal is, when the pattern allows (LiteralGroups).
    var literalGroups: LiteralGroups? { core.literalGroups }
    /// The spare scratch a search borrows (ScratchPool).
    var scratch: ScratchPool { core.scratch }
    var reverseProgram: LazyProgram { core.reverseProgram }
    /// Whether searches may run on the search DFAs (*SEARCH-DFA-ENABLED*);
    /// false leaves them to the Pike VM, for comparing the two.
    public var searchDFAEnabled = true
    /// Characters a regex searches before its DFAs are built
    /// (*DFA-WARM-WORK*), and an input long enough to build them at once
    /// (*DFA-WARM-INPUT*). 0 makes a regex warm from its first search, as
    /// the tests' warm0 setting does.
    public var dfaWarmWork = 4096
    public var dfaWarmInput = 1024

    /// Whether a match's groups may come from the cached thread lists
    /// (*TRACKED-ENABLED*), where one-pass cannot read them.
    public var trackedEnabled = true
    /// Whether a search wanting groups may be found and read in one pass by
    /// the seeded lists (*TRACKED-SEARCH-ENABLED*).
    public var trackedSearchEnabled = true
    /// Whether the program's asserts are all ones they read (`^`, `$`).
    var trackedEligible: Bool { core.trackedEligible }
    /// Whether a match's groups may come from where its literal is
    /// (*LITERAL-GROUPS-ENABLED*).
    public var literalGroupsEnabled = true
    /// Whether a match's groups may come from the one-pass engine
    /// (*ONEPASS-ENABLED*); false leaves them to the bounded backtracker.
    public var onePassEnabled = true
    /// The most steps the backtracker may take to find one match.
    public var backtrackStepLimit = 10_000_000
    /// Whether a capture zone's groups come from the bounded backtracker
    /// (*BOUNDED-BACKTRACKER-ENABLED*); false leaves them to the plain one,
    /// for comparing the two.
    public var boundedBacktrackerEnabled = true
    /// Whether the backtracker on the flat program (FastBacktracker) runs:
    /// exactly, for the patterns only a backtracker can, and budgeted, for
    /// groups wanted anchored or close together; false leaves the first to
    /// Backtracker and the second to the engines after it, for comparing.
    public var fastBacktrackerEnabled = true

    public init(_ pattern: String, flags: XPathRegexFlags = XPathRegexFlags(),
                dialect: RegexDialect = .maximal) throws {
        let parsed = try Parser.parse(pattern, dialect: dialect, extended: flags.extended,
                                      quote: flags.literal, comments: flags.comments && !flags.literal)
        let ast = flags.multiline ? parsed.ast.multiline() : parsed.ast
        let program = try Compiler.compile(ast, groupCount: parsed.groupCount,
                                           caseInsensitive: flags.caseInsensitive,
                                           multiline: flags.multiline, singleLine: flags.dotAll)
        let routing: Routing
        if parsed.hasLookaround { routing = .lookaround }
        else if ast.hasBackreference { routing = .backreferences }
        else if program.counterCount > 0 { routing = .expansion }
        else if parsed.groupCount > 0 && XPathRegex.isCaptureZone(ast) { routing = .captureZone }
        else { routing = .linearTime }
        let literalGroups = routing == .linearTime
            ? LiteralGroups.plan(ast, groupCount: parsed.groupCount, caseInsensitive: flags.caseInsensitive,
                                 singleLine: flags.dotAll)
            : nil
        core = Core(pattern: pattern, flags: flags, dialect: dialect, groupCount: parsed.groupCount,
                    groupNames: parsed.groupNames.map { (name: $0.0, group: $0.1) }, routing: routing,
                    program: program, anchored: ast.isStartAnchored, ast: ast, literalGroups: literalGroups,
                    trackedEligible: TrackedRun.eligible(program))
    }

    /// AST-CAPTURE-ZONE-P: a group inside a repeat whose body can match
    /// empty or holds another repeat (F&O 3.1 §5.6.1.3).
    static func isCaptureZone(_ ast: Node) -> Bool {
        func repeats(_ n: Node) -> Bool {
            if case .quantifier(_, _, let max, _) = n { return max == nil || max! > 1 }
            return false
        }
        return ast.contains { node in
            guard repeats(node), case .quantifier(let body, _, _, _) = node else { return false }
            let hasGroup = body.contains { if case .group = $0 { return true } else { return false } }
            return hasGroup && (body.isNullable || body.contains(where: repeats))
        }
    }

    // MARK: - Searching

    private var needsBacktracker: Bool { routing == .backreferences || routing == .lookaround || routing == .expansion }

    /// BODY with this regex's scratch pointed at INPUT: the pooled one, or a
    /// new one when another search holds it; put back after.
    private func withScratch<R>(_ input: Input, _ body: (inout Scratch) throws -> R) rethrows -> R {
        // the closures read no more of self than they did before stage B: a
        // larger one was no longer inlined through `use`, and captured the
        // whole regex by copy, a dozen arrays retained and released a call
        // (R11 +157%, 2026-10-17)
        try self.scratch.use({
            var made = Scratch(vm: PikeVM(program: program, input: input, captures: false), forward: nil, reverse: nil, onePass: nil, tracked: nil, trackedSearch: nil)
            made.caps = program.blankGroups
            return made
        }) { held in
            // warm at once for a long input, or after enough searching
            if !held.warm {
                held.work += input.count
                if input.count >= dfaWarmInput || held.work >= dfaWarmWork { held.warm = true }
            }
            held.vm.rebind(input, captures: false)
            defer { held.vm.rebind(.none, captures: false) }
            return try body(&held)
        }
    }

    /// Whether the search DFAs may answer: a regular pattern (no
    /// back-reference, look-around or counter), and its DFA not given up.
    private func dfaUsable(_ scratch: inout Scratch) -> Bool {
        searchDFAEnabled && scratch.warm && (routing == .linearTime || routing == .captureZone)
            && !(scratch.forward?.gaveUp ?? false) && !(scratch.reverse?.gaveUp ?? false)
    }

    /// The span of the first match at or after `from` by the search DFAs:
    /// forward for its end, reverse from there for its start. Nil: no match.
    private func dfaSpan(_ input: Input, from: Int, scratch: inout Scratch) -> (Int, Int)? {
        if scratch.forward == nil { scratch.forward = SearchDFA(program: program, firstMode: true) }
        guard let e = scratch.forward!.forward(input, from: from, anchored: anchored, firstOnly: false) else { return nil }
        if anchored { return (from, e) }
        if scratch.reverse == nil {
            let reversed = reverseProgram.get {
                try! Compiler.compile(ast.reversed(), groupCount: groupCount, caseInsensitive: flags.caseInsensitive,
                                      multiline: flags.multiline, singleLine: flags.dotAll)
            }
            scratch.reverse = SearchDFA(program: reversed, firstMode: false)
        }
        guard let s = scratch.reverse!.reverse(input, floor: from, end: e) else {
            preconditionFailure("search DFA: a match ends at \(e) but none starts before it")
        }
        return (s, e)
    }

    /// The first match at or after the UTF-8 offset `from`: its span, and
    /// whether its groups are in `scratch.caps` (per group number (start,
    /// end) or -1s; written when `captures` and the pattern has groups).
    private func first(in input: Input, from: Int, captures: Bool, scratch: inout Scratch) throws -> (Int, Int, Bool)? {
        if needsBacktracker && fastReady(&scratch) {
            guard let (s, e) = try scratch.fast!.firstExact(input, from: from, anchored: anchored,
                                                           stepLimit: backtrackStepLimit) else { return nil }
            scratch.fast!.cellsRef().copySlots(into: &scratch.caps)
            return (s, e, true)
        }
        if needsBacktracker {
            var engine = Backtracker(program: program, input: input, stepLimit: backtrackStepLimit)
            var pos = from
            while pos <= input.count {
                if let end = try engine.match(at: pos) { scratch.caps = engine.slots; return (pos, end, true) }
                if anchored || pos == input.count { break }
                pos += input.scalar(at: pos).length
            }
            return nil
        }
        // an anchored pattern matches at 0 or nowhere
        if anchored && from > 0 { return nil }
        let wantGroups = captures && groupCount > 0
        // the backtracker on the flat program, as ICU reads: anchored, or
        // matches close together; past its budget the engines below answer
        if wantGroups && fastUsable(&scratch) && (anchored || trackedSearchWanted(&scratch)) && fastReady(&scratch) {
            let budget = anchored ? 256 + 16 * (input.count - from)
                : 256 + 8 * (scratch.searchGaps + scratch.searchLens) / Swift.max(1, scratch.searchSeen)
            switch scratch.fast!.firstBudgeted(input, from: from, anchored: anchored, budget: budget) {
            case .match(let s, let e):
                scratch.fastRuns += 1
                if !anchored { note(&scratch, gap: s - from, length: e - s) }
                scratch.fast!.cellsRef().copySlots(into: &scratch.caps)
                return (s, e, true)
            case .none:
                return nil
            case .gaveUp:
                scratch.fastRuns += 1
                scratch.fastGiveUps += 1
                if scratch.fastRuns <= XPathRegex.fastProbeRuns && scratch.fastGiveUps >= XPathRegex.fastMaxGiveUps {
                    scratch.fastOff = true
                }
                // a long gap: counted as one, so the searches after go to the DFAs
                if !anchored { note(&scratch, gap: 4 * budget, length: 0) }
            }
        }
        // matches close together, groups wanted, no cheaper reading: found
        // and read in one pass by the seeded lists (TRACKED-SEARCH)
        if wantGroups && trackedSearchUsable(&scratch) && trackedSearchWanted(&scratch) {
            if scratch.trackedSearch == nil {
                scratch.trackedSearch = TrackedRun(program: program, alphabet: scratch.forward!.alphabet, seeded: true)
            }
            let budget = 64 + 2 * (scratch.searchGaps + scratch.searchLens) / Swift.max(1, scratch.searchSeen)
            switch scratch.trackedSearch!.search(input, from: from, budget: budget, into: &scratch.caps) {
            case .match(let s, let e):
                note(&scratch, gap: s - from, length: e - s)
                return (s, e, true)
            case .none:
                return nil
            case .fallback(let gap):
                // a long gap: counted as one, so the searches after go to the DFAs
                if gap { note(&scratch, gap: 4 * budget, length: 0) }
            }
        }
        if dfaUsable(&scratch) {
            guard let (s, e) = dfaSpan(input, from: from, scratch: &scratch) else { return nil }
            if wantGroups && trackedSearchUsable(&scratch) { note(&scratch, gap: s - from, length: e - s) }
            if !wantGroups { return (s, e, false) }
            return try groups(in: input, span: (s, e), scratch: &scratch)
        }
        if captures && routing == .captureZone {
            scratch.vm.rebind(input, captures: false)
            guard let span = scratch.vm.search(from: from, anchored: anchored) else { return nil }
            return try groups(in: input, span: (span.start, span.end), scratch: &scratch)
        }
        scratch.vm.rebind(input, captures: wantGroups)
        guard let m = scratch.vm.search(from: from, anchored: anchored) else { return nil }
        // the Pike VM, cold, makes its groups' array: kept as the scratch's
        if m.groups.isEmpty { return (m.start, m.end, false) }
        scratch.caps = m.groups
        return (m.start, m.end, true)
    }

    /// Whether the budgeted backtracker may search: a pattern whose
    /// leftmost-first path is the answer (regular, or a capture zone's), and
    /// not given up on. Off after `fastMaxGiveUps` of its first
    /// `fastProbeRuns` searches ran out of budget.
    private func fastUsable(_ scratch: inout Scratch) -> Bool {
        fastBacktrackerEnabled && !scratch.fastOff && (routing == .linearTime || routing == .captureZone)
    }
    /// Whether the flat backtracker is on and built, building it the first
    /// time. A flat program that fails its verification is never run: the
    /// backtracker stays off for this scratch, and the checked engines answer.
    private func fastReady(_ scratch: inout Scratch) -> Bool {
        guard fastBacktrackerEnabled && !scratch.fastOff else { return false }
        if scratch.fast == nil {
            scratch.fast = FastBacktracker(program: program)
            if scratch.fast == nil { scratch.fastOff = true; return false }
        }
        return true
    }
    static let fastProbeRuns = 64
    static let fastMaxGiveUps = 8

    /// Whether a search of this regex that wants its groups could be made by
    /// the seeded lists (%TRACKED-SEARCH-USABLE-P): warm, unanchored, not a
    /// capture zone, asserts only `^` `$`, and no cheaper reading — its groups
    /// do not follow from a literal, and one-pass has given up on it.
    private func trackedSearchUsable(_ scratch: inout Scratch) -> Bool {
        trackedSearchEnabled && trackedEnabled && routing == .linearTime && !anchored && trackedEligible
            && literalGroups == nil && dfaUsable(&scratch) && scratch.forward != nil
            && (!onePassEnabled || (scratch.onePass?.off ?? false)) && !(scratch.trackedSearch?.off ?? false)
    }

    /// Whether the next search goes to the seeded lists
    /// (%TRACKED-SEARCH-WANTED-P): while the characters before matches have
    /// been no more than those in them and sixteen a match.
    private func trackedSearchWanted(_ scratch: inout Scratch) -> Bool {
        scratch.searchGaps <= scratch.searchLens + 16 * scratch.searchSeen
    }

    /// Count a match `gap` characters into its search and `length` long.
    private func note(_ scratch: inout Scratch, gap: Int, length: Int) {
        scratch.searchGaps += gap
        scratch.searchLens += length
        scratch.searchSeen += 1
        if scratch.searchSeen >= 256 {
            scratch.searchSeen >>= 1; scratch.searchGaps >>= 1; scratch.searchLens >>= 1
        }
    }

    /// The groups of the match whose span is known (%EXACT-GROUPS): from the
    /// bounded backtracker pinned at its start and consuming nothing past
    /// its end — the backtracker's own first path, in polynomial time, which
    /// outside a capture zone is also the Pike VM's — or, when its bitmap
    /// would not fit, from the Pike VM pinned there (or, in a capture zone,
    /// the plain backtracker).
    private func groups(in input: Input, span: (Int, Int), scratch: inout Scratch) throws -> (Int, Int, Bool) {
        // from where the literal is, where the groups allow it
        if literalGroupsEnabled, let plan = literalGroups, plan.groups(input, span.0, span.1, into: &scratch.caps) {
            return (span.0, span.1, true)
        }
        // one-pass first, where its answer is the promised one (not in a
        // capture zone) and the DFAs have made an alphabet
        if onePassEnabled && routing != .captureZone, let alphabet = scratch.forward?.alphabet {
            if scratch.onePass == nil { scratch.onePass = OnePass(program: program, alphabet: alphabet) }
            let prev = scratch.forward!.kind(before: span.0, in: input)
            if let end = scratch.onePass!.run(input, start: span.0, prev: prev, into: &scratch.caps) {
                guard end == span.1 else {
                    preconditionFailure("groups: one-pass pinned at \(span.0) ended at \(end), the span at \(span.1)")
                }
                return (span.0, end, true)
            }
        }
        // the cached thread lists, where two threads are alive
        if trackedEnabled && routing != .captureZone && trackedEligible, let alphabet = scratch.forward?.alphabet {
            if scratch.tracked == nil { scratch.tracked = TrackedRun(program: program, alphabet: alphabet) }
            if scratch.tracked!.run(input, start: span.0, end: span.1, into: &scratch.caps) { return (span.0, span.1, true) }
        }
        let bounded = BoundedBacktracker(program: program, input: input)
        if boundedBacktrackerEnabled && bounded.fits(start: span.0, limit: span.1) {
            guard let end = bounded.run(start: span.0, limit: span.1, into: &scratch.caps), end == span.1 else {
                preconditionFailure("groups: the bounded backtracker missed the span \(span.0)..<\(span.1)")
            }
            return (span.0, end, true)
        }
        if routing == .captureZone {
            var engine = Backtracker(program: program, input: input, stepLimit: backtrackStepLimit)
            guard let end = try engine.match(at: span.0) else {
                preconditionFailure("groups: the span \(span.0)..<\(span.1) has no backtracking match")
            }
            scratch.caps = engine.slots
            return (span.0, end, true)
        }
        scratch.vm.rebind(input, captures: true)
        guard let m = scratch.vm.search(from: span.0, anchored: true), m.end == span.1 else {
            preconditionFailure("groups: the Pike VM pinned at \(span.0) missed the span's end \(span.1)")
        }
        scratch.caps = m.groups
        return (m.start, m.end, true)
    }

    /// fn:matches on the DFAs: the first place any match ends is enough.
    private func anyMatch(in input: Input, scratch: inout Scratch) throws -> Bool {
        if !needsBacktracker && dfaUsable(&scratch) {
            if scratch.forward == nil { scratch.forward = SearchDFA(program: program, firstMode: true) }
            return scratch.forward!.forward(input, from: 0, anchored: anchored, firstOnly: true) != nil
        }
        return try first(in: input, from: 0, captures: false, scratch: &scratch) != nil
    }

    private func withInput<R>(_ s: String, _ body: (Input) throws -> R) rethrows -> R {
        if let r = try s.utf8.withContiguousStorageIfAvailable({ try body(Input(bytes: $0)) }) { return r }
        let bytes = Array(s.utf8)
        return try bytes.withUnsafeBufferPointer { try body(Input(bytes: $0)) }
    }

    /// Write match `m` at `p` in MatchStore's layout: its span, then each
    /// group's (start, end), -1s for none.
    @inline(__always)
    private static func write(_ m: (Int, Int, Bool), _ caps: [Int], groupCount: Int, to p: UnsafeMutablePointer<Int>) {
        p[0] = m.0
        p[1] = m.1
        for n in stride(from: 1, through: groupCount, by: 1) {
            let ok = m.2 && 2 * n + 1 < caps.count && caps[2 * n] >= 0 && caps[2 * n + 1] >= 0
            p[2 * n] = ok ? caps[2 * n] : -1
            p[2 * n + 1] = ok ? caps[2 * n + 1] : -1
        }
    }

    /// The matches gathered in `flat`, as the API gives them: one store.
    private func results(_ flat: [Int]) -> [XPathRegexMatch] {
        let width = 2 * (groupCount + 1), count = flat.count / width
        guard count > 0 else { return [] }
        let store = flat.withUnsafeBufferPointer { src in
            MatchStore.make(width: width, count: count) { $0.initialize(from: src.baseAddress!, count: width * count) }
        }
        var out: [XPathRegexMatch] = []
        out.reserveCapacity(count)
        for i in 0..<count { out.append(XPathRegexMatch(store: store, index: i)) }
        return out
    }

    /// fn:matches: is there a match anywhere?
    public func matches(_ s: String) throws -> Bool {
        try withInput(s) { input in try withScratch(input) { try anyMatch(in: input, scratch: &$0) } }
    }

    /// The first match at or after `from` (a UTF-8 offset).
    public func firstMatch(in s: String, fromUTF8 from: Int = 0) throws -> XPathRegexMatch? {
        try withInput(s) { input in try withScratch(input) { scratch in
            guard let m = try first(in: input, from: from, captures: true, scratch: &scratch) else { return nil }
            let g = groupCount
            let store = MatchStore.make(width: 2 * (g + 1), count: 1) { Self.write(m, scratch.caps, groupCount: g, to: $0) }
            return XPathRegexMatch(store: store, index: 0)
        } }
    }

    /// Every match, left to right, not overlapping; after an empty match the
    /// search goes on one character later.
    public func allMatches(in s: String, captures: Bool = true) throws -> [XPathRegexMatch] {
        try withInput(s) { input in try withScratch(input) { scratch in
            // gathered in the scratch's buffer, kept from call to call
            var flat = scratch.flat
            scratch.flat = []
            flat.removeAll(keepingCapacity: true)
            defer { scratch.flat = flat }
            let width = 2 * (groupCount + 1)
            var pos = 0
            while pos <= input.count, let m = try first(in: input, from: pos, captures: captures, scratch: &scratch) {
                let at = flat.count
                flat.append(contentsOf: repeatElement(0, count: width))
                // scratch.caps read in place: a copy held into the next search
                // would make the engine's next write copy it
                let g = groupCount
                flat.withUnsafeMutableBufferPointer { Self.write(m, scratch.caps, groupCount: g, to: $0.baseAddress! + at) }
                if m.0 == m.1 {
                    if m.1 >= input.count { break }
                    pos = m.1 + input.scalar(at: m.1).length
                } else {
                    pos = m.1
                }
            }
            return results(flat)
        } }
    }

    // MARK: - fn:replace, fn:tokenize

    /// One part of a replacement string: text, or a group's capture.
    enum ReplacementPart: Equatable { case text(String), group(Int) }

    /// PARSE-REPLACEMENT-PARTS (F&O §5.6.4): `\$` `\\`, `$0`, and `$N` by the
    /// longest prefix that names a group, or nothing when none does.
    static func replacementParts(_ replacement: String, groupCount: Int) throws -> [ReplacementPart] {
        var parts: [ReplacementPart] = []
        var buffer = ""
        let chars = Array(replacement.unicodeScalars)
        var i = 0
        func flush() { if !buffer.isEmpty { parts.append(.text(buffer)); buffer = "" } }
        while i < chars.count {
            let c = chars[i]
            let next = i + 1 < chars.count ? chars[i + 1] : nil
            if c == "\\", next == "$" { buffer.unicodeScalars.append("$"); i += 2 }
            else if c == "\\", next == "\\" { buffer.unicodeScalars.append("\\"); i += 2 }
            else if c == "$", next == "0" { flush(); parts.append(.group(0)); i += 2 }
            else if c == "$", let n = next, Parser.digitValue(n.value) != nil {
                i += 1
                var digits: [Int] = []
                var raw: [Unicode.Scalar] = []
                while i < chars.count, let d = Parser.digitValue(chars[i].value) {
                    digits.append(d); raw.append(chars[i]); i += 1
                }
                var used = 0
                for end in stride(from: digits.count, through: 1, by: -1) {
                    var value = 0
                    var overflow = false
                    for d in digits[0..<end] {
                        let m = value.multipliedReportingOverflow(by: 10)
                        if m.overflow { overflow = true; break }
                        value = m.partialValue + d
                    }
                    if !overflow && value <= groupCount { used = end; break }
                }
                if used > 0 {
                    flush()
                    parts.append(.group(digits[0..<used].reduce(0) { $0 * 10 + $1 }))
                    for s in raw[used...] { buffer.unicodeScalars.append(s) }
                } else {
                    for s in raw[1...] { buffer.unicodeScalars.append(s) }
                }
            }
            else if c == "$" { throw HeddleError.invalidReplacement("'$' must be followed by a digit") }
            else if c == "\\" { throw HeddleError.invalidReplacement("'\\' must be followed by '\\' or '$'") }
            else { buffer.unicodeScalars.append(c); i += 1 }
        }
        flush()
        return parts
    }

    /// fn:replace's matching and substitution (XPATH-REGEX-REPLACE-ALL).
    /// Whether a pattern that matches "" is an error is the caller's.
    public func replace(in s: String, with replacement: String) throws -> String {
        let parts = try XPathRegex.replacementParts(replacement, groupCount: groupCount)
        let found = try allMatches(in: s, captures: parts.contains { if case .group(let n) = $0 { return n > 0 } else { return false } })
        guard !found.isEmpty else { return s }
        var out: [UInt8] = []
        out.reserveCapacity(s.utf8.count)
        withInput(s) { input in
            var pos = 0
            for m in found {
                out.append(contentsOf: input.bytes[pos..<m.utf8Range.lowerBound])
                for part in parts {
                    switch part {
                    case .text(let t): out.append(contentsOf: t.utf8)
                    case .group(let n):
                        if let r = m.utf8Group(n) {
                            out.append(contentsOf: input.bytes[r])
                        }
                    }
                }
                pos = m.utf8Range.upperBound
            }
            out.append(contentsOf: input.bytes[pos..<input.count])
        }
        return String(decoding: out, as: UTF8.self)
    }

    /// fn:tokenize's split (XPATH-REGEX-SPLIT): "" gives no tokens; a pattern
    /// that matches "" is refused.
    public func split(_ s: String) throws -> [String] {
        if s.isEmpty { return [] }
        if try matches("") { throw HeddleError.matchesEmptyString }
        let found = try allMatches(in: s, captures: false)
        return withInput(s) { input in
            var tokens: [String] = []
            var pos = 0
            for m in found {
                tokens.append(String(decoding: input.bytes[pos..<m.utf8Range.lowerBound], as: UTF8.self))
                pos = m.utf8Range.upperBound
            }
            tokens.append(String(decoding: input.bytes[pos..<input.count], as: UTF8.self))
            return tokens
        }
    }
}
