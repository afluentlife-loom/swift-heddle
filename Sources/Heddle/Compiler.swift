/// Thompson construction — heddle's compiler.lisp — into a flat program
/// both engines read. Each fragment ends in an epsilon whose `next` is
/// patched when the next fragment is joined on, as heddle's dangling
/// accept states are; the shapes, and so the priorities, are heddle's.

struct Program: Sendable {
    enum Inst: Sendable {
        /// Consume one character in the set.
        case char(CharSet, next: Int)
        case epsilon(next: Int)
        /// Prefer `first`, then `second`.
        case split(first: Int, second: Int)
        case groupOpen(Int, next: Int)
        case groupClose(Int, next: Int)
        case assert(Node.Anchor, next: Int)
        /// A back-reference: what group N captured, or the zero-length
        /// string when it captured nothing (F&O 3.1 §5.6.1.4, RX-BACKREF's
        /// UNSET-EMPTY, which XPath's parser always sets).
        case backref(Int, next: Int)
        /// An iteration's start: clear the captures of these groups, which a
        /// back-reference inside the same repeated body names, so a capture
        /// from an earlier iteration is nothing to it (%COMPILE-ITERATION's
        /// GROUP-RESET). Only such patterns have one; a back-reference sends
        /// them to the backtrackers, which undo it on backtracking.
        case groupReset([Int], next: Int)
        /// COMPILE-UNBOUNDED-LOOP's three states, which carry PCRE's rule
        /// that an iteration matching nothing exits the loop.
        case loopEnter(back: Int, next: Int)
        case loopBack(split: Int, exit: Int)
        case loopExit(next: Int)
        /// A look-around: each body a machine of its own ending in `accept`.
        case look(Look, next: Int)
        /// A counted repetition too large to unroll (`a{2147483647}`): its
        /// counter set to zero, then `countTop` decides each iteration. Only
        /// the backtracker runs these, as heddle sends such a pattern to an
        /// engine that counts.
        case countInit(Int, next: Int)
        case countTop(Int, min: Int, max: Int?, lazy: Bool, body: Int, exit: Int)
        case accept
    }

    struct Look: Sendable {
        var behind: Bool
        var negated: Bool
        /// A lookahead has one body; a lookbehind one per alternative, with
        /// the number of characters it reads.
        var bodies: [(length: Int, start: Int)]
    }

    var insts: [Inst]
    var start: Int
    var groupCount: Int
    var caseInsensitive: Bool
    var multiline: Bool
    /// How deeply unbounded loops nest: the Pike VM's loop context is below it.
    var loopDepth: Int
    /// How many counted repetitions there are; any means the backtracker.
    var counterCount: Int
    /// A match's groups before any is set, 2 × (groupCount + 1) -1s, for an
    /// engine to copy: an array made at a size per match paid a lookup of
    /// its type's metadata, about 20 ns, where a copy pays none (2026-10-17).
    var blankGroups: [Int] = []
    /// and a row's: per group a pending start, then a (start, end)
    var blankRow: [Int] = []
    mutating func makeBlanks() {
        if groupCount < Program.blanks.count {
            (blankGroups, blankRow) = Program.blanks[groupCount]
        } else {
            blankGroups = [Int](repeating: -1, count: 2 * (groupCount + 1))
            blankRow = [Int](repeating: -1, count: 3 * (groupCount + 1))
        }
    }

    /// The blanks for under 16 groups, made once: made per compile, at a
    /// size, they cost a compile ~190 ns (R14 +6%, 2026-10-17).
    static let blanks: [([Int], [Int])] = (0..<16).map { g in
        ([Int](repeating: -1, count: 2 * (g + 1)), [Int](repeating: -1, count: 3 * (g + 1)))
    }
}

struct Compiler {
    private var insts: [Program.Inst] = []
    private let caseInsensitive: Bool
    private let singleLine: Bool
    /// Whether a counted repetition is counted rather than unrolled: when
    /// unrolling would pass the state limit.
    private let counting: Bool
    private var counters = 0
    /// Whether the pattern has a back-reference, so a repetition may need
    /// its captures cleared (`iteration`): none, and no repetition's body is
    /// searched for one, which cost every compile (R14 +6.6%, X9 +5.4%,
    /// plan-1054's first race).
    private let backreferences: Bool

    private init(caseInsensitive: Bool, singleLine: Bool, counting: Bool, backreferences: Bool = false) {
        self.caseInsensitive = caseInsensitive
        self.singleLine = singleLine
        self.counting = counting
        self.backreferences = backreferences
    }

    /// The program for `ast`, which the caller has already read under the m
    /// flag (`Node.multiline()`).
    static func compile(_ ast: Node, groupCount: Int, caseInsensitive: Bool,
                        multiline: Bool, singleLine: Bool) throws -> Program {
        var compiler = Compiler(caseInsensitive: caseInsensitive, singleLine: singleLine,
                                counting: ast.stateEstimate() > Node.stateLimit,
                                backreferences: ast.hasBackreference)
        let fragment = compiler.compile(ast)
        let accept = compiler.emit(.accept)
        compiler.patch(fragment.accept, to: accept)
        var program = Program(insts: compiler.insts, start: fragment.start, groupCount: groupCount,
                              caseInsensitive: caseInsensitive, multiline: multiline,
                              loopDepth: Compiler.loopDepth(ast), counterCount: compiler.counters)
        program.makeBlanks()
        return program
    }

    private static func loopDepth(_ node: Node) -> Int {
        switch node {
        case .sequence(let nodes), .alternation(let nodes): return nodes.map(loopDepth).max() ?? 0
        case .group(_, let body, _), .lookaround(let body, _, _): return loopDepth(body)
        case .quantifier(let body, let min, let max, _):
            let inner = loopDepth(body)
            // `*`, `+` and the tail of {n,} are loops; {n,m} unrolls
            return max == nil ? inner + 1 : (min == 0 && max == 0 ? 0 : inner)
        default: return 0
        }
    }

    // MARK: - Fragments

    private struct Fragment { var start: Int; var accept: Int }

    private mutating func emit(_ inst: Program.Inst) -> Int {
        insts.append(inst)
        return insts.count - 1
    }

    /// A dangling epsilon, the end of a fragment.
    private mutating func dangling() -> Int { emit(.epsilon(next: -1)) }

    /// Point the dangling end `from` at `to`.
    private mutating func patch(_ from: Int, to: Int) {
        switch insts[from] {
        case .epsilon: insts[from] = .epsilon(next: to)
        case .groupClose(let n, _): insts[from] = .groupClose(n, next: to)
        default: preconditionFailure("only a fragment's end is patched")
        }
    }

    private mutating func single(_ set: CharSet) -> Fragment {
        let accept = dangling()
        return Fragment(start: emit(.char(set, next: accept)), accept: accept)
    }

    // MARK: - Character sets (MAKE-*-TEST, as sets)

    private func literalSet(_ c: UInt32) -> CharSet {
        if caseInsensitive {
            let f = UnicodeClasses.fold(c)
            return UnicodeClasses.foldPreimage(f, f)
        }
        return CharSet([c])
    }

    private func nodeSet(_ node: Node) -> CharSet {
        switch node {
        case .property(let name, let negated):
            let set = UnicodeClasses.property(name) ?? .empty
            return negated ? set.complement : set
        case .xmlClass(let kind, let negated):
            let set = kind == .initialNameChar ? UnicodeClasses.initialNameChar : UnicodeClasses.nameChar
            return negated ? set.complement : set
        case .shorthand(let kind, let negated):
            let set: CharSet
            switch kind {
            case .digit: set = UnicodeClasses.digit
            case .space: set = UnicodeClasses.space
            case .word: set = UnicodeClasses.word
            }
            return negated ? set.complement : set
        default:
            preconditionFailure("not a character node: \(node)")
        }
    }

    /// MAKE-CLASS-TEST: the members' union, complemented when negated, minus
    /// the subtracted class. A case-insensitive range holds c when fold(c)
    /// lies between fold(lo) and fold(hi).
    private func classSet(_ cls: CharClass) -> CharSet {
        var union = CharSet.empty
        for member in cls.members {
            switch member {
            case .char(let c): union = union.union(literalSet(c))
            case .range(let lo, let hi):
                union = union.union(caseInsensitive
                    ? UnicodeClasses.foldPreimage(UnicodeClasses.fold(lo), UnicodeClasses.fold(hi))
                    : CharSet(ranges: [lo...hi]))
            case .node(let node): union = union.union(nodeSet(node))
            }
        }
        var set = cls.negated ? union.complement : union
        if let subtracted = cls.subtracted.first { set = set.subtracting(classSet(subtracted)) }
        return set
    }

    /// The set a character node matches (a literal, `.`, a class, a
    /// property, an XML class or a shorthand), as the compiler builds it;
    /// nil for any other node.
    static func charSet(of node: Node, caseInsensitive: Bool, singleLine: Bool) -> CharSet? {
        let compiler = Compiler(caseInsensitive: caseInsensitive, singleLine: singleLine, counting: false)
        switch node {
        case .literal(let c): return compiler.literalSet(c)
        case .dot: return singleLine ? .all : CharSet([0x0A, 0x0D]).complement
        case .charClass(let cls): return compiler.classSet(cls)
        case .property, .xmlClass, .shorthand: return compiler.nodeSet(node)
        default: return nil
        }
    }

    // MARK: - COMPILE-AST

    private mutating func compile(_ ast: Node) -> Fragment {
        switch ast {
        case .literal(let c):
            return single(literalSet(c))
        case .dot:
            return single(singleLine ? .all : CharSet([0x0A, 0x0D]).complement)
        case .charClass(let cls):
            return single(classSet(cls))
        case .property, .xmlClass, .shorthand:
            return single(nodeSet(ast))
        case .anchor(let kind):
            let accept = dangling()
            return Fragment(start: emit(.assert(kind, next: accept)), accept: accept)
        case .empty:
            let s = dangling()
            return Fragment(start: s, accept: s)
        case .sequence(let children):
            guard !children.isEmpty else {
                let s = dangling()
                return Fragment(start: s, accept: s)
            }
            let fragments = children.map { compile($0) }
            for i in 1..<fragments.count { patch(fragments[i - 1].accept, to: fragments[i].start) }
            return Fragment(start: fragments[0].start, accept: fragments[fragments.count - 1].accept)
        case .alternation(let branches):
            let fragments = branches.map { compile($0) }
            return fragments.dropFirst().reduce(fragments[0]) { alternation($0, $1) }
        case .group(let index, let body, _):
            let open = emit(.groupOpen(index, next: -1))
            let inner = compile(body)
            insts[open] = .groupOpen(index, next: inner.start)
            let close = emit(.groupClose(index, next: -1))
            patch(inner.accept, to: close)
            return Fragment(start: open, accept: close)
        case .backref(let index):
            let accept = dangling()
            return Fragment(start: emit(.backref(index, next: accept)), accept: accept)
        case .quantifier(let body, let min, let max, let lazy):
            return quantifier(body, min: min, max: max, lazy: lazy)
        case .lookaround(let body, let behind, let negated):
            let look = lookaround(body, behind: behind, negated: negated)
            let accept = dangling()
            return Fragment(start: emit(.look(look, next: accept)), accept: accept)
        }
    }

    private mutating func alternation(_ a: Fragment, _ b: Fragment) -> Fragment {
        let accept = dangling()
        let split = emit(.split(first: a.start, second: b.start))
        patch(a.accept, to: accept)
        patch(b.accept, to: accept)
        return Fragment(start: split, accept: accept)
    }

    /// %COMPILE-LOOKAROUND: a lookbehind's alternatives each a machine with
    /// its length, tried from that many characters back.
    private mutating func lookaround(_ body: Node, behind: Bool, negated: Bool) -> Program.Look {
        func machine(_ node: Node) -> Int {
            let fragment = compile(node)
            let accept = emit(.accept)
            patch(fragment.accept, to: accept)
            return fragment.start
        }
        if !behind { return Program.Look(behind: false, negated: negated, bodies: [(0, machine(body))]) }
        let branches: [Node]
        if case .alternation(let b) = body { branches = b } else { branches = [body] }
        return Program.Look(behind: true, negated: negated, bodies: branches.map { branch in
            let length: Int
            switch branch {
            case .empty: length = 0
            case .sequence(let children): length = children.count
            default: length = 1
            }
            return (length, machine(branch))
        })
    }

    /// COMPILE-UNBOUNDED-LOOP:
    ///   enter -> split (or body, for `+`)
    ///   split -> body | exit        (swapped when lazy)
    ///   body's end -> back          back -> split | exit
    ///   exit -> accept
    private mutating func unboundedLoop(_ body: Fragment, lazy: Bool, firstRequired: Bool) -> Fragment {
        let accept = dangling()
        let exit = emit(.loopExit(next: accept))
        let split = emit(lazy ? .split(first: exit, second: body.start) : .split(first: body.start, second: exit))
        let back = emit(.loopBack(split: split, exit: exit))
        patch(body.accept, to: back)
        let enter = emit(.loopEnter(back: back, next: firstRequired ? body.start : split))
        return Fragment(start: enter, accept: accept)
    }

    /// A counted repetition: init sets the counter, top decides each turn,
    /// the body's end goes back to top.
    private mutating func counted(_ bodyAST: Node, min: Int, max: Int?, lazy: Bool) -> Fragment {
        let counter = counters
        counters += 1
        let accept = dangling()
        let body = iteration(bodyAST, resets: resets(bodyAST))
        let top = emit(.countTop(counter, min: min, max: max, lazy: lazy, body: body.start, exit: accept))
        patch(body.accept, to: top)
        return Fragment(start: emit(.countInit(counter, next: top)), accept: accept)
    }

    /// %COMPILE-ITERATION: `bodyAST` as ONE ITERATION of a repetition, every
    /// copy and loop body `quantifier` builds. Where a back-reference in it
    /// names a group in it, the iteration begins by clearing those groups'
    /// captures: F&O 3.1 §5.6.1.4's "If no string has been matched by the Nth
    /// capturing sub-expression" read per iteration, as QT3 perl-tests p303
    /// reads it (`^((.)?a\2)+$` on "babadad", true for W3C bug 29253) and as
    /// heddle 99120d6, Saxon and regexml answer.
    private mutating func iteration(_ bodyAST: Node, resets: [Int]) -> Fragment {
        let body = compile(bodyAST)
        if resets.isEmpty { return body }
        return Fragment(start: emit(.groupReset(resets, next: body.start)), accept: body.accept)
    }

    /// The groups a repetition of `body` clears each iteration: none, without
    /// searching, when the pattern has no back-reference.
    private func resets(_ body: Node) -> [Int] {
        backreferences ? Compiler.iterationResets(body) : []
    }

    /// %ITERATION-RESETS: the groups inside `body` that a back-reference
    /// inside `body` names, in order; none for nearly every pattern.
    static func iterationResets(_ body: Node) -> [Int] {
        var refs = Set<Int>(), groups = Set<Int>()
        _ = body.contains { node in
            switch node {
            case .backref(let g): refs.insert(g)
            case .group(let g, _, _): groups.insert(g)
            default: break
            }
            return false
        }
        return refs.intersection(groups).sorted()
    }

    private mutating func optional(_ body: Fragment, lazy: Bool, exit: Int) -> Int {
        emit(lazy ? .split(first: exit, second: body.start) : .split(first: body.start, second: exit))
    }

    /// COMPILE-QUANTIFIER: n required copies unrolled, then a loop, or the
    /// m - n optional copies NESTED, x(x(x)?)?, as heddle compiles them.
    private mutating func quantifier(_ bodyAST: Node, min: Int, max: Int?, lazy: Bool) -> Fragment {
        if min == 0 && max == 0 {
            let s = dangling()
            return Fragment(start: s, accept: s)
        }
        let resets = resets(bodyAST)
        if min == 0 && max == nil { return unboundedLoop(iteration(bodyAST, resets: resets), lazy: lazy, firstRequired: false) }
        if min == 1 && max == nil { return unboundedLoop(iteration(bodyAST, resets: resets), lazy: lazy, firstRequired: true) }
        if counting && (min > 1 || (max ?? 0) > 1) { return counted(bodyAST, min: min, max: max, lazy: lazy) }
        if min == 0 && max == 1 {
            let body = iteration(bodyAST, resets: resets)
            let accept = dangling()
            let split = optional(body, lazy: lazy, exit: accept)
            patch(body.accept, to: accept)
            return Fragment(start: split, accept: accept)
        }
        var fragments: [Fragment] = []
        for _ in 0..<min { fragments.append(iteration(bodyAST, resets: resets)) }
        if let max {
            let optionalCount = max - min
            if optionalCount > 0 {
                let exit = dangling()
                var onward = exit
                for _ in 0..<optionalCount {
                    let body = iteration(bodyAST, resets: resets)
                    let split = optional(body, lazy: lazy, exit: exit)
                    patch(body.accept, to: onward)
                    onward = split
                }
                fragments.append(Fragment(start: onward, accept: exit))
            }
        } else {
            fragments.append(unboundedLoop(iteration(bodyAST, resets: resets), lazy: lazy, firstRequired: false))
        }
        guard !fragments.isEmpty else {
            let s = dangling()
            return Fragment(start: s, accept: s)
        }
        for i in 1..<fragments.count { patch(fragments[i - 1].accept, to: fragments[i].start) }
        return Fragment(start: fragments[0].start, accept: fragments[fragments.count - 1].accept)
    }
}
