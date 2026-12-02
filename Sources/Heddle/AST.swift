/// The parsed form of an XPath regular expression — heddle's ast.lisp.
///
/// Code points are `UInt32` throughout: XPath regular expressions match
/// characters (Unicode scalars), never grapheme clusters, and the engines
/// read UTF-8.
indirect enum Node: Equatable, Sendable {
    /// One character.
    case literal(UInt32)
    /// `.` — any character but `\n` and `\r`, or any at all under the s flag
    /// (the flag is the compile's, not the node's).
    case dot
    /// `^`, `$`, their multiline forms, and 4.0's `\b` `\B`.
    case anchor(Anchor)
    /// `[…]`, with its subtraction.
    case charClass(CharClass)
    /// `\p{…}` and `\P{…}`.
    case property(name: String, negated: Bool)
    /// `\i \I \c \C`.
    case xmlClass(XMLClass, negated: Bool)
    /// `\d \D \s \S \w \W`.
    case shorthand(Shorthand, negated: Bool)
    case sequence([Node])
    case alternation([Node])
    /// A capturing group: its number in open-paren order, and 4.0's name.
    case group(index: Int, body: Node, name: String?)
    /// `\N` or `\k<name>`, by group number.
    case backref(Int)
    /// `*`, `+`, `?`, `{n,m}`; `max` nil is unbounded.
    case quantifier(body: Node, min: Int, max: Int?, lazy: Bool)
    case empty
    /// 4.0's look-arounds.
    case lookaround(body: Node, behind: Bool, negated: Bool)

    enum Anchor: Equatable, Sendable {
        /// `^` without the m flag: position 0.
        case start
        /// `$` without the m flag: the end.
        case end
        /// `^` under m: position 0, or after a newline that does not end the input.
        case lineStart
        /// `$` under m: the end, or before a newline.
        case lineEnd
        case wordBoundary
        case nonWordBoundary
        /// The mirrors of lineStart and lineEnd, for the reversed pattern the
        /// reverse search DFA reads right to left (CHECK-ASSERT's :REV-
        /// kinds): what the original holds at the mirrored position. Not
        /// lineEnd and lineStart swapped, for XPath's multiline `^` fails
        /// after a newline that ends the input.
        case revLineStart
        case revLineEnd
    }

    enum XMLClass: Equatable, Sendable { case initialNameChar, nameChar }
    enum Shorthand: Equatable, Sendable { case digit, space, word }
}

/// A character class. A member is a character, a range, or an embedded
/// property, XML class or shorthand node.
struct CharClass: Equatable, Sendable {
    enum Member: Equatable, Sendable {
        case char(UInt32)
        case range(UInt32, UInt32)
        case node(Node)
    }
    var members: [Member]
    var negated: Bool
    var subtracted: [CharClass]   // none or one: an array keeps the struct finite

    init(members: [Member], negated: Bool, subtracted: CharClass?) {
        self.members = members
        self.negated = negated
        self.subtracted = subtracted.map { [$0] } ?? []
    }
}

extension Node {
    /// heddle's AST-START-ANCHORED-P: every path begins with a start-of-input
    /// anchor. Conservative — a group answers false — because a false
    /// positive would skip positions where a match exists.
    var isStartAnchored: Bool {
        switch self {
        case .anchor(.start): return true
        case .sequence(let children): return children.first?.isStartAnchored ?? false
        case .alternation(let branches): return !branches.isEmpty && branches.allSatisfy(\.isStartAnchored)
        default: return false
        }
    }

    /// heddle's AST-NULLABLE-P: can match the empty string. An anchor, a
    /// back-reference and a look-around count as nullable.
    var isNullable: Bool {
        switch self {
        case .anchor, .empty, .backref, .lookaround: return true
        case .sequence(let children): return children.allSatisfy(\.isNullable)
        case .alternation(let branches): return branches.contains(where: \.isNullable)
        case .group(_, let body, _): return body.isNullable
        case .quantifier(let body, let min, _, _): return min == 0 || body.isNullable
        default: return false
        }
    }

    /// Whether this node or any below it satisfies `predicate`.
    func contains(where predicate: (Node) -> Bool) -> Bool {
        if predicate(self) { return true }
        switch self {
        case .sequence(let nodes), .alternation(let nodes):
            return nodes.contains { $0.contains(where: predicate) }
        case .group(_, let body, _), .quantifier(let body, _, _, _), .lookaround(let body, _, _):
            return body.contains(where: predicate)
        default:
            return false
        }
    }

    var hasBackreference: Bool { contains { if case .backref = $0 { return true } else { return false } } }
    var hasLookaround: Bool { contains { if case .lookaround = $0 { return true } else { return false } } }

    /// `^` and `$` as the m flag reads them (TRANSFORM-ANCHORS-MULTILINE).
    func multiline() -> Node {
        switch self {
        case .anchor(.start): return .anchor(.lineStart)
        case .anchor(.end): return .anchor(.lineEnd)
        case .sequence(let children): return .sequence(children.map { $0.multiline() })
        case .alternation(let branches): return .alternation(branches.map { $0.multiline() })
        case .group(let index, let body, let name): return .group(index: index, body: body.multiline(), name: name)
        case .quantifier(let body, let min, let max, let lazy):
            return .quantifier(body: body.multiline(), min: min, max: max, lazy: lazy)
        case .lookaround(let body, let behind, let negated):
            return .lookaround(body: body.multiline(), behind: behind, negated: negated)
        default: return self
        }
    }

    /// An upper bound on the NFA states compiling this builds, or a number
    /// above `limit` once one is certain (AST-NFA-SIZE-ESTIMATE): a counted
    /// repetition is unrolled, so `a{2147483647}` must be refused before it
    /// is built.
    func stateEstimate(limit: Int = Node.stateLimit) -> Int {
        switch self {
        case .sequence(let children):
            var total = 0
            for child in children {
                total += child.stateEstimate(limit: limit)
                if total > limit { return total }
            }
            return max(1, total)
        case .alternation(let branches):
            var total = 0
            for branch in branches {
                total += 2 + branch.stateEstimate(limit: limit)
                if total > limit { return total }
            }
            return total
        case .group(_, let body, _): return 2 + body.stateEstimate(limit: limit)
        case .lookaround(let body, _, _): return 3 + body.stateEstimate(limit: limit)
        case .quantifier(let body, let min, let max, _):
            let size = body.stateEstimate(limit: limit)
            let copies = min.addingReportingOverflow(max.map { $0 - min } ?? 1)
            if copies.overflow || copies.partialValue > limit / (size + 2) { return limit + 1 }
            return 5 + copies.partialValue * (size + 2)
        default: return 2
        }
    }

    /// A pattern matching the reverse of every string this one matches, its
    /// anchors mirrored (REVERSE-AST). Group numbers are kept; the reverse
    /// search reads none.
    func reversed() -> Node {
        switch self {
        case .sequence(let children): return .sequence(children.reversed().map { $0.reversed() })
        case .alternation(let branches): return .alternation(branches.map { $0.reversed() })
        case .group(let index, let body, let name): return .group(index: index, body: body.reversed(), name: name)
        case .quantifier(let body, let min, let max, let lazy):
            return .quantifier(body: body.reversed(), min: min, max: max, lazy: lazy)
        case .anchor(let kind):
            switch kind {
            case .start: return .anchor(.end)
            case .end: return .anchor(.start)
            case .lineStart: return .anchor(.revLineStart)
            case .lineEnd: return .anchor(.revLineEnd)
            case .revLineStart: return .anchor(.lineStart)
            case .revLineEnd: return .anchor(.lineEnd)
            case .wordBoundary, .nonWordBoundary: return self
            }
        default: return self
        }
    }

    /// The most NFA states a pattern may compile to (+NFA-STATE-LIMIT+).
    static let stateLimit = 100_000
}
