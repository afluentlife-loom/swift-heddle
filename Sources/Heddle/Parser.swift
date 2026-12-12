/// The XPath regular expression grammar — heddle's parser.lisp, ported line
/// for line. XSD Part 2 Appendix F as F&O 3.1 §5.6.1 extends it, and F&O
/// 4.0 §6.1's additions by tier. Anything XPath does not have is refused
/// here: this parser is the arbiter of what is a pattern.

/// XPath's regex grammar grew. A tier admits a feature when it is at or
/// above the feature's; the default is the maximum, and restricting is
/// opt-in.
public enum RegexDialect: Int, Comparable, Sendable, CaseIterable {
    case xpath20, xpath30, xpath40, maximal

    public static func < (a: RegexDialect, b: RegexDialect) -> Bool { a.rawValue < b.rawValue }

    /// Constructs that do not exist at every spec level (+REGEX-DIALECT-FEATURES+).
    public enum Feature: Sendable, CaseIterable {
        case nonCapturingGroups, namedGroups, namedBackreferences, hashEscape,
             comments, wordBoundaries, lookaround

        public var since: RegexDialect {
            switch self {
            case .nonCapturingGroups: return .xpath30
            default: return .xpath40
            }
        }

        public var syntax: String {
            switch self {
            case .nonCapturingGroups: return "(?:…)"
            case .namedGroups: return "(?<name>…)"
            case .namedBackreferences: return "\\k<name>"
            case .hashEscape: return "\\#"
            case .comments: return "#…# under the c flag"
            case .wordBoundaries: return "\\b \\B"
            case .lookaround: return "(?=…) (?!…) (?<=…) (?<!…)"
            }
        }
    }

    public func allows(_ feature: Feature) -> Bool { self == .maximal || self >= feature.since }
}

/// What the parser hands the compiler.
struct ParsedPattern {
    var ast: Node
    var groupCount: Int
    /// (name, group number) for 4.0's named groups, in order.
    var groupNames: [(String, Int)]
    var hasLookaround: Bool
}

struct Parser {
    private let text: [UInt32]
    private var pos = 0
    private let dialect: RegexDialect
    private var groupCount = 0
    /// Groups whose `)` has been read: a back-reference may name only these.
    private var closedGroups: Set<Int> = []
    private var groupNames: [(String, Int)] = []
    /// Whether the atom last read is an assertion, which 4.0 lets no
    /// quantifier follow; and whether a lookbehind's body is being read.
    private var assertion = false
    private var inLookbehind = false
    private var lookaround = false

    private init(_ text: [UInt32], dialect: RegexDialect) {
        self.text = text
        self.dialect = dialect
    }

    /// PARSE-REGEX. With q the whole pattern is literal; c strips comments
    /// first, then x strips white space (F&O 4.0 §6.1.3).
    static func parse(_ pattern: String, dialect: RegexDialect = .maximal,
                      extended: Bool = false, quote: Bool = false,
                      comments: Bool = false) throws -> ParsedPattern {
        var scalars = pattern.unicodeScalars.map(\.value)
        if quote {
            return ParsedPattern(ast: .sequence(scalars.map { .literal($0) }),
                                 groupCount: 0, groupNames: [], hasLookaround: false)
        }
        if comments { scalars = try stripComments(scalars, dialect: dialect) }
        if extended { scalars = stripExtendedWhitespace(scalars) }
        var parser = Parser(scalars, dialect: dialect)
        let ast = try parser.parseAlternation()
        if !parser.atEnd {
            throw parser.error("unexpected '\(Parser.show(parser.peek!))'")
        }
        return ParsedPattern(ast: ast, groupCount: parser.groupCount,
                             groupNames: parser.groupNames, hasLookaround: parser.lookaround)
    }

    // MARK: - Pre-processing

    private static func isWhite(_ c: UInt32) -> Bool { c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D }

    /// The x flag: unescaped white space removed outside a class, and nothing
    /// else — F&O 3.1 §5.6.2 has no `#` comments in x mode. A backslash before
    /// white space binds across it: `hello\ sworld` is `hello\sworld`.
    static func stripExtendedWhitespace(_ p: [UInt32]) -> [UInt32] {
        var out: [UInt32] = []
        var i = 0
        var inClass = false
        let backslash: UInt32 = 0x5C
        while i < p.count {
            let c = p[i]
            if c == backslash, i + 1 < p.count, !isWhite(p[i + 1]) {
                out.append(c); out.append(p[i + 1]); i += 2
            } else if c == backslash, i + 1 < p.count, !inClass {
                out.append(c); i += 2           // keep the backslash, drop the space
            } else if c == 0x5B, !inClass {
                inClass = true; out.append(c); i += 1
            } else if c == 0x5D, inClass {
                inClass = false; out.append(c); i += 1
            } else if !inClass, isWhite(c) {
                i += 1
            } else {
                out.append(c); i += 1
            }
        }
        return out
    }

    /// The c flag (F&O 4.0 §6.1.1): a `#` not escaped and not in a class
    /// begins a comment that ends at the next `#` or the end; both go.
    static func stripComments(_ p: [UInt32], dialect: RegexDialect) throws -> [UInt32] {
        guard dialect.allows(.comments) else {
            throw HeddleError.invalidPattern("the c flag requires XPath 4.0")
        }
        var out: [UInt32] = []
        var i = 0
        var depth = 0
        while i < p.count {
            let c = p[i]
            if c == 0x5C, i + 1 < p.count {
                out.append(c); out.append(p[i + 1]); i += 2
            } else if c == 0x5B {
                depth += 1; out.append(c); i += 1
            } else if c == 0x5D, depth > 0 {
                depth -= 1; out.append(c); i += 1
            } else if c == 0x23, depth == 0 {
                if let close = p[(i + 1)...].firstIndex(of: 0x23) { i = close + 1 } else { i = p.count }
            } else {
                out.append(c); i += 1
            }
        }
        return out
    }

    // MARK: - Reading

    private var atEnd: Bool { pos >= text.count }
    private var peek: UInt32? { pos < text.count ? text[pos] : nil }
    private func peek(at offset: Int) -> UInt32? { pos + offset < text.count ? text[pos + offset] : nil }

    @discardableResult
    private mutating func advance() -> UInt32? {
        guard pos < text.count else { return nil }
        defer { pos += 1 }
        return text[pos]
    }

    private mutating func expect(_ c: Character) throws {
        guard advance() == c.unicodeScalars.first!.value else {
            throw error("expected '\(c)'")
        }
    }

    private func error(_ message: String) -> HeddleError {
        .invalidPattern("at position \(pos): \(message)")
    }

    private static func show(_ c: UInt32) -> String { Unicode.Scalar(c).map { String(Character($0)) } ?? "?" }

    private func at(_ s: String, offset: Int = 0) -> Bool {
        let scalars = s.unicodeScalars.map(\.value)
        guard pos + offset + scalars.count <= text.count else { return false }
        return Array(text[(pos + offset)..<(pos + offset + scalars.count)]) == scalars
    }

    private static func ascii(_ c: Character) -> UInt32 { c.unicodeScalars.first!.value }

    /// A grammar digit, 0 to 9 only: the replacement's `$N` (F&O 3.1
    /// §5.6.4), a back-reference (`"\" [1-9][0-9]*`, F&O 3.1 §5.6.1) and a
    /// quantifier's bounds (`[0-9]+`, XSD 1.1 Part 2) are all ASCII. Up to
    /// 0.3.1 this was SBCL's DIGIT-CHAR-P in radix 10, as heddle reads them,
    /// and took any Unicode decimal digit: `$٣` was group 3, `a{٣}` three
    /// a's.
    static func digitValue(_ c: UInt32) -> Int? {
        c >= 0x30 && c <= 0x39 ? Int(c - 0x30) : nil
    }

    // MARK: - Grammar

    /// branch ('|' branch)*
    private mutating func parseAlternation() throws -> Node {
        let first = try parseBranch()
        var branches: [Node] = []
        while peek == Parser.ascii("|") {
            advance()
            branches.append(try parseBranch())
        }
        return branches.isEmpty ? first : .alternation([first] + branches)
    }

    /// piece*
    private mutating func parseBranch() throws -> Node {
        var pieces: [Node] = []
        while let c = peek, c != Parser.ascii("|"), c != Parser.ascii(")") {
            pieces.append(try parsePiece())
        }
        switch pieces.count {
        case 0: return .empty
        case 1: return pieces[0]
        default: return .sequence(pieces)
        }
    }

    /// atom quantifier? — and in 4.0 an assertion takes no quantifier.
    private mutating func parsePiece() throws -> Node {
        let atom = try parseAtom()
        if let c = peek, [Parser.ascii("*"), Parser.ascii("+"), Parser.ascii("?"), Parser.ascii("{")].contains(c) {
            if assertion && dialect >= .xpath40 {
                throw error("an assertion cannot be followed by a quantifier in XPath 4.0")
            }
            return try parseQuantifier(atom)
        }
        return atom
    }

    /// groupName ::= [A-Za-z][A-Za-z0-9]*, then `>`.
    private mutating func parseGroupName() throws -> String {
        var name: [UInt32] = []
        while let c = peek, c != Parser.ascii(">") { name.append(c); advance() }
        try expect(">")
        func letter(_ c: UInt32) -> Bool { (0x61...0x7A).contains(c) || (0x41...0x5A).contains(c) }
        let text = String(String.UnicodeScalarView(name.compactMap(Unicode.Scalar.init)))
        guard let first = name.first, letter(first),
              name.allSatisfy({ letter($0) || (0x30...0x39).contains($0) }) else {
            throw error("\"\(text)\" is not a group name: a letter, then letters and digits")
        }
        return text
    }

    private static let lookaroundOpenings: [(String, behind: Bool, negated: Bool)] = [
        ("?=", false, false), ("?!", false, true), ("?<=", true, false), ("?<!", true, true),
        ("*positive_lookahead:", false, false), ("*negative_lookahead:", false, true),
        ("*positive_lookbehind:", true, false), ("*negative_lookbehind:", true, true),
    ]

    /// After `(`: the look-around that opens here, if one does.
    private func lookaroundOpening() -> (length: Int, behind: Bool, negated: Bool)? {
        guard let c = peek, c == Parser.ascii("?") || c == Parser.ascii("*") else { return nil }
        for opening in Parser.lookaroundOpenings where at(opening.0) {
            return (opening.0.unicodeScalars.count, opening.behind, opening.negated)
        }
        return nil
    }

    /// A look-around's body and its `)`. A lookbehind holds only
    /// alternatives of single characters and classes (F&O 4.0 §6.1.8.5).
    private mutating func parseLookaround(behind: Bool, negated: Bool) throws -> Node {
        let outer = inLookbehind
        inLookbehind = outer || behind
        let body = try parseAlternation()
        inLookbehind = outer
        try expect(")")
        lookaround = true
        if behind {
            func single(_ node: Node) -> Bool {
                switch node {
                case .literal, .dot, .charClass, .property, .xmlClass, .shorthand: return true
                default: return false
                }
            }
            func simple(_ branch: Node) -> Bool {
                switch branch {
                case .empty: return true
                case .sequence(let children): return children.allSatisfy(single)
                default: return single(branch)
                }
            }
            let branches: [Node]
            if case .alternation(let b) = body { branches = b } else { branches = [body] }
            guard branches.allSatisfy(simple) else {
                throw error("a lookbehind holds only single characters and classes, in alternatives")
            }
        }
        return .lookaround(body: body, behind: behind, negated: negated)
    }

    /// An atom or an assertion, noting which (PARSE-ATOM): `(?:^)` is an atom.
    private mutating func parseAtom() throws -> Node {
        let start = pos
        let node = try parseAtomBody()
        let wasNonCapturing = start + 3 <= text.count
            && Array(text[start..<(start + 3)]) == [Parser.ascii("("), Parser.ascii("?"), Parser.ascii(":")]
        switch node {
        case .anchor, .lookaround: assertion = !wasNonCapturing
        default: assertion = false
        }
        return node
    }

    private mutating func parseAtomBody() throws -> Node {
        guard let c = peek else { throw HeddleError.invalidPattern("unexpected end of pattern") }
        switch c {
        case Parser.ascii("."): advance(); return .dot
        case Parser.ascii("^"): advance(); return .anchor(.start)
        case Parser.ascii("$"): advance(); return .anchor(.end)
        case Parser.ascii("\\"): return try parseEscape()
        case Parser.ascii("["): return .charClass(try parseCharClass())
        case Parser.ascii("("):
            advance()
            if inLookbehind { throw error("a lookbehind cannot hold a parenthesized expression") }
            if dialect.allows(.lookaround), let opening = lookaroundOpening() {
                pos += opening.length
                return try parseLookaround(behind: opening.behind, negated: opening.negated)
            }
            if peek == Parser.ascii("?"), peek(at: 1) == Parser.ascii("<"),
               let third = peek(at: 2), third != Parser.ascii("="), third != Parser.ascii("!"),
               dialect.allows(.namedGroups) {
                pos += 2
                let name = try parseGroupName()
                if groupNames.contains(where: { $0.0 == name }) {
                    throw error("the name \(name) is used for more than one group")
                }
                groupCount += 1
                let index = groupCount
                groupNames.append((name, index))
                let body = try parseAlternation()
                try expect(")")
                closedGroups.insert(index)
                return .group(index: index, body: body, name: name)
            }
            if peek == Parser.ascii("?") {
                advance()
                guard peek == Parser.ascii(":") else {
                    throw error("'(?\(peek.map(Parser.show) ?? "")' is not a valid group; XPath has only (?:")
                }
                guard dialect.allows(.nonCapturingGroups) else {
                    throw error("(?:…) requires XPath 3.0")
                }
                advance()
                let body = try parseAlternation()
                try expect(")")
                return body
            }
            groupCount += 1
            let index = groupCount
            let body = try parseAlternation()
            try expect(")")
            closedGroups.insert(index)
            return .group(index: index, body: body, name: nil)
        case Parser.ascii(")"), Parser.ascii("|"), Parser.ascii("{"), Parser.ascii("}"),
             Parser.ascii("]"), Parser.ascii("*"), Parser.ascii("+"), Parser.ascii("?"):
            throw error("unexpected '\(Parser.show(c))'")
        default:
            advance()
            return .literal(c)
        }
    }

    // MARK: - Escapes

    /// XSD SingleCharEsc, plus `\$`: a whitelist, so that `\u` `\x` `\A` and
    /// every escape nobody thought of are refused.
    private static let singleCharEscapes: Set<UInt32> = Set("nrt\\|.?*+(){}-[]^$".unicodeScalars.map(\.value))

    private func isSingleCharEscape(_ c: UInt32) -> Bool {
        Parser.singleCharEscapes.contains(c) || (c == Parser.ascii("#") && dialect.allows(.hashEscape))
    }

    /// `{NAME}` after `\p` or `\P`: letters, digits and hyphens, and a name
    /// the classes know.
    private mutating func parsePropertyEscape(negated: Bool) throws -> Node {
        try expect("{")
        var name: [UInt32] = []
        while let c = peek, c != Parser.ascii("}") { name.append(c); advance() }
        try expect("}")
        let text = String(String.UnicodeScalarView(name.compactMap(Unicode.Scalar.init)))
        guard name.allSatisfy({ (0x61...0x7A).contains($0) || (0x41...0x5A).contains($0)
                                || (0x30...0x39).contains($0) || $0 == 0x2D }) else {
            throw error("\"\(text)\" is not a category or block name")
        }
        guard UnicodeClasses.property(text) != nil else {
            throw error("no such Unicode property \"\(text)\"")
        }
        return .property(name: text, negated: negated)
    }

    /// The class escapes shared by atoms and class members.
    private mutating func classEscape(_ c: UInt32) throws -> Node? {
        switch c {
        case Parser.ascii("d"), Parser.ascii("D"): return .shorthand(.digit, negated: c == Parser.ascii("D"))
        case Parser.ascii("s"), Parser.ascii("S"): return .shorthand(.space, negated: c == Parser.ascii("S"))
        case Parser.ascii("w"), Parser.ascii("W"): return .shorthand(.word, negated: c == Parser.ascii("W"))
        case Parser.ascii("i"), Parser.ascii("I"): return .xmlClass(.initialNameChar, negated: c == Parser.ascii("I"))
        case Parser.ascii("c"), Parser.ascii("C"): return .xmlClass(.nameChar, negated: c == Parser.ascii("C"))
        case Parser.ascii("p"), Parser.ascii("P"): return try parsePropertyEscape(negated: c == Parser.ascii("P"))
        default: return nil
        }
    }

    private mutating func parseEscape() throws -> Node {
        advance()
        guard let c = advance() else { throw error("pattern ends with a backslash") }
        switch c {
        case Parser.ascii("n"): return .literal(0x0A)
        case Parser.ascii("r"): return .literal(0x0D)
        case Parser.ascii("t"): return .literal(0x09)
        default: break
        }
        if let node = try classEscape(c) { return node }
        if var index = Parser.digitValue(c) {
            // further digits join while that many groups have OPENED; the
            // reference must then name a CLOSED group (F&O 3.1 §5.6.1.4)
            while let next = peek, let digit = Parser.digitValue(next) {
                let wider = index.multipliedReportingOverflow(by: 10)
                guard !wider.overflow, wider.partialValue + digit <= groupCount else { break }
                index = wider.partialValue + digit
                advance()
            }
            guard closedGroups.contains(index) else {
                throw error("\\\(index) does not refer to a completed group")
            }
            return .backref(index)
        }
        if c == Parser.ascii("k"), dialect.allows(.namedBackreferences) {
            try expect("<")
            let name = try parseGroupName()
            guard let index = groupNames.first(where: { $0.0 == name })?.1 else {
                throw error("\\k<\(name)> names no group")
            }
            guard closedGroups.contains(index) else {
                throw error("\\k<\(name)> does not refer to a completed group")
            }
            return .backref(index)
        }
        if (c == Parser.ascii("b") || c == Parser.ascii("B")), dialect.allows(.wordBoundaries) {
            return .anchor(c == Parser.ascii("b") ? .wordBoundary : .nonWordBoundary)
        }
        if isSingleCharEscape(c) { return .literal(c) }
        throw error("'\\\(Parser.show(c))' is not an escape XPath regex has")
    }

    // MARK: - Character classes

    private var atSubtraction: Bool { peek == Parser.ascii("-") && peek(at: 1) == Parser.ascii("[") }

    /// `[…]`, with an optional subtraction `[a-z-[aeiou]]`. No `]`-first
    /// special case: XSD requires `\]`.
    private mutating func parseCharClass() throws -> CharClass {
        advance()
        var negated = false
        if peek == Parser.ascii("^") { advance(); negated = true }
        var members: [CharClass.Member] = []
        while let c = peek, c != Parser.ascii("]"), !atSubtraction {
            if c == Parser.ascii("[") { throw error("unescaped '[' inside a character class") }
            members.append(try parseClassMember())
        }
        var subtracted: CharClass?
        if atSubtraction {
            if members.isEmpty { throw error("nothing to subtract from") }
            advance()
            subtracted = try parseCharClass()
        }
        if members.isEmpty { throw error("empty character class") }
        try expect("]")
        return CharClass(members: members, negated: negated, subtracted: subtracted)
    }

    /// One member: a character, a range, or an escape. A `-` before `]` or
    /// `[` is a literal, not a range.
    private mutating func parseClassMember() throws -> CharClass.Member {
        let first = try parseClassAtom()
        guard case .char(let lo) = first, peek == Parser.ascii("-"),
              let after = peek(at: 1), after != Parser.ascii("["), after != Parser.ascii("]") else {
            return first
        }
        advance()
        guard case .char(let hi) = try parseClassAtom() else {
            throw error("a multi-character escape cannot end a range")
        }
        if hi < lo { throw error("range \(Parser.show(lo))-\(Parser.show(hi)) runs backwards") }
        return .range(lo, hi)
    }

    private mutating func parseClassAtom() throws -> CharClass.Member {
        guard let c = peek else { throw error("unterminated character class") }
        guard c == Parser.ascii("\\") else { advance(); return .char(c) }
        advance()
        guard let e = advance() else { throw HeddleError.invalidPattern("class ends with backslash") }
        switch e {
        case Parser.ascii("n"): return .char(0x0A)
        case Parser.ascii("r"): return .char(0x0D)
        case Parser.ascii("t"): return .char(0x09)
        default: break
        }
        if let node = try classEscape(e) { return .node(node) }
        if isSingleCharEscape(e) { return .char(e) }
        throw error("'\\\(Parser.show(e))' is not an escape XPath regex has")
    }

    // MARK: - Quantifiers

    /// `*` `+` `?` `{n}` `{n,}` `{n,m}`, and a lazy `?` after.
    private mutating func parseQuantifier(_ body: Node) throws -> Node {
        let c = advance()!
        var min = 0
        var max: Int? = nil
        switch c {
        case Parser.ascii("*"): break
        case Parser.ascii("+"): min = 1
        case Parser.ascii("?"): max = 1
        default:
            min = try parseInteger()
            if peek == Parser.ascii("}") {
                advance(); max = min
            } else if peek == Parser.ascii(",") {
                advance()
                if let next = peek, Parser.digitValue(next) != nil { max = try parseInteger() }
                try expect("}")
            } else {
                try expect("}")
            }
        }
        if let max, max < min { throw error("quantifier {\(min),\(max)} has its bounds reversed") }
        var lazy = false
        if peek == Parser.ascii("?") { advance(); lazy = true }
        return .quantifier(body: body, min: min, max: max, lazy: lazy)
    }

    /// SBCL's MOST-POSITIVE-FIXNUM: heddle's quantifier node holds its counts
    /// as fixnums, so a larger one is refused (a type error the engine
    /// reports as FORX0002), and this refuses it too.
    static let countLimit = 4_611_686_018_427_387_903

    /// A non-negative integer, at most `countLimit`.
    private mutating func parseInteger() throws -> Int {
        var value = 0
        var digits = 0
        var tooLarge = false
        while let c = peek, let d = Parser.digitValue(c) {
            let next = value.multipliedReportingOverflow(by: 10)
            if next.overflow || next.partialValue > Parser.countLimit - d { tooLarge = true }
            else { value = next.partialValue + d }
            digits += 1
            advance()
        }
        if digits == 0 { throw error("expected an integer") }
        if tooLarge { throw error("a count above \(Parser.countLimit)") }
        return value
    }
}
