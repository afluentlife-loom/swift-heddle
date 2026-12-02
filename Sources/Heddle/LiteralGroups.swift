/// Groups from where a literal is — heddle's %LITERAL-GROUPS and the
/// reverse-inner plan (%AST-REVERSE-INNER) behind it.
///
/// When every match is PREFIX · LITERAL · REST, and every group is the whole
/// pattern, the whole PREFIX or the whole REST, a match's groups follow from
/// where its literal is. That is the first occurrence of the literal's first
/// character in the match when no match of PREFIX can hold it, and the last
/// when no match of REST can and the literal holds it only first (XPath's \w
/// holds `=`, so the groups of (\w+)=(\d+) follow from its last `=`).
/// Patterns that are not one-pass often are this: (\w+)=(\d+), (.+)/([^/]+).
struct LiteralGroups: Sendable {
    /// the literal's first character, as UTF-8, and the literal's length in bytes
    let first: [UInt8]
    let literalLength: Int
    let fromLast: Bool
    let outer: [Int]
    let prefixGroup: Int?
    let suffixGroup: Int?
    let groupCount: Int
    /// 2 × (groupCount + 1) -1s, copied per match (Program.blankGroups)
    let blankGroups: [Int]

    /// The plan for `ast`, or nil when its groups do not follow from a
    /// literal. Case-insensitive patterns are declined: the search is exact.
    static func plan(_ ast: Node, groupCount: Int, caseInsensitive: Bool, singleLine: Bool) -> LiteralGroups? {
        guard !caseInsensitive, groupCount > 0 else { return nil }
        var outer: [Int] = []
        var top = ast
        while true {
            if case .sequence(let children) = top, children.count == 1 { top = children[0]; continue }
            if case .group(let index, let body, _) = top { outer.append(index); top = body; continue }
            break
        }
        guard case .sequence(let children) = top,
              let j = children.firstIndex(where: { if case .literal = $0 { return true } else { return false } }),
              j > 0 else { return nil }
        var run: [UInt32] = []
        for child in children[j...] { if case .literal(let c) = child { run.append(c) } else { break } }
        let prefix = Array(children[..<j]), rest = Array(children[(j + run.count)...])
        func groupsIn(_ n: Node) -> Int {
            switch n {
            case .group(_, let body, _): return 1 + groupsIn(body)
            case .sequence(let c), .alternation(let c): return c.reduce(0) { $0 + groupsIn($1) }
            case .quantifier(let body, _, _, _): return groupsIn(body)
            default: return 0
            }
        }
        func soleGroup(_ nodes: [Node]) -> Int? {
            guard nodes.count == 1, case .group(let index, let body, _) = nodes[0], groupsIn(body) == 0 else { return nil }
            return index
        }
        let prefixGroup = soleGroup(prefix), suffixGroup = soleGroup(rest)
        guard prefixGroup != nil || prefix.reduce(0, { $0 + groupsIn($1) }) == 0,
              suffixGroup != nil || rest.reduce(0, { $0 + groupsIn($1) }) == 0 else { return nil }
        let c = run[0]
        // %RI-FREE-OF-P: every character node's set lacks C; an anchor, a
        // back-reference or anything without a set declines
        func freeOf(_ n: Node) -> Bool {
            switch n {
            case .sequence(let nodes), .alternation(let nodes): return nodes.allSatisfy(freeOf)
            case .group(_, let body, _), .quantifier(let body, _, _, _): return freeOf(body)
            case .empty: return true
            default:
                guard let set = Compiler.charSet(of: n, caseInsensitive: false, singleLine: singleLine) else { return false }
                return !set.contains(c)
            }
        }
        let fromLast: Bool
        if prefix.allSatisfy(freeOf) { fromLast = false }
        else if !run.dropFirst().contains(c) && rest.allSatisfy(freeOf) { fromLast = true }
        else { return nil }
        let first = Array(String(Unicode.Scalar(c)!).utf8)
        let length = run.reduce(0) { $0 + String(Unicode.Scalar($1)!).utf8.count }
        return LiteralGroups(first: first, literalLength: length, fromLast: fromLast, outer: outer,
                             prefixGroup: prefixGroup, suffixGroup: suffixGroup, groupCount: groupCount,
                             blankGroups: groupCount < Program.blanks.count ? Program.blanks[groupCount].0
                                 : [Int](repeating: -1, count: 2 * (groupCount + 1)))
    }

    /// The groups of the match input[s, e), per group number (start, end) or
    /// -1s; nil when the literal is not there (it always is, in a match).
    func groups(_ input: Input, _ s: Int, _ e: Int) -> [Int]? {
        let bytes = input.bytes
        let n = first.count
        func at(_ i: Int) -> Bool {
            for k in 0..<n where bytes[i + k] != first[k] { return false }
            return true
        }
        var found = -1
        if fromLast {
            var i = e - n
            while i >= s { if at(i) { found = i; break }; i -= 1 }
        } else {
            var i = s
            while i + n <= e { if at(i) { found = i; break }; i += 1 }
        }
        guard found >= 0 else { return nil }
        var groups = blankGroups
        for g in outer { groups[2 * g] = s; groups[2 * g + 1] = e }
        if let g = prefixGroup { groups[2 * g] = s; groups[2 * g + 1] = found }
        if let g = suffixGroup { groups[2 * g] = found + literalLength; groups[2 * g + 1] = e }
        return groups
    }
}
