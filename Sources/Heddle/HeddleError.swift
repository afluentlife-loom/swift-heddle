/// What heddle signals. Spec codes belong to the caller: an XPath engine
/// maps `invalidPattern` to err:FORX0002, as cl-xml's FN:COMPILE-PATTERN does.
public enum HeddleError: Error, Equatable, Sendable, CustomStringConvertible {
    /// Not a pattern this dialect has.
    case invalidPattern(String)
    /// A pattern too large to compile: a counted repetition unrolls past
    /// the state limit.
    case tooLarge(String)
    /// The backtracker exceeded its step limit on one search (PCRE2's
    /// match limit by another name).
    case backtrackLimitExceeded(limit: Int)
    /// A replacement string with a `$` not before a digit, or a `\` not
    /// before `\` or `$` (the caller's err:FORX0004).
    case invalidReplacement(String)
    /// fn:tokenize with a pattern that matches "" (err:FORX0003).
    case matchesEmptyString

    public var description: String {
        switch self {
        case .invalidReplacement(let message): return "XPath regex replacement: \(message)"
        case .matchesEmptyString: return "XPath regex: the pattern matches the empty string"
        case .invalidPattern(let message): return "XPath regex: \(message)"
        case .tooLarge(let message): return "XPath regex: \(message)"
        case .backtrackLimitExceeded(let limit):
            return "regular expression exceeded the backtracking step limit of \(limit)"
        }
    }
}
