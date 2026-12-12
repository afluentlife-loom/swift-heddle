import Testing
@testable import Heddle

/// The grammar's digits are ASCII [0-9]: a replacement's `$N`
/// (F&O 3.1 §5.6.4: `$` must be followed by a digit, else FORX0004), a
/// back-reference (F&O 3.1 §5.6.1, `"\" [1-9][0-9]*`) and a quantifier's
/// bounds (XSD 1.1 Part 2, `QuantExact ::= [0-9]+`). Any other Unicode
/// decimal digit (Nd) is none of these: U+0661 ARABIC-INDIC DIGIT ONE,
/// U+0663 THREE.

private let arabic1 = "\u{0661}"
private let arabic3 = "\u{0663}"
/// Thirteen groups, so a second digit can join a reference.
private let thirteen = "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)(m)"

private func refusedReplacement(_ body: () throws -> Any) -> Bool {
    do { _ = try body(); return false } catch let e as HeddleError {
        if case .invalidReplacement = e { return true }; return false
    } catch { return false }
}

private func refusedPattern(_ pattern: String) -> Bool {
    do { _ = try XPathRegex(pattern); return false } catch let e as HeddleError {
        if case .invalidPattern = e { return true }; return false
    } catch { return false }
}

/// Replacement: `$` then an Arabic-Indic digit is FORX0004, not a reference
/// to (missing) group 3 replaced by nothing ("ac").
@Test func replacementDollarNonASCIIDigitRefused() throws {
    let r = try XPathRegex("(b)")
    #expect(refusedReplacement { try r.replace(in: "abc", with: "$" + arabic3) })
    #expect(refusedReplacement { try XPathRegex.replacementParts("$" + arabic1, groupCount: 1) })
}

/// Replacement: after an ASCII digit, a non-ASCII one never joins the
/// reference — `$1٣` with thirteen groups is group 1 then "٣", not group 13.
@Test func replacementNonASCIIDigitNeverJoins() throws {
    let r = try XPathRegex(thirteen)
    #expect(try r.replace(in: "abcdefghijklm", with: "$1" + arabic3) == "a" + arabic3)
    #expect(try XPathRegex.replacementParts("$1" + arabic3, groupCount: 13)
            == [.group(1), .text(arabic3)])
}

/// Back-reference: `\١` is no back-reference (and no other escape).
@Test func backReferenceNonASCIIDigitRefused() {
    #expect(refusedPattern("(a)\\" + arabic1))
    #expect(refusedPattern("(a)\\" + arabic3))
}

/// Back-reference: after an ASCII digit, a non-ASCII one never joins —
/// `\1٣` with thirteen groups is `\1` then the literal "٣", not `\13`.
@Test func backReferenceNonASCIIDigitNeverJoins() throws {
    let r = try XPathRegex(thirteen + "\\1" + arabic3)
    #expect(try r.matches("abcdefghijklma" + arabic3))
    #expect(try !r.matches("abcdefghijklmm"))
}

/// Quantifier bounds: an Arabic-Indic digit is not a count, as the minimum,
/// the maximum, or a later digit of either.
@Test func quantifierNonASCIIDigitRefused() {
    #expect(refusedPattern("a{" + arabic3 + "}"))
    #expect(refusedPattern("a{" + arabic3 + ",}"))
    #expect(refusedPattern("a{1," + arabic3 + "}"))
    #expect(refusedPattern("a{1" + arabic3 + "}"))
    #expect(refusedPattern("a{1,2" + arabic3 + "}"))
}

/// The ASCII forms still read as before.
@Test func asciiDigitsUnchanged() throws {
    #expect(try XPathRegex("(b)").replace(in: "abc", with: "[$1$0]") == "a[bb]c")
    #expect(try XPathRegex(thirteen + "\\13").matches("abcdefghijklmm"))
    #expect(try XPathRegex("^a{2,3}$").matches("aaa"))
    #expect(try !XPathRegex("^a{2}$").matches("aaa"))
}
