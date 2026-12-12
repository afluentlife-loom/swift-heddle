# swift-heddle

XPath regular expressions for Swift: a hand port of heddle, the Common Lisp
engine behind cl-xml-vocabularies, for swift-xml-vocabularies. heddle is the
differential oracle — what it answers, this answers.

```swift
.package(url: "https://github.com/afluentlife-loom/swift-heddle", from: "0.1.0")
```

```swift
import Heddle

let r = try XPathRegex("(\\w+)=(\\d+)", flags: XPathRegexFlags("i")!, dialect: .xpath30)
try r.matches("key=42")                       // fn:matches
try r.allMatches(in: s)                       // every match, groups as UTF-8 ranges
try r.replace(in: s, with: "$2=$1")           // fn:replace
try r.split(s)                                // fn:tokenize
```

Errors are `HeddleError`; the spec codes are the caller's (an invalid
pattern is err:FORX0002, a bad replacement FORX0004, the step limit
XPDY0130, as swift-xml-vocabularies maps them).

- **The dialect exactly:** XSD Part 2 Appendix F as F&O 3.1 §5.6.1 extends
  it, and F&O 4.0's additions (named groups, `\k<name>`, `\b` `\B`,
  look-arounds, the `c` flag), by tier: `RegexDialect.xpath20` to `.maximal`.
  Anything XPath does not have is refused.
- **XPath's back-references, not Perl's:** a back-reference to a group that
  captured nothing matches the zero-length string (F&O 3.1 §5.6.1.4), so
  `(a)|\1` matches "x"; and in a repetition holding both the group and the
  back-reference, a capture from an earlier iteration is nothing to a later
  one, so `^((.)?a\2)+$` matches "babadad" (QT3 perl-tests p294, p295, p303;
  heddle 0cc6c88, 99120d6).
- **UTF-8 throughout:** a search reads the string's own bytes; positions are
  UTF-8 offsets.
- **Engines, routed as heddle routes them** (`XPathRegex.routing` says which
  and why):
  - for a regular pattern, once warm (4,096 characters searched, or an input
    of 1,024): the **search DFAs**, forward for a match's end and reversed
    for its start, lazy, keyed by alphabet class, with an idle skip; groups
    from **literal groups**, **one-pass**, the **cached thread lists** or the
    **bounded backtracker**, in that order; matches close together with
    groups by **tracked-search**, the thread lists in one pass;
  - groups wanted, the pattern anchored or its matches close together: the
    **flat backtracker**, budgeted, ICU's way (a loop over one class read as
    one run), giving up quietly to the engines above past its budget;
  - cold, the **Pike VM**, linear in the input;
  - for back-references, look-arounds and a repetition too large to unroll,
    the **flat backtracker**, exactly: step-limited (PCRE2's limit) step for
    step as the reference backtracker; captures F&O leaves
    implementation-dependent by its first path, found in polynomial time by
    the bounded backtracker.
- **Thread-safe:** a compiled `XPathRegex` is a `Sendable` value; each regex
  keeps a pooled scratch, and a second thread builds its own.
- **Matches share one buffer:** a call's matches are views of one store.
  `utf8Group(n)` and `group(n, in:)` read a group and make nothing;
  `utf8Groups` makes its array when asked for.
- **Apple platforms and Linux:** the one platform piece is the lock
  (`Lock.swift`: an unfair lock on Apple's, a pthread mutex elsewhere); the
  suite passes on both.
- **Unicode from the oracle:** `UnicodeTables.swift` is generated from
  heddle's own data (cl-unicode, Unicode 13), not read from the standard
  library, so the two answer alike.

## The name

A heddle is the part of a loom that lifts and orders the warp threads.
Here the ordered list of threads is the machine: the engines step a match's
threads in priority order, as heddles hold warp threads in theirs. And as
heddles hold the warp together on the loom, heddle is the one engine that
ties the xml-vocabularies together: in cl-xml-vocabularies XPath's
functions, XSLT's `xsl:analyze-string` and XSD's pattern facets all run on
it, and in swift-xml-vocabularies the XPath and XSLT ones run on this port. The
name says nothing about regex, which the description does, and names no
algorithm, dialect or era; it was chosen over `linear-regex`, `treadle`,
`regex-machines` and others when the engine left cl-xml-vocabularies.

## The oracle

`Tools/oracle.lisp` records heddle's answers over five corpora and the
tests replay them (`Tests/HeddleTests/Oracle`):

| corpus | cases | what |
|---|---|---|
| qt3 | 270 | the QT3 regex calls the regex baseline replays |
| suite | 4,574 | the XSLT 3.0 suite's regex-syntax, -xslt20 and -classes patterns, up to 16 strings each |
| fuzz | 8,000 | heddle's fuzzer's patterns and inputs, five seeds |
| fuzz40 | 8,000 | 4.0's constructs, case pairs past ASCII, the x flag |
| digits | 85 | a digit past ASCII where the grammar says [0-9] (`$٣`, `(a)\١`, `a{٣}`), beside its ASCII control |

Each case compares: whether the pattern compiles under each tier, fn:matches,
every match with its groups, fn:replace and fn:tokenize.

The tool prints the heddle it loaded (directory and git HEAD) and writes
`Oracle/PROVENANCE`: per corpus, the heddle HEAD that recorded it and the
date. The tests do not read it. `ORACLE_CORPORA=digits` (or `qt3,suite`)
records only those corpora and keeps the others' lines.

```sh
python3 Tools/suite-cases.py ~/git/swift-xml-vocabularies/xslt30-test
sbcl --non-interactive --eval '(load "~/quicklisp/setup.lisp")' \
     --eval '(ql:quickload "heddle/fuzz" :silent t)' --load Tools/oracle.lisp
sbcl --non-interactive --eval '(load "~/quicklisp/setup.lisp")' \
     --eval '(ql:quickload "heddle/xpath" :silent t)' --load Tools/unicode-tables.lisp
swift test
```

## Speed

Against ICU through swift-xml-vocabularies' former `NSRegularExpression` path,
in one process, turn about (regex baseline rows; heddle ÷ ICU, below 1 is
faster), 2026-10-17, release 0.3.0. No row is slower than ICU:

| | rows | heddle ÷ ICU |
|---|---|---|
| misses over 99 KB | R03 R04 S5 X8 | 0.05–0.06 |
| keyword alternation | X3 X4 | 0.01 |
| CJK miss | R08 | 0.004 |
| first-character misses | S1–S4 | 0.18–0.40 |
| compiling | R14 X9; R02 (328 patterns) | 0.06–0.07; 0.47 |
| scans, replace | R05 X1 X5 X6 R06 | 0.04–0.34 |
| scans, many hits | R07 R09 X2 | 0.55–0.66 |
| per call | R11 R13; R12 (groups) | 0.21 0.16; 0.50 |
| groups | G1 G2 G3 G4 R10 | 0.76 0.73 0.62 0.63 0.60 |
| back-references | C16 C20 | 0.90 0.32 |
| a cold replay of QT3's calls | R01 | 0.66 |

The experiments behind these, with their predictions, are in
swift-xml-vocabularies-regexbench (`Benchmarks/RegexBaseline/experiments`,
36 to 45).

## Licence

MIT.
