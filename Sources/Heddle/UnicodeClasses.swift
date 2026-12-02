/// The dialect's character classes — heddle's unicode.lisp — as code point
/// sets, read from the generated tables (UnicodeTables.swift), so that every
/// answer is the oracle's.
enum UnicodeClasses {

    // MARK: - General categories

    /// The category ID of `code`, an index into `UnicodeTables.categoryNames`.
    static func categoryID(_ code: UInt32) -> UInt8 {
        let starts = UnicodeTables.categoryRunStarts
        var lo = 0, hi = starts.count - 1
        while lo < hi {
            let mid = (lo + hi + 1) / 2
            if starts[mid] <= code { lo = mid } else { hi = mid - 1 }
        }
        return UnicodeTables.categoryRunIDs[lo]
    }

    /// Each general category's set, and each major class's (its first
    /// letter): built once.
    private static let categorySets: [String: CharSet] = {
        let names = UnicodeTables.categoryNames
        let starts = UnicodeTables.categoryRunStarts
        let ids = UnicodeTables.categoryRunIDs
        var ranges: [String: [ClosedRange<UInt32>]] = [:]
        for run in 0..<starts.count {
            let end = run + 1 < starts.count ? starts[run + 1] - 1 : CharSet.maxCodePoint
            let name = names[Int(ids[run])]
            ranges[name, default: []].append(starts[run]...end)
            ranges[String(name.prefix(1)), default: []].append(starts[run]...end)
        }
        return ranges.mapValues { CharSet(ranges: $0) }
    }()

    /// The names `\p{…}` accepts as general categories (+GENERAL-CATEGORIES+).
    static let generalCategories: Set<String> = [
        "L", "Lu", "Ll", "Lt", "Lm", "Lo", "M", "Mn", "Mc", "Me", "N", "Nd", "Nl", "No",
        "P", "Pc", "Pd", "Ps", "Pe", "Pi", "Pf", "Po", "Z", "Zs", "Zl", "Zp",
        "S", "Sm", "Sc", "Sk", "So", "C", "Cc", "Cf", "Co", "Cn", "Cs",
    ]

    static func category(_ name: String) -> CharSet { categorySets[name] ?? .empty }

    // MARK: - Blocks

    /// A block name compared as heddle's %BLOCK-RANGES compares its table's
    /// keys: no `_` or `-`, ignoring case.
    private static func blockKey(_ name: String) -> String {
        String(name.filter { $0 != "_" && $0 != "-" }).lowercased()
    }

    private static let xsdBlocks: [String: CharSet] = {
        var table: [String: CharSet] = [:]
        for (name, ranges) in UnicodeTables.xsdBlocks where table[blockKey(name)] == nil {
            table[blockKey(name)] = CharSet(ranges: ranges)
        }
        return table
    }()

    private static let renamedBlocks: [String: String] = {
        Dictionary(UnicodeTables.renamedBlocks.map { (blockKey($0.old), blockKey($0.current)) },
                   uniquingKeysWith: { first, _ in first })
    }()

    /// cl-unicode's own blocks, keyed loosely (letters and digits, ignoring
    /// case), for an `Is` name heddle's table does not hold.
    private static let unicodeBlocks: [String: CharSet] = {
        var table: [String: CharSet] = [:]
        for block in UnicodeTables.unicodeBlocks {
            table[looseKey(block.name)] = CharSet(ranges: [block.lo...block.hi])
        }
        return table
    }()

    private static func looseKey(_ name: String) -> String {
        String(name.unicodeScalars.filter { $0.properties.isAlphabetic || ("0"..."9").contains($0) }
            .map(Character.init)).lowercased()
    }

    /// The set `\p{NAME}` names — heddle's %CHAR-PROPERTY-TEST — or nil when
    /// the name is not one this port knows (the parser refuses it).
    static func property(_ name: String) -> CharSet? {
        let isBlock = name.count > 2 && (name.hasPrefix("Is") || name.contains(" "))
        if isBlock {
            let stripped = String((name.hasPrefix("Is") ? name.dropFirst(2) : Substring(name)).filter { $0 != " " })
            let key = blockKey(stripped)
            if let set = xsdBlocks[renamedBlocks[key] ?? key] { return set }
            // heddle asks cl-unicode for any other name; of what it knows,
            // this port has its blocks
            return unicodeBlocks[looseKey(stripped)]
        }
        if generalCategories.contains(name) { return category(name) }
        return nil
    }

    // MARK: - XML name characters

    /// XML 1.0 NameStartChar (+NAME-START-CHAR-RANGES+): `\i`.
    static let initialNameChar = CharSet(ranges: [
        0x3A...0x3A, 0x41...0x5A, 0x5F...0x5F, 0x61...0x7A,
        0xC0...0xD6, 0xD8...0xF6, 0xF8...0x2FF,
        0x370...0x37D, 0x37F...0x1FFF, 0x200C...0x200D,
        0x2070...0x218F, 0x2C00...0x2FEF, 0x3001...0xD7FF,
        0xF900...0xFDCF, 0xFDF0...0xFFFD, 0x10000...0xEFFFF,
    ])

    /// XML 1.0 NameChar: `\c`.
    static let nameChar = initialNameChar.union(CharSet(ranges: [
        0x2D...0x2E, 0x30...0x39, 0xB7...0xB7, 0x300...0x36F, 0x203F...0x2040,
    ]))

    // MARK: - Shorthands

    /// `\d`: Nd.
    static let digit = category("Nd")
    /// `\s`: space, tab, newline, carriage return — not form feed.
    static let space = CharSet([0x20, 0x09, 0x0A, 0x0D])
    /// `\w`: [^\p{P}\p{Z}\p{C}].
    static let word = category("P").union(category("Z")).union(category("C")).complement

    // MARK: - Case folding

    /// heddle's CASE-FOLD-CHAR: cl-unicode's simple lowercase mapping.
    static func fold(_ code: UInt32) -> UInt32 {
        let from = UnicodeTables.lowercaseFrom
        var lo = 0, hi = from.count - 1
        while lo <= hi {
            let mid = (lo + hi) / 2
            if from[mid] < code { lo = mid + 1 }
            else if from[mid] > code { hi = mid - 1 }
            else { return UnicodeTables.lowercaseTo[mid] }
        }
        return code
    }

    /// {c : fold(c) in lo...hi} (%FOLD-PREIMAGE-CHARSET): the range's code
    /// points the fold leaves alone, and every code point it moves into it.
    static func foldPreimage(_ lo: UInt32, _ hi: UInt32) -> CharSet {
        guard lo <= hi else { return .empty }
        var movedOut: [UInt32] = []
        var movedIn: [UInt32] = []
        for (index, code) in UnicodeTables.lowercaseFrom.enumerated() {
            if (lo...hi).contains(code) { movedOut.append(code) }
            if (lo...hi).contains(UnicodeTables.lowercaseTo[index]) { movedIn.append(code) }
        }
        return CharSet(ranges: [lo...hi]).subtracting(CharSet(movedOut)).union(CharSet(movedIn))
    }
}
