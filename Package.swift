// swift-tools-version: 5.9
//
// swift-heddle — XPath regular expressions for Swift, ported by hand from
// heddle, the Common Lisp engine behind cl-xml-vocabularies. heddle is the
// differential oracle: what it answers, this answers.
//
// No dependencies. Generated Swift (the Unicode tables, from heddle's own
// Unicode data) is committed like any other source; the generator is a
// development-time step (Tools/), never a build plugin.

import PackageDescription

// Strict concurrency on every target, as in swift-xml-vocabularies, and as
// an upcoming feature rather than unsafe flags, which a dependency may not use.
let strictConcurrency: [SwiftSetting] = [
    .enableUpcomingFeature("StrictConcurrency")
]

let package = Package(
    name: "swift-heddle",
    platforms: [
        .macOS(.v13),
        .iOS(.v16),
    ],
    products: [
        .library(name: "Heddle", targets: ["Heddle"]),
    ],
    targets: [
        .target(name: "Heddle", swiftSettings: strictConcurrency),
        .testTarget(name: "HeddleTests", dependencies: ["Heddle"],
                    resources: [.copy("Oracle")],
                    swiftSettings: strictConcurrency),
    ]
)
