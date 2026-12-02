#!/usr/bin/env python3
"""The XSLT 3.0 suite's regex test sets as oracle cases.

Writes Tools/suite-cases.json: [[pattern, flags, input], ...], every
pattern with up to 16 of its match and non-match strings (and "" so that
a pattern with none is still compiled). Tools/oracle.lisp records heddle's
answers for them.

    python3 Tools/suite-cases.py ~/git/swift-xml-vocabularies/xslt30-test
"""
import json
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

NS = {"t": "http://www.w3.org/2012/10/xslt-test-catalog"}
SETS = ["regex-syntax", "regex-syntax-xslt20", "regex-classes"]
LIMIT = 16  # inputs a pattern


def literal(select):
    """An XPath string literal's value: '...' with '' for a quote."""
    select = select.strip()
    if len(select) >= 2 and select[0] == select[-1] and select[0] in "'\"":
        q = select[0]
        return select[1:-1].replace(q + q, q)
    return None


def main(root):
    cases = []
    for name in SETS:
        path = Path(root) / "tests" / "misc" / name / f"_{name}-test-set.xml"
        for case in ET.parse(path).getroot().iterfind("t:test-case", NS):
            params = {p.get("name"): literal(p.get("select", ""))
                      for p in case.iterfind("t:test/t:param", NS)}
            regex = params.get("regex")
            if regex is None:
                continue
            delimiter = params.get("delimiter") or ","
            inputs = [""]
            for key in ("match", "nonmatch"):
                if params.get(key):
                    inputs += params[key].split(delimiter)
            inputs = list(dict.fromkeys(inputs))
            if len(inputs) > LIMIT:
                # evenly across the list: a class's every character is too many
                inputs = [inputs[round(i * (len(inputs) - 1) / (LIMIT - 1))] for i in range(LIMIT)]
            for text in dict.fromkeys(inputs):
                cases.append([regex, "", text])
    out = Path(__file__).with_name("suite-cases.json")
    out.write_text(json.dumps(cases, ensure_ascii=False))
    print(f"{out}: {len(cases)} cases")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else Path.home() / "git/swift-xml-vocabularies/xslt30-test")
