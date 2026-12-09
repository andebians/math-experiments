#!/usr/bin/env python3
"""Check the output of PowerMaps/Audit.lean: every `#print axioms` line must list a subset of the
three standard axioms, and the expected number of such lines must be present.

Usage: python3 tools/check_axioms.py AUDIT_OUTPUT_FILE EXPECTED_NUMBER_OF_LINES
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
expected = int(sys.argv[2])
# a `#print axioms` answer may be wrapped over several lines: join continuation lines
text = re.sub(r"\n\s+", " ", text)
n = bad = 0
for line in text.split("\n"):
    m = re.search(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if m:
        n += 1
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        if not axioms <= ALLOWED:
            bad += 1
            print("NON-STANDARD AXIOMS:", m.group(1), sorted(axioms - ALLOWED))
    elif "does not depend on any axioms" in line:
        n += 1
for word in ("sorryAx", "ofReduceBool", "trustCompiler"):
    if word in text:
        bad += 1
        print("found `%s` in the audit output" % word)
print("axiom lines: %d (expected %d); lines with non-standard axioms: %d" % (n, expected, bad))
sys.exit(0 if (bad == 0 and n == expected) else 1)
