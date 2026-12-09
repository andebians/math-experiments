#!/usr/bin/env python3
"""Mechanical check of the axiom report.

    python3 tools/check_axioms.py REPORT Decode/Height.lean Decode/Sharp.lean Decode/Decoding.lean

REPORT is the output of `lake env lean Decode/Audit.lean`.  The check succeeds iff
  * every theorem declared in the listed sources has a line in the report, and
  * each such line shows a subset of {propext, Classical.choice, Quot.sound}.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
report = open(sys.argv[1], encoding="utf-8").read()
# `#print axioms` output may be wrapped over several lines: normalise whitespace first
flat = re.sub(r"\s+", " ", report)
found = {}
for m in re.finditer(r"'Decode007\.([A-Za-z0-9_']+)' depends on axioms: \[([^\]]*)\]", flat):
    found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
for m in re.finditer(r"'Decode007\.([A-Za-z0-9_']+)' does not depend on any axioms", flat):
    found[m.group(1)] = set()
names = []
for path in sys.argv[2:]:
    for line in open(path, encoding="utf-8"):
        m = re.match(r"theorem\s+([A-Za-z0-9_']+)", line)
        if m:
            names.append(m.group(1))
bad = 0
for n in names:
    if n not in found:
        print("MISSING in report: %s" % n)
        bad += 1
    elif not found[n] <= ALLOWED:
        print("NON-STANDARD axioms for %s: %s" % (n, sorted(found[n] - ALLOWED)))
        bad += 1
if "error" in report.lower():
    print("the report contains an error message")
    bad += 1
print("axiom check: %d theorem(s) in the sources, %d in the report, %s" % (
    len(names), len(found), "all within [propext, Classical.choice, Quot.sound]" if not bad
    else "%d problem(s)" % bad))
sys.exit(1 if bad else 0)
