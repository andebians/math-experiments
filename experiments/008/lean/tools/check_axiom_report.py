#!/usr/bin/env python3
"""Check the output of a file of `#print axioms` commands.

usage: check_axiom_report.py OUTPUT [NAME ...]

Every reported declaration must depend on a subset of the three standard axioms, except the
declarations NAME (the upstream placeholders, printed for comparison), which must be reported
and must depend on `sorryAx`.  Any line of the output that is an error, and any use of
`sorryAx` by another declaration, gives exit status 1.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
expected = set(sys.argv[2:])
bad = 0
seen = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S):
    seen[m.group(1)] = {a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    seen[m.group(1)] = set()
if re.search(r"(?m)^.*: error", text):
    print("the output contains an error message")
    bad += 1
for name, axioms in sorted(seen.items()):
    if name in expected:
        if "sorryAx" not in axioms:
            print("%s: expected to depend on sorryAx (comparison line), found %s" % (name, sorted(axioms)))
            bad += 1
    elif not axioms <= ALLOWED:
        print("%s: depends on %s" % (name, sorted(axioms - ALLOWED)))
        bad += 1
for name in sorted(expected - set(seen)):
    print("%s: comparison line missing" % name)
    bad += 1
n = len(seen) - len(expected & set(seen))
print("axiom report: %d declarations of this package, %s; %d comparison lines with sorryAx"
      % (n, "all within [propext, Classical.choice, Quot.sound]" if not bad else "%d PROBLEM(S)" % bad,
         len(expected & set(seen))))
sys.exit(1 if bad or n == 0 else 0)
