#!/usr/bin/env python3
"""Check the `#print axioms` output of BoxFamily/Audit.lean.

    lake env lean BoxFamily/Audit.lean | python3 tools/check_axioms.py BoxFamily/Audit.lean

Every statement named in a `#print axioms` line of the given file must be reported exactly once,
as depending on exactly the three axioms propext, Classical.choice and Quot.sound (in any order),
and no other statement may be reported.  Prints each deviation and a summary line; exit status 1
if there is a deviation or if the file names no statement.  Used by verify.sh.
"""
import re
import sys

EXPECTED = ["propext", "Classical.choice", "Quot.sound"]
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))")

with open(sys.argv[1], encoding="utf-8") as fh:
    names = re.findall(r"^#print axioms\s+(\S+)\s*$", fh.read(), re.M)

reports = {}
for line in sys.stdin.read().splitlines():
    m = REPORT.search(line)
    if m:
        axioms = [] if m.group(3) else [a.strip() for a in m.group(2).split(",") if a.strip()]
        reports.setdefault(m.group(1), []).append(axioms)

bad = []
if not names:
    bad.append("no `#print axioms` line in %s" % sys.argv[1])
for name in names:
    got = reports.get(name, [])
    if len(got) != 1:
        bad.append("%s: reported %d times, expected once" % (name, len(got)))
    elif sorted(got[0]) != sorted(EXPECTED):
        bad.append("%s: depends on [%s]" % (name, ", ".join(got[0])))
for name in sorted(set(reports) - set(names)):
    bad.append("%s: reported, but not listed in %s" % (name, sys.argv[1]))

for b in bad:
    print("axioms: " + b)
if bad:
    print("axioms: FAILED (%d deviation(s))" % len(bad))
    sys.exit(1)
print("axioms: OK (%d statements, each depending on exactly %s)"
      % (len(names), ", ".join(EXPECTED)))
