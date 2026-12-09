#!/usr/bin/env python3
"""Check the output of `#print axioms` for the statements named on the command line.

    lake env lean .lake/verify_axioms.lean | python3 tools/check_axioms.py NAME...

verify.sh writes .lake/verify_axioms.lean itself (`import BoxFamily`, a one-line module doc, a
line `#print axioms NAME` for each statement, and three `#check` lines) and checks the exit status
of `lake env lean` separately.  No file of the package is read here.  Each NAME must be reported
exactly as often as it is named, as depending on exactly the three axioms propext,
Classical.choice and Quot.sound (in any order); a report about a statement that is not named is a
deviation, and so is an empty list of names.  Reports that Lean wraps over several lines are
joined first; the output is split into lines at line feeds only.  Other lines of the output (those
of the `#check` commands) are ignored.  Prints each deviation and a summary line; exit status 1 if
there is a deviation.

Limits: the check reads what Lean's `#print axioms` prints.  Lean code in the package's own
modules runs during the build with the rights of the user; it could change what that command
prints, or this program itself.  tools/scan_forbidden.py rejects the usual means of the first kind
(macro, syntax, elab and others), but not all of them (#eval and run_meta, for instance).  See the
limits in verify.sh.
"""
import re
import sys

EXPECTED = sorted(["propext", "Classical.choice", "Quot.sound"])
REPORT = re.compile(r"'(.*)' (?:depends on axioms: \[(.*)\]|(does not depend on any axioms))$")

names = sys.argv[1:]
bad = []
if not names:
    bad.append("no statement named")

text = sys.stdin.buffer.read().decode("utf-8", errors="replace")
text = re.sub(r"\n[ \t]+", " ", text)  # join the continuation lines of wrapped reports
reports = {}
for line in text.split("\n"):
    m = REPORT.match(line)
    if m:
        axioms = [] if m.group(3) else [a.strip() for a in m.group(2).split(",") if a.strip()]
        reports.setdefault(m.group(1), []).append(sorted(axioms))

for name in sorted(set(names)):
    got = reports.get(name, [])
    if len(got) != names.count(name):
        bad.append("%s: reported %d time(s), named %d time(s)"
                   % (name, len(got), names.count(name)))
    for axioms in got:
        if axioms != EXPECTED:
            bad.append("%s: depends on [%s]" % (name, ", ".join(axioms)))
for name in sorted(set(reports) - set(names)):
    bad.append("%s: reported, but not named" % name)

for b in bad:
    print("axioms: " + b)
if bad:
    print("axioms: FAILED (%d deviation(s))" % len(bad))
    sys.exit(1)
print("axioms: OK (%d statements, each depending on exactly propext, Classical.choice, Quot.sound)"
      % len(names))
