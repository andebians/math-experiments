#!/usr/bin/env python3
"""Check the `#print axioms` output of BoxFamily/Audit.lean.

    lake env lean BoxFamily/Audit.lean | python3 tools/check_axioms.py BoxFamily/Audit.lean 11

The exit status of `lake env lean` has to be checked separately (verify.sh does so).

Apart from comments, the file may contain only `import` lines, `#print axioms NAME` lines and
`#check @NAME` lines, one command per line, with NAME an ASCII identifier; any other line is a
deviation, and so is a carriage return anywhere in the file.  Comments are removed as Lean's
scanner reads them: nested /- -/ blocks, where an outermost /- also takes the character after it,
and -- up to the end of the line.  The restriction is meant to make the commands read here the
commands that Lean runs, with no other command printing messages.  The number of `#print axioms`
lines must equal the second argument.  Each statement listed must be reported as often as it is
listed, as depending on exactly the three axioms propext, Classical.choice and Quot.sound (in any
order); a report about a statement that is not listed is a deviation.  Reports that Lean wraps
over several lines are joined first; the output is split into lines at line feeds only.  Prints
each deviation and a summary line; exit status 1 if there is a deviation.  Used by verify.sh.

Limits: the check reads what Lean's `#print axioms` prints.  A metaprogram in the package's own
modules that changed what that command prints would not be detected here; tools/scan_forbidden.py
rejects the usual means (macro, syntax, elab and others), but not all of them.  The statements
checked are those listed in BoxFamily/Audit.lean, whose SHA-256 verify.sh prints at its start.
"""
import re
import sys

EXPECTED = sorted(["propext", "Classical.choice", "Quot.sound"])
PART = r"[A-Za-z_][A-Za-z0-9_'!?]*"
NAME = PART + r"(?:\." + PART + r")*"
IMPORT = re.compile(r"import(?:[ \t]+" + NAME + r")+")
PRINT = re.compile(r"#print[ \t]+axioms[ \t]+(" + NAME + r")")
CHECK = re.compile(r"#check[ \t]+@?" + NAME)
REPORT = re.compile(r"'(.*)' (?:depends on axioms: \[(.*)\]|(does not depend on any axioms))$")


def without_comments(src):
    """Remove comments as Lean reads them: nested /- -/ blocks, and -- up to the end of the line.

    Lean skips the character after an outermost /- (or reads /-- and /-! as tokens), so that
    character never opens or closes a comment.  String literals need no treatment: the allowed
    lines contain no quotation marks, so a line with a string literal is a deviation anyway.
    Returns the text and the depth of comment nesting at the end of the file (not 0 if a
    comment is not closed)."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if not depth and src.startswith("/-", i):
            depth = 1
            if i + 2 < n and src[i + 2] == "\n":
                out.append("\n")
            i += 3
        elif src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out), depth


audit, want = sys.argv[1], int(sys.argv[2])
with open(audit, encoding="utf-8", newline="") as fh:
    src = fh.read()
code, depth = without_comments(src)
bad = []
if "\r" in src:
    bad.append("%s: contains a carriage return" % audit)
if depth:
    bad.append("%s: a comment is not closed" % audit)
names = []
for ln, line in enumerate(code.split("\n"), 1):
    line = line.strip(" \t")
    m = PRINT.fullmatch(line)
    if m:
        names.append(m.group(1))
    elif line and not (IMPORT.fullmatch(line) or CHECK.fullmatch(line)):
        bad.append("%s:%d: not an import, #print axioms or #check line: %s" % (audit, ln, line))

text = sys.stdin.buffer.read().decode("utf-8", errors="replace")
text = re.sub(r"\n[ \t]+", " ", text)  # join the continuation lines of wrapped reports
reports = {}
for line in text.split("\n"):
    m = REPORT.match(line)
    if m:
        axioms = [] if m.group(3) else [a.strip() for a in m.group(2).split(",") if a.strip()]
        reports.setdefault(m.group(1), []).append(sorted(axioms))

if len(names) != want:
    bad.append("%s lists %d statement(s), expected %d" % (audit, len(names), want))
for name in sorted(set(names)):
    got = reports.get(name, [])
    if len(got) != names.count(name):
        bad.append("%s: reported %d time(s), listed %d time(s)" % (name, len(got), names.count(name)))
    for axioms in got:
        if axioms != EXPECTED:
            bad.append("%s: depends on [%s]" % (name, ", ".join(axioms)))
for name in sorted(set(reports) - set(names)):
    bad.append("%s: reported, but not listed in %s" % (name, audit))

for b in bad:
    print("axioms: " + b)
if bad:
    print("axioms: FAILED (%d deviation(s))" % len(bad))
    sys.exit(1)
print("axioms: OK (%d statements, each depending on exactly propext, Classical.choice, Quot.sound)"
      % len(names))
