#!/usr/bin/env python3
"""Check the output of `lean SpernerPowers/Audit.lean` against the standard axioms.

Every theorem declared in SpernerPowers/*.lean must be listed in Audit.lean, and each
must have exactly one report naming only propext, Classical.choice and Quot.sound.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

src = ROOT / "SpernerPowers"
names = re.findall(r"^#print axioms (\S+)$", (src / "Audit.lean").read_text(), re.M)
declared = {
    "SpernerPowers." + n
    for f in src.glob("*.lean")
    for n in re.findall(r"^\s*(?:private |protected )?(?:theorem|lemma) (\S+)", f.read_text(), re.M)
}
if len(names) != len(set(names)) or set(names) != declared:
    sys.exit(f"Audit.lean does not match the declared theorems: {sorted(set(names) ^ declared)}")

report = Path(sys.argv[1]).read_text()
for name in names:
    found = re.findall(
        r"^'" + re.escape(name) + r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        report, re.M)
    if len(found) != 1:
        sys.exit(f"missing or duplicate axiom report for {name}")
    used = {a.strip() for a in found[0][1].split(",") if a.strip()}
    if not used <= ALLOWED:
        sys.exit(f"unexpected axioms for {name}: {sorted(used - ALLOWED)}")
print(f"{len(names)} theorems checked: standard axioms only")
