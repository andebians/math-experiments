#!/usr/bin/env python3
"""Static check of the import graph of the package.

The modules of the unconditional part must import, directly and transitively, nothing but Mathlib
and each other; in particular neither the announced statements (`Statements.*`) nor a module of
the conditional part.  Exit status 1 otherwise.  (The counterparts on the compiled declarations are the
`#check_failure` block of CrossDist/AuditUnconditional.lean and step 4 of tools/AxiomAudit.lean.)
"""
import os
import re
import sys

UNCONDITIONAL = ['Basic', 'Multiquadratic', 'SqDistIndep', 'DistanceIdeal', 'Moebius', 'RealCircles', 'MoebiusCount', 'AdaptedCount', 'AdaptedWitness', 'Links', 'Counting', 'CurveCombinatorics', 'SevenAnchors', 'CubicLemma', 'FourFour', 'CircleExample', 'CollinearExample', 'Roadmap', 'Rev10Identities']
CONDITIONAL = ['Instantiate', 'DistanceVariety', 'Reduction', 'Effective', 'SpecialSet']

here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "CrossDist")


def imports(module):
    src = open(os.path.join(here, module + ".lean"), encoding="utf-8").read()
    # imports are the first commands of a file; a module comment may precede them
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = []
    for line in src.split("\n"):
        line = line.strip()
        if line.startswith("import "):
            out += line.split()[1:]
        elif line and not line.startswith("--"):
            break
    return out


bad = 0
for m in UNCONDITIONAL:
    seen, todo = set(), [m]
    while todo:
        cur = todo.pop()
        for imp in imports(cur):
            if imp == "Mathlib":
                continue
            if not imp.startswith("CrossDist."):
                print("%s: imports %s (via %s)" % (m, imp, cur))
                bad += 1
                continue
            name = imp[len("CrossDist."):]
            if name not in UNCONDITIONAL:
                print("%s: imports the module %s (via %s), which is not unconditional" % (m, imp, cur))
                bad += 1
                continue
            if name not in seen:
                seen.add(name)
                todo.append(name)
    print("%-20s imports only Mathlib and: %s" % (m, ", ".join(sorted(seen)) or "-"))
for m in CONDITIONAL:
    print("%-20s (conditional part) imports: %s" % (m, ", ".join(imports(m))))
present = sorted(f[:-5] for f in os.listdir(here) if f.endswith(".lean"))
unlisted = [f for f in present if f not in UNCONDITIONAL + CONDITIONAL + ["Audit", "AuditUnconditional"]]
if unlisted:
    print("modules not classified: %s" % ", ".join(unlisted))
    bad += 1
print("import check: %s" % ("OK" if not bad else "%d problem(s)" % bad))
sys.exit(1 if bad else 0)
