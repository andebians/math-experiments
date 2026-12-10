#!/usr/bin/env python3
"""Term-count lower bound (method-specific, NOTE.md 12.1) for A_n (exp. 009):
find S={2} realisations whose exact level (all derivations, code/
exact_level.py) is 5, i.e. no derivation with steps <= 4 exists."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Prover
from an_family_lib import A
from realisation_levels import realisations
from exact_level import closes

B = int(sys.argv[1])
for n in [int(a) for a in sys.argv[2:]]:
    V, E = A(n)
    R = realisations(Prover(V, E), [2], B)
    R.sort(key=lambda x: max(abs(v.numerator) * v.denominator for v in x.values()))
    found, tested = None, 0
    for x in R:
        tested += 1
        ok4, _ = closes(Prover(V, E), x, 4, node_limit=20_000)
        if not ok4:
            ok5, _ = closes(Prover(V, E), x, 5, node_limit=20_000)
            assert ok5
            found = x
            break
    print(f"A_{n}: {len(R)} S={{2}} realisations (box {B}); tested {tested}; "
          + (f"witness with exact level 5: {({v: str(found[v]) for v in sorted(found)})}" if found else "no witness"), flush=True)
