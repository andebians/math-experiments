#!/usr/bin/env python3
"""T3 = J???FAW`b{? (exp. 009): hub 10, arms (p,q,c) = (1,2,7),
(3,4,8), (5,6,9), claw vertex 0 adjacent to the far corners 7, 8, 9.
If all three 4-cycles are parallelograms, the frame scales are s_i, t_i
(rectangle sides) and a_i (claw edges), the only non-trivial cycle relations
are the hexagon equations s_i+t_i+a_i = s_j+t_j+a_j (6 terms each), and a
step with <= 5 terms exists iff some partial sums of two arms coincide (other
than the full sums).  Count realisations (box search) with no such
coincidence: for them every derivation from cycle equations needs a 6-term
step."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import from_g6
from realisation_levels import realisations

S = [int(p) for p in sys.argv[1].split(",")]
B = int(sys.argv[2])
P = from_g6('J???FAW`b{?')
ARMS = [(1, 2, 7), (3, 4, 8), (5, 6, 9)]
HUB, CLAW = 10, 0
R = realisations(P, S, B)
par = hard = 0
example = None
for x in R:
    if not all(x[p] - x[HUB] == x[c] - x[q] for p, q, c in ARMS):
        continue
    par += 1
    vals = [(x[p] - x[HUB], x[c] - x[p], x[CLAW] - x[c]) for p, q, c in ARMS]
    partial = []
    for v in vals:
        partial.append({I: sum(v[i] for i in I) for r in (1, 2, 3) for I in combinations(range(3), r)})
    full = (0, 1, 2)
    bad = any(partial[i][I] == partial[j][J] for i, j in combinations(range(3), 2)
              for I in partial[i] for J in partial[j] if not (I == full and J == full))
    bad = bad or any(v == 0 for P_ in partial for v in P_.values())
    if not bad:
        hard += 1
        if example is None or max(abs(v.numerator) + v.denominator for v in x.values()) < \
                max(abs(v.numerator) + v.denominator for v in example.values()):
            example = dict(x)
print(f"T3, S={S}, box {B}: {len(R)} realisations; all three 4-cycles parallelograms: {par}; "
      f"of these without any partial-sum coincidence (6-term step unavoidable): {hard}")
if example:
    print("example (vertex: value):", {k: str(v) for k, v in sorted(example.items())})
    print("arms (s, t, a):", [tuple(str(example[c2] - example[c1]) for c1, c2 in ((HUB, p), (p, c), (c, CLAW))) for p, q, c in ARMS])
