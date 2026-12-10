#!/usr/bin/env python3
"""Independent check of the T3 example (exp. 009): a realisation of
J???FAW`b{? for S = {2,3} in which every derivation from cycle equations
needs a 6-term step.  Checks: injective, all 15 edge differences are
{2,3}-units, the three 4-cycles are parallelograms, and every simple cycle's
signed edge sum has no vanishing proper sub-sum except the forced
parallelogram pairs (so after the 2-term rectangle steps only 6-term groups
remain)."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import is_sunit
from level_prover import from_g6

P = from_g6('J???FAW`b{?')
F = Fr
# hub 10; arms (p,q,c): (1,2,7), (3,4,8), (5,6,9); claw 0; X = -18
x = {10: F(0), 0: F(-18),
     1: F(-36), 2: F(6), 7: F(-30),          # arm 1: s=-36, t=6,   a=12
     3: F(-12), 4: F(-4), 8: F(-16),         # arm 2: s=-12, t=-4,  a=-2
     5: F(-9), 6: F(-9, 2), 9: F(-27, 2)}    # arm 3: s=-9,  t=-9/2, a=-9/2
assert len(set(x.values())) == 11
assert all(is_sunit(x[v] - x[u], [2, 3]) for u, v in P.edges)
for p, q, c in ((1, 2, 7), (3, 4, 8), (5, 6, 9)):
    assert x[p] - x[10] == x[c] - x[q]
# frames after the 2-term rectangle steps: S_i = {10-p, q-c}, T_i = {p-c, 10-q}, A_i = {c-0}
frame = {}
for i, (p, q, c) in enumerate(((1, 2, 7), (3, 4, 8), (5, 6, 9))):
    for e in ((10, p), (q, c)):
        frame[tuple(sorted(e))] = ("S", i)
    for e in ((p, c), (10, q)):
        frame[tuple(sorted(e))] = ("T", i)
    frame[tuple(sorted((c, 0)))] = ("A", i)
eidx = {tuple(sorted(e)): k for k, e in enumerate(P.edges)}
sizes = set()
for cyc in P.cycles:
    terms = {}
    for k, sgn in cyc:
        e = tuple(sorted(P.edges[k]))
        u, v = P.edges[k]
        terms[frame[e]] = terms.get(frame[e], 0) + sgn * (x[v] - x[u])
    nz = {f: t for f, t in terms.items() if t != 0}
    if not nz:
        continue                                   # rectangle: all frame terms cancel
    assert sum(nz.values()) == 0
    small = [G for r in range(1, len(nz)) for G in combinations(nz, r) if sum(nz[f] for f in G) == 0]
    assert not small, (cyc, small)
    sizes.add(len(nz))
print("T3 example verified: injective, 15 {2,3}-unit edges, parallelograms; "
      f"non-trivial cycles after rectangle steps have frame-term counts {sorted(sizes)} and no vanishing proper sub-sum")
