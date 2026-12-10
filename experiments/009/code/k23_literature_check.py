#!/usr/bin/env python3
"""Cross-check: K_{2,3} realisations for S = {2,3} computed (i) by box search
|e| <= 10 and (ii) from the complete lists of primitive 3- and 4-term
{2,3}-solutions in Bajpai-Bennett (arXiv 2308.05162, Prop. 5.1, 5.2)."""
import sys
from fractions import Fraction as Fr
from itertools import permutations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import box, is_sunit

P3 = [(2,-1,-1),(3,-1,-2),(4,-1,-3),(9,-1,-8)]
P4 = [(3,-1,-1,-1),(3,1,-2,-2),(4,-1,-1,-2),(4,1,-2,-3),(4,2,-3,-3),(6,-1,-2,-3),(6,-1,-1,-4),
(6,1,-3,-4),(8,-2,-3,-3),(8,-1,-3,-4),(8,-1,-1,-6),(8,1,-3,-6),(9,-2,-3,-4),(9,-1,-4,-4),(9,-1,-2,-6),
(9,1,-4,-6),(9,1,-2,-8),(9,2,-3,-8),(9,3,-4,-8),(12,-1,-3,-8),(12,-1,-2,-9),(12,1,-4,-9),(16,-3,-4,-9),
(16,-1,-6,-9),(16,-1,-3,-12),(16,1,-8,-9),(16,2,-9,-9),(18,-1,-8,-9),(18,-1,-1,-16),(18,1,-3,-16),
(24,1,-9,-16),(27,-3,-8,-16),(27,-2,-9,-16),(27,-1,-8,-18),(27,-1,-2,-24),(27,1,-12,-16),(27,1,-4,-24),
(32,-2,-3,-27),(32,-1,-4,-27),(32,1,-9,-24),(32,1,-6,-27),(32,3,-8,-27),(32,4,-9,-27),(36,-1,-8,-27),
(36,-1,-3,-32),(64,-1,-27,-36),(64,-1,-9,-54),(72,1,-9,-64),(81,-8,-9,-64),(81,-1,-32,-48),
(81,-1,-16,-64),(81,-1,-8,-72),(81,1,-18,-64),(96,1,-16,-81),(128,1,-48,-81),(144,1,-64,-81),
(256,-4,-9,-243),(256,-1,-12,-243),(256,3,-16,-243),(512,1,-27,-486),(512,1,-81,-432),(729,-1,-216,-512)]
S = [2, 3]
assert len(P4) == 62
for z in P3 + P4:
    assert sum(z) == 0 and all(is_sunit(v, S) for v in z)
for z in P4:  # no vanishing subsums
    assert all(sum(v for i, v in enumerate(z) if m >> i & 1) != 0 for m in range(1, 15))

# R(w) from the literature: w = 1 + t; s in R(w) \ {1, t} <-> nondegenerate (1, t, -s, -(w-s))
R = {}
def add(w, s):
    R.setdefault(w, set()).add(s)
for z in P4:
    for i, j, k, l in permutations(range(4)):
        t = Fr(z[j], z[i]); s = Fr(-z[k], z[i])
        w = 1 + t
        add(w, Fr(1)); add(w, t); add(w, s); add(w, w - s)
# w an S-unit: R(w) = w * {u : u, 1-u S-units} (complete by Prop. 5.1)
U1 = set()
for z in P3:
    for i, j, k in permutations(range(3)):
        U1.add(Fr(-z[j], z[i]))           # u with u + v = 1: from z_i + z_j + z_k = 0
for u in list(U1):
    assert is_sunit(u, S) and is_sunit(1 - u, S)
print("solutions of u + v = 1 (from Prop. 5.1):", len(U1))
for u in U1:                              # w with 1 in R(w) and w in U_S: w = 1/u
    w = 1 / u
    for v in U1:
        add(w, w * v)
lit = 0; wl = 0
for w, Rw in R.items():
    if w == 0: continue
    Rw = {s for s in Rw if s not in (0, w) and is_sunit(s, S) and is_sunit(w - s, S)}
    k = len(Rw - {Fr(1)})
    if Fr(1) in Rw and k >= 2:
        wl += 1; lit += k * (k - 1)
print("literature-based: valid w:", wl, " normalised realisations:", lit)

# box search |e| <= 10
U = box(S, 10)
cnt = 0; wb = 0
for t in U:
    w = 1 + t
    if w == 0: continue
    cand = [s for s in U if s not in (0, 1, w) and is_sunit(w - s, S)]
    if len(cand) >= 2:
        wb += 1; cnt += len(cand) * (len(cand) - 1)
print("box |e|<=10: valid w:", wb, " normalised realisations:", cnt)
