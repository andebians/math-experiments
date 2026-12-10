#!/usr/bin/env python3
"""Lower-bound check (experiment 009): G?qreW and GCR`sw encode the
general 4-term {2,3}-unit equation.  For every ordered non-degenerate solution
(v1,v2,v3,v4) of v1+v2+v3+v4 = 0 (Bajpai-Bennett Prop. 5.2, all orderings) the
explicit construction of NOTE.md is tested; failures must lie on the predicted
exceptional hyperplanes (then a 3-term equation, Baker)."""
import sys
from fractions import Fraction as Fr
from itertools import permutations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import is_sunit
from k23_literature_check import P4   # 62 primitive solutions (asserted there)

S = [2, 3]
QREW = [(0, 4), (1, 4), (0, 5), (2, 5), (3, 5), (1, 6), (2, 6), (3, 6), (0, 7), (1, 7), (4, 7), (5, 7)]
CRSW = [(0, 3), (1, 4), (0, 5), (1, 5), (2, 5), (2, 6), (3, 6), (4, 6), (0, 7), (3, 7), (4, 7), (5, 7)]

def ok(x, edges):
    return len(set(x.values())) == len(x) and all(is_sunit(x[b] - x[a], S) for a, b in edges)

def qrew(v):            # P: x7=0,x4=1,x1=2,x0=-1,x5=3 ; s+t+u = x1-x5 = -1
    s, t, u = (Fr(a, v[3]) for a in v[:3])
    assert s + t + u == -1
    x = {7: Fr(0), 4: Fr(1), 1: Fr(2), 0: Fr(-1), 5: Fr(3), 2: 3 + s, 3: 3 + t, 6: 3 + s + t}
    exc = s == t or s in (-4, -3, -2, -1) or t in (-4, -3, -2, -1) or u in (1, 2, 3)
    return ok(x, QREW), exc

def crsw(v):            # P = K4 {7:0,3:1,0:2,5:3}; p+q+r = x3-x7 = 1
    p, q, r = (Fr(-a, v[3]) for a in v[:3])
    assert p + q + r == 1
    x = {7: Fr(0), 3: Fr(1), 0: Fr(2), 5: Fr(3), 4: p, 6: p + q, 1: 3 + p, 2: 3 - r}
    vals = {7: 0, 3: 1, 0: 2, 5: 3}
    exc = any(len({p, p + q, 3 + p, 3 - r} | set(map(Fr, vals.values()))) < 8 for _ in [0])
    return ok(x, CRSW), exc

for name, f in (("G?qreW", qrew), ("GCR`sw", crsw)):
    seen, good, bad_pred, bad_unpred, classes_hit = set(), 0, 0, 0, set()
    for ci, z in enumerate(P4):
        for perm in set(permutations(z)):
            key = tuple(Fr(a, perm[3]) for a in perm)
            if key in seen:
                continue
            seen.add(key)
            g, exc = f(perm)
            if g:
                good += 1
                classes_hit.add(ci)
            elif exc:
                bad_pred += 1
            else:
                bad_unpred += 1
    print(f"{name}: ordered classes {len(seen)}; realised {good}; failures on predicted "
          f"hyperplanes {bad_pred}; unexplained failures {bad_unpred}; "
          f"primitive solutions hit by some ordering: {len(classes_hit)}/62")
