#!/usr/bin/env python3
"""Independent brute-force check of the A_5 encoding (exp. 009).
Re-implements family F from its definition in NOTE_An.md (not from
a5_encoding.py), on the vertex numbering of an_family_lib.A(5):
a=0, x1..x5 = 1..5, y2=6, y3=7, y4=8.
1. structure: at a generic point every edge difference is +-2^k * w_i
   (k in {-1,0,1}) and the pentagon a x2 y2 y3 x3 carries (w1,...,w5);
2. every integer vector v with |v_i| <= R, sum 0 and no vanishing proper
   subsum has a (permutation, completion) with 9 distinct vertex values,
   except exactly the vectors c * sigma(1,1,1,1,-4)."""
import sys, random
from fractions import Fraction as Fr
from itertools import permutations, combinations, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from an_family_lib import A

R = int(sys.argv[1]) if len(sys.argv) > 1 else 10
n, E = A(5)
assert n == 9 and len(E) == 12

def family(w):              # w = (w1..w5) with sum 0; values may be Fractions
    w1, w2, w3, w4, w5 = w
    base = {0: 0 * w1, 2: w1, 1: w2, 6: w1 + w2, 7: -(w4 + w5), 3: -w5}
    for name, x5 in (('A2', w5), ('A-1', -2 * w5), ('A1/2', -w5 / 2)):
        x = dict(base); x[4] = -w4; x[5] = x5; x[8] = -w4 + x5
        yield name, x
    x = dict(base); x[4] = -2 * w4; x[5] = w4; x[8] = -w4
    yield 'D', x

random.seed(20261210)
for trial in range(5):
    g = [Fr(random.randint(1, 10**9), random.randint(1, 10**9)) * random.choice((1, -1)) for _ in range(4)]
    g.append(-sum(g))
    for name, x in family(g):
        for p, q in E:
            d = x[q] - x[p]
            assert any(d == s * wi for wi in g for s in (1, -1, 2, -2, Fr(1, 2), Fr(-1, 2))), (name, p, q)
        assert [x[2] - x[0], x[6] - x[2], x[7] - x[6], x[3] - x[7], x[0] - x[3]] == g
print("structure: every edge difference is +-2^k * w_i with k in {-1,0,1}; pentagon a x2 y2 y3 x3 carries (w1..w5)", flush=True)

def nondeg(v):
    return all(sum(v[i] for i in I) != 0 for r in range(1, 5) for I in combinations(range(5), r))
exc = set()
for c in range(-R, R + 1):
    if c and abs(4 * c) <= R:
        for pos in range(5):
            v = [c] * 5; v[pos] = -4 * c; exc.add(tuple(v))
tested, bad = 0, []
for v4 in product(range(-R, R + 1), repeat=4):
    v5 = -sum(v4)
    v = v4 + (v5,)
    if abs(v5) > R or 0 in v or not nondeg(v):
        continue
    tested += 1
    ok = False
    for perm in permutations(range(5)):
        w = [2 * v[i] for i in perm]          # factor 2 keeps w5/2 integral
        if any(len(set(x.values())) == 9 for _, x in family(w)):
            ok = True; break
    if not ok:
        bad.append(v)
print(f"R={R}: {tested} non-degenerate integer vectors; family F fails on {len(bad)}; "
      f"failures == c*sigma(1,1,1,1,-4) with |4c| <= R: {set(bad) == exc} ({len(exc)} such vectors)", flush=True)
