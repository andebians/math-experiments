#!/usr/bin/env python3
"""Mechanical check of the constructions in NOTE.md, Satz 4 (ii) and Satz 5,
for S={p} (p = 2, 3).  Enumerates ALL ordered nondegenerate solutions of
u1+...+uk = 0 (k = 4, 5) with u_i = +-p^e, normalised u1 = 1; completeness of
the enumeration follows from the gap lemma (exponent span <= M_k)."""
from fractions import Fraction as Fr
from itertools import product, combinations, permutations

def is_unit(q, p):
    if q == 0:
        return False
    q = abs(Fr(q))
    for part in (q.numerator, q.denominator):
        while part % p == 0:
            part //= p
        if part != 1:
            return False
    return True

def nondeg(u):
    k = len(u)
    return all(sum(u[i] for i in I) != 0
               for r in range(1, k) for I in combinations(range(k), r))

def M(p, k):
    import math
    return sum(int(math.floor(math.log(j, p) + 1e-12)) for j in range(1, k))

def solutions(p, k):
    span = M(p, k)
    vals = [s * Fr(p) ** e for s in (1, -1) for e in range(-span, span + 1)]
    return [(Fr(1),) + r for r in product(vals, repeat=k - 1)
            if 1 + sum(r) == 0 and nondeg((Fr(1),) + r)]

def k23_from(u, p):
    u1, u2, u3, u4 = u
    for b3 in (u2, -u3):
        x = {"a1": Fr(0), "b1": u1, "a2": u1 + u2, "b2": -u4, "b3": b3}
        edges = [(a, b) for a in ("a1", "a2") for b in ("b1", "b2", "b3")]
        if len(set(x.values())) == 5 and all(is_unit(x[b] - x[a], p) for a, b in edges):
            cyc = (x["b1"] - x["a1"], x["a2"] - x["b1"], x["b2"] - x["a2"], x["a1"] - x["b2"])
            assert cyc == tuple(u)
            return x
    return None

F7 = [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6)]

def f7_from(v, p):
    for iu in range(5):
        rest = [v[i] for i in range(5) if i != iu]
        for perm in permutations(range(4)):
            s0, t0, m_t2, m_s2 = (rest[j] for j in perm)
            s2, t2 = -m_s2, -m_t2
            x = {6: Fr(0), 0: s0, 1: t0, 4: s0 + t0, 2: s2, 3: t2, 5: s2 + t2}
            if len(set(x.values())) == 7 and all(is_unit(x[b] - x[a], p) for a, b in F7):
                assert x[5] - x[4] == v[iu]
                return x
    return None

for p in (2, 3):
    sols4 = solutions(p, 4)
    bad4 = [u for u in sols4 if k23_from(u, p) is None]
    print(f"p={p} k=4: ordered nondegenerate solutions (u1=1): {len(sols4)}; "
          f"not realised as cycle a1b1a2b2 of K23: {len(bad4)}")
    sols5 = solutions(p, 5)
    bad5 = [v for v in sols5 if f7_from(v, p) is None]
    exc = lambda v: sorted(v).count(sorted(v)[0]) == 4 or sorted(v).count(sorted(v)[-1]) == 4
    print(f"p={p} k=5: ordered nondegenerate solutions (u1=1): {len(sols5)}; "
          f"not realised by F7 with both gadgets alternating: {len(bad5)}; "
          f"all of these have four equal entries: {all(exc(v) for v in bad5)}")
    for v in bad5:
        print("   ", [str(t) for t in v])
