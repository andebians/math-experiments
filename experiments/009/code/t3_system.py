#!/usr/bin/env python3
"""T3 = J???FAW`b{? (exp. 009).  Realisations in which all three
4-cycles are parallelograms correspond to (X; three triples (s_i, t_i, a_i)
of S-units with s_i + t_i + a_i = X); vertex values hub 0, p_i = s_i,
q_i = t_i, c_i = s_i + t_i, claw X must be 11 distinct numbers.  Such a
realisation forces a 6-term step in every derivation from (simple) cycle
equations iff no partial sum of one arm equals a partial sum of another arm
(except full = full).  Search: units = +-prod p^e, |e| <= B (mode 'box') or
S-smooth integers up to N in absolute value (mode 'int'); arms are checked
pairwise first (pruning), then the third arm."""
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from collections import defaultdict

S = [int(p) for p in sys.argv[1].split(",")]
mode, lim = sys.argv[2], int(sys.argv[3])
if mode == "box":
    units = [Fr(1)]
    for p in S:
        units = [u * Fr(p) ** e for u in units for e in range(-lim, lim + 1)]
else:
    def smooth(k):
        for p in S:
            while k % p == 0:
                k //= p
        return k == 1
    units = [Fr(k) for k in range(1, lim + 1) if smooth(k)]
units = sorted(set(units) | {-u for u in units})
byX = defaultdict(list)
for s, t in product(units, repeat=2):
    if s >= t:
        continue
    for a in units:
        X = s + t + a
        if X != 0:
            byX[X].append((s, t, a))
FULL = (0, 1, 2)
SUBS = [I for r in (1, 2, 3) for I in combinations(range(3), r)]
def psums(v):
    return {I: sum(v[i] for i in I) for I in SUBS}
def compatible(A, B, PA, PB, X):
    vals = {Fr(0), X, A[0], A[1], A[0] + A[1], B[0], B[1], B[0] + B[1]}
    if len(vals) != 8:
        return False
    return not any(PA[I] == PB[J] for I in SUBS for J in SUBS if not (I == FULL and J == FULL))
hard, examples, nX = 0, [], 0
for X, reps in byX.items():
    if len(reps) < 3:
        continue
    nX += 1
    P = [psums(r) for r in reps]
    m = len(reps)
    ok = [[False] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            ok[i][j] = ok[j][i] = compatible(reps[i], reps[j], P[i], P[j], X)
    for i in range(m):
        for j in range(i + 1, m):
            if not ok[i][j]:
                continue
            for k in range(j + 1, m):
                if ok[i][k] and ok[j][k]:
                    vals = {Fr(0), X} | {v for r in (reps[i], reps[j], reps[k]) for v in (r[0], r[1], r[0] + r[1])}
                    if len(vals) == 11:
                        hard += 1
                        if len(examples) < 4:
                            examples.append((X, (reps[i], reps[j], reps[k])))
print(f"S={S}, {mode} {lim}: {len(units)} units; X with >= 3 representations: {nX}; "
      f"T3 configurations forcing a 6-term step: {hard}", flush=True)
for X, arms in examples:
    print("  X =", X, "arms (s,t,a):", [tuple(str(v) for v in arm) for arm in arms], flush=True)
