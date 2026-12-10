#!/usr/bin/env python3
"""K_{2,3}, S = {2,3}: split normalised realisations by whether w = x_a2 is an
S-unit (then everything reduces to u + v = 1) or not (genuine 4-term case).
Box search only; prints, per box, the number of w and the largest exponent
occurring among the terms of the representations of w."""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from sunits import box, is_sunit

def vp(q, p):
    q = Fr(q); n, d = abs(q.numerator), q.denominator; e = 0
    while n % p == 0: n //= p; e += 1
    while d % p == 0: d //= p; e -= 1
    return e

S = [2, 3]
for B in (2, 4, 6, 8, 10):
    U = box(S, B)
    unit_w = nonunit_w = 0
    real_unit = real_nonunit = 0
    maxexp = 0; worst = None
    for t in U:
        w = 1 + t
        if w == 0:
            continue
        reps = [s for s in U if s not in (0, 1, w) and is_sunit(w - s, S)]
        k = len(reps)            # candidates for b2, b3 (b1 = 1 fixed)
        if k < 2:
            continue
        nreal = k * (k - 1)
        if is_sunit(w, S):
            unit_w += 1; real_unit += nreal
        else:
            nonunit_w += 1; real_nonunit += nreal
            for s in reps + [t]:
                for p in S:
                    e = max(abs(vp(s, p)), abs(vp(w - s, p)))
                    if e > maxexp:
                        maxexp = e; worst = (str(w), str(s), str(w - s))
    print(f"box {B}: w in U_S: {unit_w} values, {real_unit} realisations; "
          f"w not in U_S: {nonunit_w} values, {real_nonunit} realisations; "
          f"max |exponent| in non-unit case: {maxexp} at w, s, w-s = {worst}", flush=True)
