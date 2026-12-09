#!/usr/bin/env python3
"""Explicit bijections F_t : G_m -> H_m with F_t(x^t) = F_t(x)^t, for every t, checked exhaustively.

Coordinates as in family_a.py: (x1, x2, i, j1, j2, e).
  t odd or t = 0 mod 4 :  F(x1,x2;q) = (x1,x2; beta(q)),  beta a fixed bijection Q_G -> Q_H
  t = 2 mod 4          :  F depends on t only through the predicates t*x1 = 0 and t*x2 = 0 in Z_m
"""
import sys
from family_a import make_group, power_table

def beta(q):
    i, j1, j2, e = q
    if e == 0:
        return q
    if i % 2 == 0:                       # type 1
        if j2 == 0:
            return q
        return (2 * j1, i // 2, 1, 1)
    # type 2
    if j2 == 0:
        return (i, (j1 + (i - 1) // 2) % 2, 0, 1)
    return {(1, 0): (1, 0, 1, 1), (1, 1): (3, 1, 1, 1), (3, 0): (1, 1, 1, 1), (3, 1): (3, 0, 1, 1)}[(i, j1)]

Z0 = (2, 0, 0, 0); Z1 = (0, 1, 0, 0)     # z0 = c^2, z1 = k1

def F_even2(x, t, m):
    x1, x2, i, j1, j2, e = x
    if e == 0 and i % 2 == 0:            # q in K: swap z0 <-> z1 above a != 0
        q = (i, j1, j2, 0)
        if (x1, x2) != (0, 0):
            if q == Z0: q = Z1
            elif q == Z1: q = Z0
        return (x1, x2) + q
    if e == 0:                           # type 3
        return x
    if i % 2 == 0:                       # type 1
        if j2 == 0:
            return x
        if (t * x1) % m != 0:
            return x
        return (x2, x1, (i + 1) % 4, j1, 0, 1)
    # type 2
    if j2 == 0:
        return (x1, x2, i, j1, 1, 1)
    if (t * x2) % m != 0:
        return (x1, x2, i, j1, 0, 1)
    return (x2, x1, (i + 1) % 4, j1, 1, 1)

def F(x, t, m):
    if t % 4 == 2:
        return F_even2(x, t, m)
    return x[:2] + beta(x[2:])

def main():
    ms = [int(a) for a in sys.argv[1:]] or [3, 5, 9]
    for m in ms:
        exp = 4 * m
        eG, mulG = make_group(m, 'G'); eH, mulH = make_group(m, 'H')
        pG = power_table(eG, mulG, exp); pH = power_table(eH, mulH, exp)
        iG = {x: n for n, x in enumerate(eG)}; iH = {x: n for n, x in enumerate(eH)}
        ok = True
        for t in range(exp):
            img = [iH[F(x, t, m)] for x in eG]
            if sorted(img) != list(range(len(eH))):
                print(f"m={m} t={t}: not a bijection"); ok = False; continue
            bad = sum(1 for v in range(len(eG)) if img[pG[t][v]] != pH[t][img[v]])
            if bad:
                print(f"m={m} t={t}: {bad} violations"); ok = False
        print(f"m={m}: explicit F_t is a bijection commuting with the t-th power for all t mod {exp}: {ok}")
if __name__ == '__main__':
    main()
