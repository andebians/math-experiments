#!/usr/bin/env python3
"""Second-round referee: Theorem 1(b) only, for both residues of u modulo 4 exp B (u = exp B and u = 3 exp B, and
their negatives), for a given B (default Z/9).  Uses my own model (model.py) built from the definitions of Section 3.
For each u: w0 = unique element with the largest number r of square roots, S = {w : w^u = w0, r(w) = 4m},
multiset {r(w^2) : w in S}; plus joint colour refinement of (x^2, x^u) on G_B and H_B.
usage: check_b_only.py m_1 [m_2 ...]
"""
import sys, time
from collections import Counter
import model as M
import fg

Bord = [int(a) for a in sys.argv[1:]] or [9]
m = 1
for o in Bord:
    m *= o
from math import lcm
expB = 1
for o in Bord:
    expB = lcm(expB, o)
E = 4 * expB
grp = {}
for v in 'GH':
    t0 = time.time()
    elems, mul, one, aux = M.make_G(v, Bord)
    idx, T = M.table(elems, mul)
    e = idx[one]
    P = M.powers_from_table(T, e, E + 1)
    exp_ok = all(P[E][x] == e for x in range(len(elems)))
    r = Counter(P[2])
    rr = [r[x] for x in range(len(elems))]
    rmax = max(rr)
    tops = [x for x in range(len(elems)) if rr[x] == rmax]
    grp[v] = dict(P=P, r=rr, w0=tops[0], N=len(elems))
    print(f"{v}_B, B = {Bord}: order {len(elems)}; x^{E} = 1 for all x: {exp_ok}; max r = {rmax} "
          f"(8m^2+4m = {8*m*m+4*m}), attained {len(tops)} time(s); {time.time()-t0:.1f}s", flush=True)
for u in [expB, 3 * expB, -expB, -3 * expB]:
    res = {}
    for v in 'GH':
        g = grp[v]
        S = [x for x in range(g['N']) if g['r'][x] == 4 * m and g['P'][u % E][x] == g['w0']]
        res[v] = (len(S), sorted(Counter(g['r'][g['P'][2][x]] for x in S).items()))
    cols, ncol, rounds = fg.refine([[grp['G']['P'][2], grp['G']['P'][u % E]], [grp['H']['P'][2], grp['H']['P'][u % E]]])
    print(f"  u = {u} (u mod {E} = {u % E}): S_G {res['G']}, S_H {res['H']}; different: {res['G'] != res['H']}; "
          f"colour refinement of (x^2, x^u): {ncol} colours, histograms equal: {Counter(cols[0]) == Counter(cols[1])}",
          flush=True)
