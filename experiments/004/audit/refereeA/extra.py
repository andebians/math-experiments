#!/usr/bin/env python3
"""Referee A -- extra checks against the version of the note of 01:05 (own code; uses my count5.py)."""
import os
from collections import Counter, defaultdict
from count5 import read, signature

def pw_t(g, t):
    return [p[t % len(p)] for p in g['pw']]

def refine_maps(g, h, ts):
    """colour refinement on the disjoint union w.r.t. the maps x -> x^t, t in ts.
    Returns (histograms equal?, number of colours).  Different histograms prove that no bijection
    commutes with all these maps (a common bijection preserves every stable colouring)."""
    n = g['N']
    maps = [pw_t(g, t) + [a + n for a in pw_t(h, t)] for t in ts]
    N = 2 * n
    pre = [defaultdict(list) for _ in ts]
    for j, f in enumerate(maps):
        for x in range(N): pre[j][f[x]].append(x)
    col = [0] * N; ncol = 1
    while True:
        intern = {}; new = [0] * N
        for x in range(N):
            key = (col[x], tuple(col[f[x]] for f in maps),
                   tuple(tuple(sorted(col[y] for y in pre[j].get(x, ()))) for j in range(len(ts))))
            v = intern.get(key)
            if v is None: v = len(intern); intern[key] = v
            new[x] = v
        col = new
        if len(intern) == ncol: break
        ncol = len(intern)
    return Counter(col[:n]) == Counter(col[n:]), ncol

def nclasses(g, t1, t2):
    """classes of the relation N(y) = N(y') on the involutions y, N(y) = {x^t2 : x^t1 = y}"""
    f1, f2 = pw_t(g, t1), pw_t(g, t2)
    invol = [x for x, p in enumerate(g['pw']) if len(p) == 2]
    N = defaultdict(set)
    for x in range(g['N']): N[f1[x]].add(f2[x])
    cl = Counter(frozenset(N[y]) for y in invol)
    return len(invol), sorted(Counter(cl.values()).items())

# (A) positive control quoted after Theorem 5: the order-multiset class of SmallGroup(288,610)
G288 = {g['i']: g for g in read('pw_288.txt')}
sig = defaultdict(list)
for i in sorted(G288): sig[signature(G288[i])].append(i)
print("order-multiset class of (288,610):", sorted(G288), "; classes with equal Gamma_t for all t:", sorted(sig.values()))

# (B) Remark 'two exponents suffice for these pairs' (Section 8)
S = {(g['n'], g['i']): g for g in read('pw_sec8.txt')}
for a, b in [((288,610),(288,621)), ((432,95),(432,96)), ((486,165),(486,166))]:
    eq, nc = refine_maps(S[a], S[b], (2, 3))
    print(f"  {a}/{b}: colour refinement for (x^2, x^3): {nc} colours, histograms equal: {eq}")
for a, b, t1, t2 in [((486,103),(486,236),3,4), ((486,105),(486,177),9,10)]:
    print(f"  {a}: involutions, classes of N(y) for (t1,t2)=({t1},{t2}) as (size, number):", nclasses(S[a], t1, t2),
          f"; {b}:", nclasses(S[b], t1, t2))
    eq, nc = refine_maps(S[a], S[b], (t1, t2))
    print(f"      colour refinement for (x^{t1}, x^{t2}): {nc} colours, histograms equal: {eq}")

# (C) the number '3 555 130 equalities' quoted after Theorem 5: sum of n * exponent over the 683 bijections
groups = {(g['n'], g['i']): g for g in read('pw_min.txt')}
CERT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'minimality', 'cert')
tot = 0; nb = 0
for fn in sorted(os.listdir(CERT)):
    if not (fn.startswith('o') and fn.endswith('.txt')): continue
    n = int(fn[1:-4])
    for line in open(os.path.join(CERT, fn)):
        tok = line.split()
        if tok and tok[0] == 'BIJ':
            nb += 1; tot += n * groups[(n, int(tok[1]))]['e']
print("bijections:", nb, "; sum of |G| * exp(G) over them:", tot)
