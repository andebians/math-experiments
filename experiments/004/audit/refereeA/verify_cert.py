#!/usr/bin/env python3
"""Referee A -- independent re-verification of the minimality certificate (data files in
../../minimality/cert are read as untrusted DATA; none of the note's programs is used).
Power tables come from my own export (export_pw.g), Gamma_t canonical forms from count5.py (mine).
Checks: (1) the certificate's groups are exactly the 1987 groups of the 438 classes that I computed;
(2) every BIJ line is a bijection f with ord f(x) = ord x and f(x^k) = f(x)^k for all k (hence for all t);
(3) representatives of different blocks of the same order-multiset class have different
    Gamma_t-signatures (so they are not ~5-equivalent)."""
import os, sys
from collections import defaultdict
from count5 import read, signature

CERT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'minimality', 'cert')
groups = {(g['n'], g['i']): g for g in read('pw_min.txt')}
myclass = defaultdict(set)
for (n, i), g in groups.items(): myclass[(n, g['c'])].add(i)
mine = {n: sorted(sorted(v) for (nn, c), v in myclass.items() if nn == n) for n in {k[0] for k in groups}}

nb = nrep = neq = 0
allok = True
seen = set()
blocks_by_class = []
for n in sorted(mine):
    lines = [l.split() for l in open(os.path.join(CERT, f'o{n}.txt')) if l.strip() and not l.startswith('#')]
    classes = []; cur = None
    for tok in lines:
        if tok[0] == 'CLASS': cur = []; classes.append(cur)
        elif tok[0] == 'REP': cur.append([int(tok[1])]); nrep += 1
        elif tok[0] == 'BIJ':
            a, b = int(tok[1]), int(tok[2]); assert tok[3] == ':'
            f = [int(t) - 1 for t in tok[4:]]
            blk = next(B for B in cur if B[0] == b)      # must be attached to a representative of this class
            blk.append(a)
            G, R = groups[(n, a)], groups[(n, b)]
            ok = len(f) == n and sorted(f) == list(range(n))
            if ok:
                pg, pr = G['pw'], R['pw']
                for x in range(n):
                    px = pg[x]; py = pr[f[x]]
                    if len(px) != len(py): ok = False; break
                    for k in range(len(px)):
                        neq += 1
                        if f[px[k]] != py[k]: ok = False; break
                    if not ok: break
            nb += 1
            if not ok:
                allok = False; print(f"BIJECTION FAILS: ({n},{a}) -> ({n},{b})")
    got = sorted(sorted(i for B in c for i in B) for c in classes)
    if got != mine[n]:
        allok = False; print(f"order {n}: the certificate's classes differ from mine")
    for c in classes:
        ids = [i for B in c for i in B]
        assert len(ids) == len(set(ids))
        seen.update((n, i) for i in ids)
        blocks_by_class.append((n, c))
print(f"bijections in the certificate: {nb}; representatives (blocks): {nrep}; equalities f(x^k)=f(x)^k checked: {neq}")
print("groups covered:", len(seen), "of", len(groups), "; all bijections valid and classes as recomputed:", allok)
# (3) separation of the representatives by my own Gamma_t signatures
sig = {}
npairs = 0; nunsep = 0
for n, c in blocks_by_class:
    reps = [B[0] for B in c]
    for r in reps:
        if (n, r) not in sig: sig[(n, r)] = signature(groups[(n, r)])
    for a in range(len(reps)):
        for b in range(a + 1, len(reps)):
            npairs += 1
            if sig[(n, reps[a])] == sig[(n, reps[b])]:
                nunsep += 1; print(f"NOT SEPARATED: ({n},{reps[a]}) ({n},{reps[b]})")
print(f"pairs of representatives in a common class: {npairs}; not separated by any Gamma_t: {nunsep}")
print("MINIMALITY CERTIFICATE INDEPENDENTLY CONFIRMED" if allok and nunsep == 0 and len(seen) == len(groups) else "PROBLEM")
