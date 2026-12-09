#!/usr/bin/env python3
"""Check of the proposition "isomorphic <=> ~2 <=> same orbit of GL(k,2)" for the groups F_p^n : C_2^k in small cases.

For every n <= nmax the program lists the multiplicity functions m (m(0) = multiplicity of the trivial character,
m(chi) for the non-zero chi in F_2^k) with sum n, computes their orbits under GL(k,2) by brute force (canonical form =
minimum over all group elements), and applies the exact test for ~2 of elab_search.py (the criterion of the
proposition on F_p^n : C_2^k, part (ii)) to every pair of orbit representatives with the same m(0).
Expected: no two different orbits are ~2-equivalent.  Functions in the same orbit give isomorphic groups, so they
need not be compared.

usage: elab_iso_check.py p k nmax
"""
import sys, itertools, importlib.util, io, contextlib, os
p, k, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
here = os.path.dirname(os.path.abspath(__file__))
sys.argv = ['elab_search.py', str(p), str(k), '0']   # import the functions of elab_search.py without a search
spec = importlib.util.spec_from_file_location('es', os.path.join(here, 'elab_search.py'))
es = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(es)
PTS = es.PTS

def mats():
    """all invertible k x k matrices over F_2, as tuples of the images of the basis vectors (bit masks)"""
    for rows in itertools.product(range(1, 2 ** k), repeat=k):
        span = {0}
        ok = True
        for r in rows:
            if r in span:
                ok = False
                break
            span |= {x ^ r for x in span}
        if ok:
            yield rows

def apply(rows, v):
    w = 0
    for i in range(k):
        if v >> i & 1:
            w ^= rows[i]
    return w

PERMS = [tuple(apply(rows, v) for v in PTS) for rows in mats()]

def canon(vec):
    d = dict(zip(PTS, vec))
    return min(tuple(d[q] for q in perm) for perm in PERMS)

def comps(total, slots):
    if slots == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for r in comps(total - x, slots - 1):
            yield (x,) + r

bad = 0
norb = 0
npairs = 0
for n in range(1, nmax + 1):
    for m0 in range(0, n + 1):
        orbs = {}
        for vec in comps(n - m0, len(PTS)):
            orbs.setdefault(canon(vec), vec)
        reps = list(orbs.values())
        norb += len(reps)
        data = []
        for vec in reps:
            I5, venn = es.invariants(m0, dict(zip(PTS, vec)))
            key2, col = es.venn_key(venn)
            data.append((vec, venn, col))
        for i in range(len(data)):
            for j in range(i):
                npairs += 1
                if es.exact_iso(data[i][1], data[i][2], data[j][1], data[j][2]):
                    bad += 1
                    print("different orbits that are ~2:", m0, data[i][0], data[j][0])
print(f"p={p} k={k} n<={nmax}: |GL({k},2)| = {len(PERMS)}; {norb} orbits; {npairs} pairs of different orbits with the "
      f"same n and m(0) tested; pairs that are ~2: {bad}")
sys.exit(1 if bad else 0)
