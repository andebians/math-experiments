#!/usr/bin/env python3
"""Search for separating pairs among the groups G(m) = F_p^n : C_2^k (p odd), by isomorphism classes.

The action of B = C_2^k on A = F_p^n is given by the multiplicities m(chi) of the characters chi of B
(chi in F_2^k; m(0) is the multiplicity of the trivial character), n = sum of the m(chi).
Facts used (see the note, section on open questions):
  * G(m) and G(m') are isomorphic  <=>  G(m) ~2 G(m')  <=>  m' = m o g for some g in GL(k,2);
  * G(m) ~5 G(m')  <=>  equal multisets {d(b) : b in B} and {r(c) : c in A}, where
        d(b) = dim C_A(b),   r(c) = sum over the b != 1 fixing c of p^(n - d(b)).
So a separating pair inside this family is the same as two multiplicity functions in different GL(k,2)-orbits with the
same pair of multisets ("collision").

The program generates one representative of every GL(k,2)-orbit of multiplicity functions with n <= nmax (level by
level: every function of weight n+1 is obtained from one of weight n by increasing one value) and reports collisions.
Two functions are recognised as equivalent by an exact test (individualisation and refinement on the weighted family
of the sets St(c); a positive answer is verified on the bijection found), not by a canonical form.

usage: elab_orbits.py p k nmax [simple]     ("simple": only m(chi) <= 1 for chi != 0 and m(0) = 0)
"""
import sys
from collections import defaultdict, Counter

p, k, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
SIMPLE = len(sys.argv) > 4 and sys.argv[4] == 'simple'
NP = 2 ** k
PTS = list(range(1, NP))                 # nonzero characters; also used as names of the nonidentity elements b
def dot(a, b): return bin(a & b).count('1') & 1

def gen_subspaces():
    frontier = {frozenset({0})}
    allW = set(frontier)
    while frontier:
        new = set()
        for W in frontier:
            for v in PTS:
                if v not in W:
                    W2 = frozenset(W | {w ^ v for w in W})
                    if W2 not in allW:
                        allW.add(W2); new.add(W2)
        frontier = new
    return allW
SUBSPACES = sorted(gen_subspaces(), key=lambda W: (len(W), sorted(W)))
NSUB = len(SUBSPACES)
IDX = {W: i for i, W in enumerate(SUBSPACES)}
PROPER = [[IDX[U] for U in SUBSPACES if len(U) < len(W) and U < W] for W in SUBSPACES]
NONZERO = [[c for c in W if c] for W in SUBSPACES]
# annihilator of W: the nonidentity b with chi(b) = 1 for all chi in W  (as a sorted tuple of names)
PERP = [tuple(b for b in PTS if all(dot(b, w) == 0 for w in W)) for W in SUBSPACES]
PERPSET = [frozenset(t) for t in PERP]
HYP = {b: [c for c in PTS if dot(b, c) == 0] for b in PTS}      # characters trivial on b

def invariants(vec):
    """vec[0] = m(0), vec[chi] = m(chi).  Returns (I5, venn): I5 = the complete ~5 invariant,
    venn = list of (index of W, N) for the subspaces W with N = #{c : span supp c = W} > 0."""
    n = sum(vec)
    m0 = vec[0]
    d = {b: m0 + sum(vec[c] for c in HYP[b]) for b in PTS}
    exact = [0] * NSUB
    venn = []
    rmult = Counter()
    for i in range(NSUB):
        e = p ** (m0 + sum(vec[c] for c in NONZERO[i])) - sum(exact[j] for j in PROPER[i])
        exact[i] = e
        if e:
            venn.append((i, e))
            rmult[sum(p ** (n - d[b]) for b in PERP[i])] += e
    I5 = (n, tuple(sorted(d.values())), tuple(sorted(rmult.items())))
    return I5, venn

def refine_pair(colA, colB, vennA, vennB):
    ncl = len(set(colA.values()) | set(colB.values()))
    while True:
        tA = [(w, tuple(sorted(colA[x] for x in PERP[i]))) for i, w in vennA]
        tB = [(w, tuple(sorted(colB[x] for x in PERP[i]))) for i, w in vennB]
        accA = {b: [] for b in PTS}; accB = {b: [] for b in PTS}
        for (i, w), t in zip(vennA, tA):
            for b in PERP[i]: accA[b].append(t)
        for (i, w), t in zip(vennB, tB):
            for b in PERP[i]: accB[b].append(t)
        sigA = {b: (colA[b], tuple(sorted(accA[b]))) for b in PTS}
        sigB = {b: (colB[b], tuple(sorted(accB[b]))) for b in PTS}
        names = {sg: j for j, sg in enumerate(sorted(set(sigA.values()) | set(sigB.values())))}
        colA = {b: names[sigA[b]] for b in PTS}
        colB = {b: names[sigB[b]] for b in PTS}
        if len(names) == ncl:
            return colA, colB
        ncl = len(names)

def key2(venn):
    """isomorphism invariant of the weighted set system (colour refinement of one structure)"""
    col = {b: 0 for b in PTS}
    ncl = 1
    while True:
        t = [(w, tuple(sorted(col[x] for x in PERP[i]))) for i, w in venn]
        acc = {b: [] for b in PTS}
        for (i, w), tt in zip(venn, t):
            for b in PERP[i]: acc[b].append(tt)
        sig = {b: (col[b], tuple(sorted(acc[b]))) for b in PTS}
        names = {sg: j for j, sg in enumerate(sorted(set(sig.values())))}
        col = {b: names[sig[b]] for b in PTS}
        if len(names) == ncl:
            break
        ncl = len(names)
    return (tuple(sorted(Counter(col.values()).items())),
            tuple(sorted((w, tuple(sorted(col[x] for x in PERP[i]))) for i, w in venn)))

def equivalent(vennA, vennB):
    """exact: is there a bijection beta of the nonidentity elements with N(T) = N'(beta(T)) for all T?"""
    if len(vennA) != len(vennB) or sorted(w for _, w in vennA) != sorted(w for _, w in vennB):
        return False
    dB = {PERPSET[i]: w for i, w in vennB}
    def rec(colA, colB):
        colA, colB = refine_pair(colA, colB, vennA, vennB)
        if Counter(colA.values()) != Counter(colB.values()):
            return False
        cls = defaultdict(list)
        for b in PTS: cls[colA[b]].append(b)
        target = None
        for c in sorted(cls, key=lambda c: (len(cls[c]), c)):
            if len(cls[c]) > 1:
                target = c; break
        if target is None:
            inv = {c: b for b, c in colB.items()}
            beta = {b: inv[colA[b]] for b in PTS}
            return all(dB.get(frozenset(beta[x] for x in PERP[i])) == w for i, w in vennA)
        b1 = cls[target][0]
        newc = max(colA.values()) + 1
        for b2 in PTS:
            if colB[b2] != target: continue
            cA = dict(colA); cA[b1] = newc
            cB = dict(colB); cB[b2] = newc
            if rec(cA, cB): return True
        return False
    return rec({b: 0 for b in PTS}, {b: 0 for b in PTS})

reps = [tuple([0] * NP)]
total_orbits = 0
collisions = 0
print(f"p={p} k={k} nmax={nmax}{' simple' if SIMPLE else ''}: {NSUB} subspaces", flush=True)
for n in range(1, nmax + 1):
    seen = set()
    buckets = defaultdict(lambda: defaultdict(list))        # I5 -> key2 -> list of (vec, venn)
    for rep in reps:
        for pt in range(NP):
            if SIMPLE and (pt == 0 or rep[pt] >= 1):
                continue
            vec = rep[:pt] + (rep[pt] + 1,) + rep[pt + 1:]
            if vec in seen:
                continue
            seen.add(vec)
            I5, venn = invariants(vec)
            kk = key2(venn)
            lst = buckets[I5][kk]
            for v2, venn2 in lst:
                if equivalent(venn2, venn):
                    break
            else:
                lst.append((vec, venn))
    reps = []
    ncoll = 0
    for I5, sub in buckets.items():
        members = [v for lst in sub.values() for v, _ in lst]
        reps.extend(members)
        if len(members) > 1:
            ncoll += 1
            if collisions + ncoll <= 20:
                print("COLLISION (same ~5 invariant, not isomorphic): n =", n, flush=True)
                for v in members:
                    print("    m(0) =", v[0], " m =", {c: v[c] for c in PTS if v[c]}, flush=True)
    collisions += ncoll
    total_orbits += len(reps)
    print(f"  n={n}: {len(reps)} orbits, {len(buckets)} ~5 classes, collisions: {ncoll}", flush=True)
print(f"p={p} k={k} n<={nmax}{' simple' if SIMPLE else ''}: {total_orbits} orbits in total, collisions: {collisions}", flush=True)
