#!/usr/bin/env python3
"""Combinatorial search for separating pairs among G = A : B, A elementary abelian p-group (p odd),
B = C_2^k acting diagonally: A = sum_chi M_chi, dim M_chi = m(chi), chi in B^ = F_2^k.

Criteria used (Proposition "elementary abelian normal subgroup" in the section on open questions of the note):
  ~5  <=>  equal multisets {d(b) : b in B}  and equal multisets {r(c) : c in A},
           d(b) = dim C_A(b) = sum_{chi(b)=1} m(chi),  r(c) = sum_{b in Stab(c), b != 1} p^(n-d(b));
  ~2  <=>  there is a bijection beta : B\\1 -> B'\\1 with  N(T) = N'(beta(T)) for every subset T of B\\1,
           N(T) = #{c in A : Stab(c)\\1 = T}.
The test for ~2 is exact (individualisation and refinement; a positive answer is verified on the bijection found).
usage: elab_search.py p k nmax
"""
import sys, itertools
from collections import defaultdict, Counter

p, k, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
PTS = list(range(1, 2 ** k))                      # nonzero characters = nonzero vectors of F_2^k
def dot(a, b): return bin(a & b).count('1') & 1
ELS = list(range(1, 2 ** k))                      # nonidentity elements b of B
def span(S):
    W = {0}
    for s in S:
        W |= {w ^ s for w in W}
    return frozenset(W)
SUBSPACES = set()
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
PERP = {W: frozenset(b for b in ELS if all(dot(b, w) == 0 for w in W)) for W in SUBSPACES}

def invariants(m0, m):
    """m: dict point -> multiplicity. returns (I5, venn) with venn: dict T(frozenset of b) -> count."""
    n = m0 + sum(m.values())
    d = {b: m0 + sum(m[c] for c in PTS if dot(b, c) == 0) for b in ELS}
    # number of c with span(nontrivial support) = W, by Moebius-free direct recursion:
    # cnt_sub(W) = number of c with support inside W = p^(m0 + sum_{chi in W} m)
    sub = {W: p ** (m0 + sum(m[c] for c in W if c)) for W in SUBSPACES}
    exact = {}
    for W in SUBSPACES:                           # ordered by size, so proper subspaces come first
        exact[W] = sub[W] - sum(exact[U] for U in SUBSPACES if len(U) < len(W) and U < W)
    venn = Counter()
    rmult = Counter()
    for W in SUBSPACES:
        if exact[W]:
            T = PERP[W]
            venn[T] += exact[W]
            rmult[sum(p ** (n - d[b]) for b in T)] += exact[W]
    I5 = (tuple(sorted(d.values())), tuple(sorted(rmult.items())))
    return I5, venn

def venn_key(venn):
    """isomorphism-invariant key of the weighted set system (exact for our purposes: canonical form by brute force
    over orderings would be too slow for k=4, so use an iterated refinement key and then an exact test)."""
    col = {b: 0 for b in ELS}
    for _ in range(4):
        sig = {b: tuple(sorted((cnt, len(T), tuple(sorted(col[x] for x in T))) for T, cnt in venn.items() if b in T)) for b in ELS}
        names = {s: i for i, s in enumerate(sorted(set(sig.values())))}
        col = {b: names[sig[b]] for b in ELS}
    return (tuple(sorted(col.values())), tuple(sorted((cnt, tuple(sorted(col[x] for x in T))) for T, cnt in venn.items()))), col

def refine_pair(colA, colB, setsA, setsB):
    """joint colour refinement of two weighted set systems on ELS (colour names are comparable between the two)."""
    nclasses = len(set(colA.values()) | set(colB.values()))
    while True:
        sigA = {b: (colA[b], tuple(sorted((w, tuple(sorted(colA[x] for x in T))) for T, w in setsA if b in T)))
                for b in ELS}
        sigB = {b: (colB[b], tuple(sorted((w, tuple(sorted(colB[x] for x in T))) for T, w in setsB if b in T)))
                for b in ELS}
        names = {sg: i for i, sg in enumerate(sorted(set(sigA.values()) | set(sigB.values())))}
        colA = {b: names[sigA[b]] for b in ELS}
        colB = {b: names[sigB[b]] for b in ELS}
        if len(names) == nclasses:
            return colA, colB
        nclasses = len(names)

def exact_iso(v1, c1, v2, c2, stats=None):
    """Exact test: is there a bijection beta of ELS with v1[T] = v2[beta(T)] for all T?  Individualisation and
    refinement: complete search, and every positive answer is checked on the bijection found."""
    if len(v1) != len(v2) or sorted(v1.values()) != sorted(v2.values()):
        return False
    setsA = sorted(v1.items(), key=lambda kv: (len(kv[0]), kv[1], sorted(kv[0])))
    setsB = sorted(v2.items(), key=lambda kv: (len(kv[0]), kv[1], sorted(kv[0])))
    def rec(colA, colB):
        colA, colB = refine_pair(colA, colB, setsA, setsB)
        if Counter(colA.values()) != Counter(colB.values()):
            return False
        cls = defaultdict(list)
        for b in ELS:
            cls[colA[b]].append(b)
        target = None
        for c in sorted(cls, key=lambda c: (len(cls[c]), c)):
            if len(cls[c]) > 1:
                target = c
                break
        if target is None:
            inv = {c: b for b, c in colB.items()}
            beta = {b: inv[colA[b]] for b in ELS}
            return all(v2.get(frozenset(beta[x] for x in T)) == w for T, w in setsA)
        b1 = cls[target][0]
        newc = max(colA.values()) + 1
        for b2 in ELS:
            if colB[b2] != target:
                continue
            if stats is not None:
                stats[0] += 1
            cA = dict(colA); cA[b1] = newc
            cB = dict(colB); cB[b2] = newc
            if rec(cA, cB):
                return True
        return False
    return rec({b: 0 for b in ELS}, {b: 0 for b in ELS})

classes = defaultdict(list)
total = 0
for n in range(1, nmax + 1):
    for m0 in range(0, n + 1):
        rest = n - m0
        # multiplicity vectors on the 2^k - 1 points with sum = rest; reduce by a cheap canonical choice (sorted
        # profile) only at the end -- enumerate compositions directly (fine for small k, n)
        def comps(total_, slots):
            if slots == 1:
                yield (total_,); return
            for x in range(total_ + 1):
                for r in comps(total_ - x, slots - 1):
                    yield (x,) + r
        for vec in comps(rest, len(PTS)):
            m = dict(zip(PTS, vec))
            I5, venn = invariants(m0, m)
            key2, col = venn_key(venn)
            classes[(n, I5)].append((key2, m0, vec, venn, col))
            total += 1
sep = 0
for (n, I5), lst in classes.items():
    reps = []
    for item in lst:
        for r in reps:
            if r[0] == item[0] and exact_iso(r[3], r[4], item[3], item[4]):
                break
        else:
            reps.append(item)
    if len(reps) > 1:
        sep += 1
        if sep <= 5:
            print("SEPARATING ~5 class: n =", n)
            for r in reps:
                print("   m0 =", r[1], " m =", r[2])
print(f"p={p} k={k} n<={nmax}: {total} labelled configurations, {len(classes)} ~5 classes, separating classes: {sep}")
