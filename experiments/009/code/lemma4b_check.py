#!/usr/bin/env python3
"""Check of Lemma 4' (exp. 009) on real realisations: for the basis
C_1..C_{n-1} of A_n (two 4-cycles, n-3 pentagons) and EVERY decomposition of
every basis cycle into minimal vanishing groups, the block hypergraph on the
edges is connected.  Also counts which block patterns occur."""
import sys
from collections import Counter
from itertools import product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Prover
from an_family_lib import A
from realisation_levels import realisations
from basis_bound import basis


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def minimal_decomps(vals):
    """All partitions of the index set into minimal vanishing groups."""
    idx = list(range(len(vals)))
    out = []
    for p in set_partitions(idx):
        ok = True
        for B in p:
            if len(B) < 2 or sum(vals[i] for i in B) != 0:
                ok = False; break
            # minimal: no vanishing proper non-empty subsum
            for mask in range(1, (1 << len(B)) - 1):
                if sum(vals[B[j]] for j in range(len(B)) if mask >> j & 1) == 0:
                    ok = False; break
            if not ok:
                break
        if ok:
            out.append([tuple(B) for B in p])
    return out


def connected(m, blocks):
    parent = list(range(m))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for B in blocks:
        for e in B[1:]:
            parent[find(e)] = find(B[0])
    return len({find(e) for e in range(m)}) == 1


S = [int(p) for p in sys.argv[1].split(",")]
B = int(sys.argv[2])
for k in [int(a) for a in sys.argv[3:]]:
    V, E = A(k)
    P = Prover(V, E)
    cB, ch = basis(P)
    R = realisations(P, S, B)
    bad = 0
    pattern = Counter()
    for x in R:
        d = [x[v] - x[u] for u, v in P.edges]
        per_cycle = []
        for ci in ch:
            cyc = P.cycles[ci]
            vals = [s * d[e] for e, s in cyc]
            decs = minimal_decomps(vals)
            assert decs, "cycle sum does not vanish?"
            per_cycle.append([[tuple(cyc[i][0] for i in Bk) for Bk in dec] for dec in decs])
            pattern[(len(cyc), tuple(sorted(len(Bk) for Bk in decs[0])))] += 1
        for choice in product(*per_cycle):
            if not connected(len(P.edges), [Bk for dec in choice for Bk in dec]):
                bad += 1
    print(f"A_{k}, S={S}, box {B}: {len(R)} realisations, basis lengths {sorted(len(P.cycles[c]) for c in ch)}; "
          f"disconnected block hypergraphs: {bad}; block patterns (cycle length, block sizes): {dict(sorted(pattern.items()))}", flush=True)
