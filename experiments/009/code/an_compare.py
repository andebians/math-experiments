#!/usr/bin/env python3
"""Compare the prover's winning derivations for A_4..A_7 (exp. 009).
Cycles of A_n all pass the hub a: Z(i,j) = a-x_i-...-x_j-a (i<j); basis
cycles are Z(i,i+1).  The recorded strategy tree (RecProver) is walked over
all branches; reported: the root move, and for every move the cycle, its
number of frame terms and the largest group size actually branched on."""
import sys
from collections import Counter
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Space
from replay_check import RecProver, step_space, merge
from an_family_lib import A


def label(P, ci, n):
    xs = sorted({v for e, s in P.cycles[ci] for v in P.edges[e] if 1 <= v <= n})
    i, j = xs[0], xs[-1]
    return f"Z({i},{j})" + ("*" if j == i + 1 else "")


def walk(P, n, k):
    stats, sizes, roots = Counter(), Counter(), []
    seen = set()
    def rec(frames, M, depth):
        frames = P.close(frames, M)
        if len(next(F for F in frames if 0 in F)) == len(P.edges):
            return
        key = P.key(frames, M)
        if key in seen:
            return
        seen.add(key)
        pivframe, ci = P.strategy[key]
        frame_of = {e: i for i, F in enumerate(frames) for e in F}
        phi = {}
        for e, s in P.cycles[ci]:
            i = frame_of[e]
            v = phi.get(i); d = P.dvec[e]
            phi[i] = tuple(a + s * b for a, b in zip(v, d)) if v else tuple(s * b for b in d)
        nz = [i for i, v in phi.items() if any(M.reduce(v))]
        piv = next(i for i in nz if frames[i] == set(pivframe))
        lab = label(P, ci, n)
        stats[(lab, len(nz))] += 1
        if depth == 0:
            roots.append((lab, len(nz)))
        others = [i for i in nz if i != piv]
        for r in range(len(others) + 1):
            for sub in combinations(others, r):
                G = (piv,) + sub
                M2 = step_space(P, M, G, nz, phi)
                if M2 is False or P.collides(M2):
                    continue
                sizes[len(G)] += 1
                rec(merge(frames, G), M2, depth + 1)
    rec([{i} for i in range(len(P.edges))], Space(P.dim), 0)
    return roots, stats, sizes, len(seen)


for n in range(4, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 8):
    V, E = A(n)
    P = RecProver(V, E, node_limit=5_000_000)
    P.strategy = {}
    lev = P.level(6)
    roots, stats, sizes, nodes = walk(P, n, lev)
    by_cycle = Counter()
    for (lab, m), c in stats.items():
        by_cycle[lab] += c
    print(f"A_{n}: level {lev}; strategy tree {nodes} states; root move {roots[0][0]} with {roots[0][1]} frame terms; "
          f"group sizes branched on {dict(sorted(sizes.items()))}", flush=True)
    print("   moves (cycle, #frame terms): " + ", ".join(f"{lab}/{m}:{c}" for (lab, m), c in sorted(stats.items(), key=lambda t: (-t[1], t[0]))), flush=True)
