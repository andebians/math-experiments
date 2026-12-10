#!/usr/bin/env python3
"""Exact level of one realisation (exp. 009), by the definition in
NOTE.md 12.1: search over ALL derivations (all simple cycles, all minimal
vanishing groups of size <= k, in every order), with the prover's own frame
closure (Prover.close) and constraint space.  closes(P, x, k) is True iff
some derivation with all steps <= k ends with every edge in the known frame.
So closes(P, x, 5) == False certifies level(x) >= 6, hence level(G) >= 6."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Space, from_g6
from replay_check import step_space, merge, value


def closes(P, x, k, node_limit=200_000):
    xs = [x[v] - x[0] for v in range(P.n)]
    assert len(set(xs)) == P.n, "not injective"
    memo, nodes = {}, [0]

    def dfs(frames, M):
        frames = P.close(frames, M)
        if len(next(F for F in frames if 0 in F)) == len(P.edges):
            return True
        key = P.key(frames, M)
        if key in memo:
            return memo[key]
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise RuntimeError("node limit")
        memo[key] = False
        frame_of = {e: i for i, F in enumerate(frames) for e in F}
        for cyc in P.cycles:
            phi = {}
            for e, s in cyc:
                i = frame_of[e]
                v = phi.get(i)
                d = P.dvec[e]
                phi[i] = tuple(a + s * b for a, b in zip(v, d)) if v else tuple(s * b for b in d)
            nz = [i for i, v in phi.items() if any(M.reduce(v))]
            t = {i: value(phi[i], xs) for i in nz}
            for r in range(1, min(k, len(nz)) + 1):
                for G in combinations(nz, r):
                    if sum(t[i] for i in G) != 0:
                        continue
                    if r > 1 and any(sum(t[i] for i in H) == 0 for rr in range(1, r) for H in combinations(G, rr)):
                        continue
                    M2 = step_space(P, M, G, nz, phi)
                    assert M2 is not False and not P.collides(M2)
                    if dfs(merge(frames, G), M2):
                        memo[key] = True
                        return True
        return False

    frames = [{i} for i in range(len(P.edges))]
    return dfs(frames, Space(P.dim)), nodes[0]


def exact_level(P, x, kmax=6, node_limit=200_000):
    out = {}
    for k in range(2, kmax + 1):
        ok, nodes = closes(P, x, k, node_limit)
        out[k] = (ok, nodes)
        if ok:
            return k, out
    return None, out
