#!/usr/bin/env python3
"""Basis length c_B(G) (exp. 009): the least L such that the simple
cycles of length <= L span the cycle space over Q (= min over cycle bases of
the longest basis cycle).  By Lemma 4' (basis version of the block-chain lemma,
see NOTE_An.md) every rigid G is effectively enumerable from non-degenerate
solutions of u_1 + ... + u_m = 0 with m <= c_B(G).
usage: basis_bound.py [census logs with lines 'L g6 n m level' ...]"""
import sys
from fractions import Fraction
from collections import Counter
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Prover, from_g6
from an_family_lib import A


def basis(P):
    """Greedy minimum cycle basis by length (cycle-space matroid over Q):
    returns (c_B, list of cycle indices)."""
    m, n = len(P.edges), P.n
    target = m - n + 1
    rows, piv, chosen = [], [], []
    for ci, cyc in enumerate(P.cycles):            # P.cycles is sorted by length
        v = [Fraction(0)] * m
        for e, s in cyc:
            v[e] += s
        for r, p in zip(rows, piv):                # reduce against current basis
            if v[p]:
                f = v[p] / r[p]
                v = [a - f * b for a, b in zip(v, r)]
        nzp = next((i for i, a in enumerate(v) if a), None)
        if nzp is None:
            continue
        rows.append(v); piv.append(nzp); chosen.append(ci)
        if len(rows) == target:
            return len(cyc), chosen
    return (0 if target == 0 else None), chosen


if __name__ == "__main__":
    for k in range(3, 13):
        V, E = A(k)
        P = Prover(V, E)
        cB, ch = basis(P)
        print(f"A_{k}: {V} vertices, {len(E)} edges, {len(P.cycles)} simple cycles, c_B = {cB}, "
              f"basis cycle lengths {sorted(len(P.cycles[c]) for c in ch)}", flush=True)
    for path in sys.argv[1:]:
        cnt = Counter()
        worse = []
        for line in open(path):
            f = line.split()
            if not f or f[0] != 'L':
                continue
            g6, lev = f[1], f[4]
            cB, _ = basis(from_g6(g6))
            cnt[(lev, cB)] += 1
            if lev.isdigit() and cB < int(lev):
                worse.append(g6)
        print(f"{path}: (prover level, c_B) -> count: {dict(sorted(cnt.items(), key=str))}; "
              f"graphs with c_B < prover level: {len(worse)} {worse[:5]}", flush=True)
