#!/usr/bin/env python3
"""Sanity check of the level prover (experiment 009): enumerate
realisations for S={2} in an exponent box (search only) and compute the level
of each realisation from its ACTUAL vanishing pattern (greedy derivation with
the same frame/closure rules as level_prover.py).  Every realisation must have
level <= the proved level."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Prover, Space, from_g6
from sunits import is_sunit

def realisations(P, S, B):
    n, edges = P.n, P.edges
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    u0, v0 = edges[0]
    order = [u0, v0]
    while len(order) < n:
        best = max((w for w in range(n) if w not in order), key=lambda w: len(adj[w] & set(order)))
        order.append(best)
    units = [Fr(1)]
    for p in S:   # all +-prod p^e_p with |e_p| <= B (products included)
        units = [u * Fr(p) ** e for u in units for e in range(-B, B + 1)]
    units = sorted(set(units) | {-u for u in units})
    out = []

    def rec(i, x):
        if i == n:
            out.append(dict(x)); return
        w = order[i]
        nb = [a for a in order[:i] if a in adj[w]]
        a0 = nb[0]
        for s in units:
            val = x[a0] + s
            if val in x.values():
                continue
            if all(is_sunit(val - x[a], S) for a in nb[1:]):
                x[w] = val
                rec(i + 1, x)
                del x[w]
    rec(2, {u0: Fr(0), v0: Fr(1)})
    return out

def actual_level(P, x, kmax=8):
    edges = P.edges
    d = [x[v] - x[u] for u, v in edges]
    xs = [x[v] for v in range(P.n)]
    for k in range(2, kmax + 1):
        frames = [{i} for i in range(len(edges))]
        M = Space(P.dim)
        progress = True
        while progress:
            progress = False
            frames = P.close(frames, M)
            if any(0 in F and len(F) == len(edges) for F in frames):
                return k
            frame_of = {e: i for i, F in enumerate(frames) for e in F}
            for cyc in P.cycles:
                terms, forms = {}, {}
                for e, s in cyc:
                    i = frame_of[e]
                    terms[i] = terms.get(i, 0) + s * d[e]
                    v = forms.get(i)
                    forms[i] = tuple(a + s * b for a, b in zip(v, P.dvec[e])) if v else tuple(s * b for b in P.dvec[e])
                nz = [i for i in terms if terms[i] != 0]
                # zero frame terms are true constraints
                for i in terms:
                    if terms[i] == 0:
                        M2 = M.add(forms[i])
                        if M2 is not None:
                            M = M2; progress = True
                # minimal vanishing groups of size <= k
                for r in range(2, min(k, len(nz)) + 1):
                    for G in combinations(nz, r):
                        if sum(terms[i] for i in G) != 0:
                            continue
                        if any(sum(terms[i] for i in H) == 0 for rr in range(1, r) for H in combinations(G, rr)):
                            continue
                        c = [Fr(0)] * P.dim
                        for i in G:
                            c = [a + b for a, b in zip(c, forms[i])]
                        M2 = M.add(c)
                        if M2 is not None:
                            M = M2
                        merged = set().union(*(frames[i] for i in G))
                        frames = [F for t, F in enumerate(frames) if t not in G] + [merged]
                        progress = True
                        break
                    if progress:
                        break
                if progress:
                    break
    return None

if __name__ == "__main__":
    S = [2]
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for g6 in sys.argv[2:]:
        P = from_g6(g6)
        proved = P.level(6)
        P2 = from_g6(g6)
        R = realisations(P2, S, B)
        levels = [actual_level(P2, x) for x in R]
        hist = {l: levels.count(l) for l in sorted(set(levels), key=str)}
        bad = [l for l in levels if l is None or l > proved]
        print(f"{g6}: proved level {proved}; S={{2}} box {B}: {len(R)} realisations; actual levels {hist}; violations {len(bad)}", flush=True)
