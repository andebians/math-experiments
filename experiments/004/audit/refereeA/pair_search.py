#!/usr/bin/env python3
"""Referee A -- constructive test for G ~2 H (own code): search for a bijection f with f(x^k) = f(x)^k
for all k by backtracking over generators of cyclic subgroups (largest orders first), candidates
restricted to equal stable colours of the joint power structure.  A bijection that is found is
verified independently afterwards, so a positive answer is a proof; a negative answer is a proof
only if the search was exhaustive (it is exhaustive unless the node limit is hit)."""
import sys
from collections import defaultdict
from count5 import read
sys.setrecursionlimit(100000)

def stable_colours(g, h):
    n = g['N']
    pw = g['pw'] + [[a + n for a in p] for p in h['pw']]
    N = 2 * n
    roots = defaultdict(list)
    for y in range(N):
        for k, x in enumerate(pw[y]): roots[x].append((y, k))
    col = [len(p) for p in pw]; ncol = len(set(col))
    while True:
        intern = {}; new = [0] * N
        for x in range(N):
            key = (col[x], tuple(col[y] for y in pw[x]), tuple(sorted((col[y], k) for y, k in roots[x])))
            v = intern.get(key)
            if v is None: v = len(intern); intern[key] = v
            new[x] = v
        col = new
        if len(intern) == ncol: break
        ncol = len(intern)
    return col[:n], col[n:]

def search(g, h, limit=2000000):
    n = g['N']; pg, ph = g['pw'], h['pw']
    cg, ch = stable_colours(g, h)
    bycol = defaultdict(list)
    for y in range(n): bycol[ch[y]].append(y)
    order = sorted(range(n), key=lambda x: -len(pg[x]))
    f = [-1] * n; used = [False] * n
    nodes = [0]
    def rec(pos):
        while pos < n and f[order[pos]] != -1: pos += 1
        if pos == n: return True
        x = order[pos]; px = pg[x]
        for y in bycol[cg[x]]:
            if used[y]: continue
            py = ph[y]
            if len(py) != len(px): continue
            ok = True
            for k in range(len(px)):
                a, b = px[k], py[k]
                if f[a] == -1:
                    if used[b] or cg[a] != ch[b]: ok = False; break
                elif f[a] != b: ok = False; break
            if not ok: continue
            nodes[0] += 1
            if nodes[0] > limit: raise RuntimeError("node limit")
            new = [a for a in px if f[a] == -1]
            for k in range(len(px)):
                if f[px[k]] == -1: f[px[k]] = py[k]; used[py[k]] = True
            if rec(pos + 1): return True
            for a in new: used[f[a]] = False; f[a] = -1
        return False
    try:
        found = rec(0)
    except RuntimeError:
        return None, nodes[0]
    if not found: return False, nodes[0]
    # independent verification
    assert sorted(f) == list(range(n))
    for x in range(n):
        assert len(pg[x]) == len(ph[f[x]])
        for k in range(len(pg[x])): assert f[pg[x][k]] == ph[f[x]][k]
    return True, nodes[0]

if __name__ == '__main__':
    G = {(g['n'], g['i']): g for g in read('pw_288.txt') + read('pw_sec8.txt')}
    for a, b in [((288,607),(288,617)), ((486,177),(486,238)), ((288,610),(288,621)), ((486,105),(486,177)),
                 ((486,103),(486,236)), ((486,165),(486,166)), ((432,95),(432,96))]:
        res, nodes = search(G[a], G[b])
        txt = {True: "power-preserving bijection FOUND and verified => ~2", False: "search exhausted, no bijection => NOT ~2",
               None: "node limit reached, undecided"}[res]
        print(f"{a} vs {b}: {txt} ({nodes} nodes)", flush=True)
