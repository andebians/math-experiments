#!/usr/bin/env python3
"""For each separating pair (G, H) of order at most 500 (all of them satisfy Gamma_t(G) ~ Gamma_t(H) for every single t),
look for two exponents t1 < t2 such that no bijection G -> H commutes with both x -> x^t1 and x -> x^t2.
Method: colour refinement of the structure (G ; x -> x^t1, x -> x^t2) on the disjoint union of G and H; if the stable
colourings give different colour histograms on G and on H, no such bijection exists (a common bijection would map the
stable colouring of G onto that of H).  Equal histograms prove nothing and are reported as 'not separated by refinement'.
usage: two_exponents.py powers.txt      (powers.txt from two_exponents_export.g)
"""
import sys
from collections import Counter

def read(path):
    groups = {}
    cur = None
    with open(path) as fh:
        for line in fh:
            tok = line.split()
            if not tok:
                continue
            if tok[0] == 'G':
                cur = (int(tok[1]), int(tok[2])); groups[cur] = {'exp': int(tok[3]), 'pow': []}
            else:
                groups[cur]['pow'].append([int(v) - 1 for v in tok])
    for key, g in groups.items():
        assert len(g['pow']) == g['exp'] and all(len(r) == key[0] for r in g['pow'])
    return groups

def refine(maps_G, maps_H, n):
    """maps_*: list of functions (lists) on range(n). Returns (hist_G, hist_H) of the stable colouring of the union."""
    N = 2 * n
    fs = []
    for fG, fH in zip(maps_G, maps_H):
        fs.append(fG + [n + v for v in fH])
    pre = []
    for f in fs:
        p = [[] for _ in range(N)]
        for x, y in enumerate(f):
            p[y].append(x)
        pre.append(p)
    col = [0] * N
    ncol = 1
    while True:
        sig = []
        for x in range(N):
            s = [col[x]]
            for f, p in zip(fs, pre):
                s.append(col[f[x]])
                s.append(tuple(sorted(Counter(col[y] for y in p[x]).items())))
            sig.append(tuple(s))
        names = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [names[s] for s in sig]
        if len(names) == ncol:
            col = new
            break
        col, ncol = new, len(names)
    return Counter(col[:n]), Counter(col[n:])

def main():
    groups = read(sys.argv[1])
    pairs = [((288, 610), (288, 621)), ((432, 95), (432, 96)), ((486, 165), (486, 166)), ((486, 103), (486, 236)),
             ((486, 105), (486, 177)), ((486, 105), (486, 238)), ((486, 177), (486, 238))]
    for a, b in pairs:
        A, B = groups[a], groups[b]
        e, n = A['exp'], a[0]
        assert e == B['exp']
        single = [t for t in range(e) if refine([A['pow'][t]], [B['pow'][t]], n)[0] != refine([A['pow'][t]], [B['pow'][t]], n)[1]]
        found = []
        for t1 in range(e):
            for t2 in range(t1 + 1, e):
                hG, hH = refine([A['pow'][t1], A['pow'][t2]], [B['pow'][t1], B['pow'][t2]], n)
                if hG != hH:
                    found.append((t1, t2))
        allh = refine(A['pow'], B['pow'], n)
        print(f"{a} / {b}: exponent {e}; single exponents separated by refinement: {single}; "
              f"pairs (t1,t2) separated by refinement: {len(found)} of {e*(e-1)//2}"
              + (f", first: {found[:6]}" if found else "")
              + f"; all exponents together separated by refinement: {allh[0] != allh[1]}", flush=True)

if __name__ == '__main__':
    main()
