#!/usr/bin/env python3
"""Referee A -- Section 8 pairs of order 486: an invariant stronger than plain colour refinement.
For every element x: individualise x, run R rounds of colour refinement on the power structure with
GLOBAL structural interning (ids comparable between groups), record the colour histogram.
A power-preserving bijection f maps (G,x) to (H,f(x)), so the multisets {hist(G,x)} must agree."""
import sys
from collections import Counter, defaultdict
from count5 import read

INT = {}
def iid(key):
    v = INT.get(key)
    if v is None:
        v = len(INT); INT[key] = v
    return v

def profile(g, R=4):
    pw = g['pw']; n = g['N']
    roots = defaultdict(list)
    for y in range(n):
        for k, x in enumerate(pw[y]):
            roots[x].append((y, k))
    res = Counter()
    for x0 in range(n):
        col = [iid(('init', len(p), 0)) for p in pw]
        col[x0] = iid(('init', len(pw[x0]), 1))
        for _ in range(R):
            col = [iid((col[x], tuple(col[y] for y in pw[x]), tuple(sorted((col[y], k) for y, k in roots[x]))))
                   for x in range(n)]
        res[tuple(sorted(Counter(col).items()))] += 1
    return res

S = {(g['n'], g['i']): g for g in read('pw_sec8.txt')}
prof = {}
for k in [(486,103),(486,236),(486,105),(486,177),(486,238),(486,165),(486,166),(432,95),(432,96),(288,610),(288,621)]:
    prof[k] = profile(S[k])
    print(k, "distinct individualised profiles:", len(prof[k]), flush=True)
for a, b in [((288,610),(288,621)), ((432,95),(432,96)), ((486,165),(486,166)), ((486,103),(486,236)),
             ((486,105),(486,177)), ((486,105),(486,238)), ((486,177),(486,238))]:
    print(f"  {a} vs {b}: individualisation-refinement profiles equal: {prof[a] == prof[b]}"
          f"  => {'no obstruction found' if prof[a] == prof[b] else 'NOT ~2 (proved)'}")
