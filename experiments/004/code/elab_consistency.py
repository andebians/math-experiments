#!/usr/bin/env python3
"""Consistency check of the combinatorial criteria of elab_search.py against the brute-force program
agroup_search.py (which builds the groups and compares exact canonical forms of all Gamma_t):
for m0 = 0 and fixed n the numbers of ~5 classes must agree with the lines of logs/agroup2_3_5_2_2_2.log."""
import sys, runpy, io, contextlib
from collections import defaultdict
for p, k, n in [(3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 3, 4), (3, 3, 5)]:
    sys.argv = ['elab_search.py', str(p), str(k), '0']
    with contextlib.redirect_stdout(io.StringIO()):
        ns = runpy.run_path('elab_search.py')
    PTS, invariants, venn_key, exact_iso = ns['PTS'], ns['invariants'], ns['venn_key'], ns['exact_iso']
    def comps(total_, slots):
        if slots == 1:
            yield (total_,); return
        for x in range(total_ + 1):
            for r in comps(total_ - x, slots - 1):
                yield (x,) + r
    cl = defaultdict(list); cnt = 0
    for vec in comps(n, len(PTS)):
        m = dict(zip(PTS, vec)); I5, venn = invariants(0, m); key2, col = venn_key(venn)
        cl[I5].append((key2, venn, col)); cnt += 1
    n2 = 0
    for I5, lst in cl.items():
        reps = []
        for it in lst:
            if not any(r[0] == it[0] and exact_iso(r[1], r[2], it[1], it[2]) for r in reps):
                reps.append(it)
        n2 += len(reps)
    print(f"p={p} k={k} n={n} m0=0: {cnt} labelled configurations, {len(cl)} ~5 classes, {n2} ~2 classes", flush=True)
