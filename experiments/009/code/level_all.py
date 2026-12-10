#!/usr/bin/env python3
"""Run the level prover on graph6 input (all connected graphs of one order),
print per-graph levels of rigid graphs and a summary.  Experiment 009."""
import sys, time
from collections import Counter
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import from_g6

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
cnt = Counter()
high = []
t0 = time.time()
for line in sys.stdin:
    g6 = line.strip()
    if not g6:
        continue
    P = from_g6(g6)
    try:
        lv = P.level(kmax)
    except RuntimeError as exc:
        lv = "?"
    if lv is None:
        cnt["nonrigid"] += 1
        continue
    cnt[lv] += 1
    print(f"L {g6} {P.n} {len(P.edges)} {lv}", flush=True)
    if lv == "?" or not isinstance(lv, int) or lv >= 5:
        high.append((g6, len(P.edges), lv))
print("summary:", dict(cnt), f"time {time.time()-t0:.1f}s")
for g6, m, lv in high:
    print("  high:", g6, m, lv)
