#!/usr/bin/env python3
"""Level census with a fast pre-filter (experiment 009): graphs that
are rigid and explained by triangles + gluing + rule G2 have level <= 3
(certificate from rook.py); only the remaining rigid graphs go to the prover."""
import sys, time
from collections import Counter
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rook import parse_graph6, rook_embedding, glue_closure
from level_prover import Prover

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
limit = int(sys.argv[2]) if len(sys.argv) > 2 else 300000
cnt = Counter()
t0 = time.time()
for line in sys.stdin:
    g6 = line.strip()
    if not g6:
        continue
    n, edges = parse_graph6(g6)
    if rook_embedding(n, edges) is not None:
        cnt["nonrigid"] += 1
        continue
    if glue_closure(n, edges, vertex_rule=True):
        cnt["closure<=3"] += 1
        continue
    P = Prover(n, edges, node_limit=limit)
    try:
        lv = P.level(kmax)
    except RuntimeError:
        lv = "?"
    cnt[lv] += 1
    print(f"L {g6} {n} {len(edges)} {lv}", flush=True)
print("summary:", dict(cnt), f"time {time.time()-t0:.1f}s", flush=True)
