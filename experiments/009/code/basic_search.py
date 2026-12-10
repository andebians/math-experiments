#!/usr/bin/env python3
"""Search for basic S-prime graphs (= minimal rigid graphs, KLP 2002) and for
rigid graphs of level >= 6 among biconnected triangle-free graphs
(experiment 009).

Input: graph6 lines, e.g. `geng -Ct n [res/mod]`.  Every basic S-prime graph
other than K3 is triangle-free (K3 would be a proper S-prime subgraph) and
biconnected (graphs with a cut vertex are S-composite, KLP 2002).

Per rigid graph:
  * basic  <=> edge-minimal rigid and no known basic graph on fewer vertices
               as a subgraph (list: K23, F7, A5, H?B@`zI, H?`FBqs, plus the graphs in the
               file argv[2], lines '<g6> <level>', e.g. basic graphs on 10
               vertices when n = 11);
  * level  : basic graphs always go through the prover (kmax 7).  Other rigid
             graphs first try a gluing certificate (K23 pieces -> level <= 4;
             plus copies of the known basic graphs, all of level <= 5 ->
             level <= 5); only uncertified graphs go to the prover.
Output lines: R <g6> <n> <m> <basic 0/1> <level or Z4/Z5>, then a summary."""
import sys, time
from collections import Counter
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import networkx as nx
from networkx.algorithms import isomorphism
from rook import parse_graph6, rook_embedding, glue_closure, K23_pieces, edge_minimal_rigid
from level_prover import Prover

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
known = ['DFw', 'F?o~_', 'H?AFCp{', 'H?B@`zI', 'H?`FBqs']
lev = {g6: 5 for g6 in known}            # K23 has level 4, the others 5
lev['DFw'] = 4
if len(sys.argv) > 2:                    # file lines: '<g6> <prover level>'
    for l in open(sys.argv[2]):
        if l.strip():
            g6, lv = l.split()[:2]
            known.append(g6)
            lev[g6] = int(lv)
KNOWN = []
for g6 in known:
    n0, e0 = parse_graph6(g6)
    KNOWN.append((g6, n0, nx.Graph(e0)))
# pieces for the level-5 certificate: known basic graphs of level <= 5 (K23 is used separately)
LEVEL5 = [H for g6, n0, H in KNOWN if g6 != 'DFw' and lev[g6] <= 5]

def copies(G, H):
    out = set()
    for mp in isomorphism.GraphMatcher(G, H).subgraph_monomorphisms_iter():
        inv = {v: k for k, v in mp.items()}
        es = frozenset((min(inv[a], inv[b]), max(inv[a], inv[b])) for a, b in H.edges())
        out.add((frozenset(inv.values()), es))
    return [(set(v), set(e)) for v, e in out]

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
    cnt["rigid"] += 1
    G = nx.Graph(edges)
    basic = edge_minimal_rigid(n, edges) and not any(
        n0 < n and isomorphism.GraphMatcher(G, H).subgraph_is_monomorphic() for g, n0, H in KNOWN)
    tag = None
    if not basic:
        k23 = K23_pieces(n, edges)
        if glue_closure(n, edges, k23, vertex_rule=True):
            tag = "Z4"
        else:
            pcs = k23 + [p for H in LEVEL5 if H.number_of_nodes() < n for p in copies(G, H)]
            if glue_closure(n, edges, pcs, vertex_rule=True):
                tag = "Z5"
    if tag is None:
        try:
            tag = str(Prover(n, edges, node_limit=3_000_000).level(kmax))
        except RuntimeError:
            tag = "?"
    cnt[("basic" if basic else "other", tag)] += 1
    print(f"R {g6} {n} {len(edges)} {int(basic)} {tag}", flush=True)
print("summary:", dict(sorted(cnt.items(), key=str)), f"time {time.time()-t0:.1f}s", flush=True)
