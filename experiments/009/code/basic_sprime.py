#!/usr/bin/env python3
"""Basic S-prime graphs (= minimal rigid graphs, KLP 2002) up to 9 vertices
(exp. 009).  (1) every rigid graph on <= 8 vertices contains K3, K23
or F7 (so these are the only basic ones there); (2) basic S-prime graphs on 9
vertices = rigid, edge-minimal, containing none of K3, K23, F7.  Input: the
'L g6 n m level' lines of level_n2..8.log and level_fast_n9.log (the fast
census sends every triangle-free rigid graph to the prover, so all candidates
on 9 vertices appear there)."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import networkx as nx
from networkx.algorithms import isomorphism
from rook import parse_graph6, rook_embedding
K3 = nx.complete_graph(3)
K23 = nx.complete_bipartite_graph(2, 3)
F7 = nx.Graph([(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6)])
def has(G, H):
    return isomorphism.GraphMatcher(G, H).subgraph_is_monomorphic()
bad8, basic9 = [], []
for line in sys.stdin:
    p = line.split()
    if len(p) < 5 or p[0] != "L":
        continue
    n, e = parse_graph6(p[1])
    G = nx.Graph(e)
    if n <= 2:
        continue
    contains = has(G, K3) or has(G, K23) or has(G, F7)
    if n <= 8 and not contains:
        bad8.append(p[1])
    if n == 9 and not contains:
        minimal = all(rook_embedding(n, [f for f in e if f != g]) is not None or
                      not nx.is_connected(nx.Graph([f for f in e if f != g])) for g in e)
        if minimal:
            basic9.append((p[1], len(e), p[4]))
print("rigid graphs on 3..8 vertices without K3, K23, F7:", bad8)
print("basic S-prime graphs on 9 vertices:", len(basic9))
for g6, m, lv in basic9:
    print("  ", g6, "edges", m, "level", lv)
