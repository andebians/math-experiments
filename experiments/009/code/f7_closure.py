#!/usr/bin/env python3
"""For rigid graphs not explained by triangle classes + rule G2 + K_{2,3}
pieces, test whether adding all copies of F?o~_ (7 vertices, 9 edges) as
rigid pieces explains them.  Reads graph6 lines on stdin."""
import sys
import networkx as nx
from networkx.algorithms import isomorphism
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rook import parse_graph6, glue_closure, K23_pieces, rook_embedding

F7 = nx.Graph([(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6)])

def f7_pieces(n, edges):
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(edges)
    GM = isomorphism.GraphMatcher(G, F7)
    out = set()
    for mapping in GM.subgraph_monomorphisms_iter():   # G-node -> F7-node
        inv = {v: k for k, v in mapping.items()}
        es = frozenset((min(inv[a], inv[b]), max(inv[a], inv[b])) for a, b in F7.edges())
        out.add((frozenset(inv.values()), es))
    return [(set(v), set(e)) for v, e in out]

tot = expl = 0
rest = []
for line in sys.stdin:
    line = line.strip()
    if not line.startswith("U "):
        continue
    g6 = line.split()[1]
    n, edges = parse_graph6(g6)
    assert rook_embedding(n, edges) is None
    tot += 1
    pieces = K23_pieces(n, edges) + f7_pieces(n, edges)
    if glue_closure(n, edges, pieces, vertex_rule=True):
        expl += 1
    else:
        rest.append((g6, n, edges))
print(f"unexplained rigid graphs read: {tot}; explained after adding F?o~_ pieces: {expl}")
for g6, n, edges in rest:
    print("  still unexplained:", g6, n, len(edges), edges)
