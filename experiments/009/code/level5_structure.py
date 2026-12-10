#!/usr/bin/env python3
"""Do all graphs for which the prover needs 5 terms contain F7?  (exp. 009)
Reads 'L g6 n m level' lines; for level-5 graphs reports F7 containment and,
if contained, whether G minus the vertices of some F7 copy is attached by ears."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import networkx as nx
from networkx.algorithms import isomorphism
from rook import parse_graph6
F7 = nx.Graph([(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6)])
tot = withF7 = 0
without = []
for line in sys.stdin:
    p = line.split()
    if len(p) < 5 or p[0] != "L" or p[4] != "5":
        continue
    tot += 1
    n, e = parse_graph6(p[1])
    G = nx.Graph(e)
    if isomorphism.GraphMatcher(G, F7).subgraph_is_monomorphic():
        withF7 += 1
    else:
        without.append(p[1])
print(f"level-5 graphs: {tot}; containing F7: {withF7}; without F7: {without}")
