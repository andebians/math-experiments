#!/usr/bin/env python3
"""Structure of the level-5 graphs on 9 vertices that contain no F7 (exp. 009).
Usage: <venv python> -B code/level5_noF7.py  (list fixed from logs/level5_structure.log)"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import networkx as nx
from networkx.algorithms import isomorphism
from rook import parse_graph6, rook_embedding
L = ['H?AFCp{', 'H?ABvI[', 'H?B@`zI', 'H?BDeP{', 'H?BD`zI', 'H?`FAq{', 'H?`FBqs', 'H?`DeH{', 'H?bBF_]', 'H?b@f`M', 'H?aJCts', 'H?qbF_]']
Gs = {g6: nx.Graph(parse_graph6(g6)[1]) for g6 in L}
for g6, G in Gs.items():
    e = list(G.edges())
    minimal = all(rook_embedding(9, [f for f in e if f != g]) is not None or not nx.is_connected(nx.Graph([f for f in e if f != g])) for g in e)
    sub = [h for h, H in Gs.items() if h != g6 and H.number_of_edges() < G.number_of_edges()
           and isomorphism.GraphMatcher(G, H).subgraph_is_monomorphic()]
    c4 = [c for c in nx.simple_cycles(G.to_directed()) if len(c) == 4]
    tri = sum(nx.triangles(G).values()) // 3
    print(g6, "m", G.number_of_edges(), "edge-minimal rigid:", minimal, "| contains smaller list graphs:", sub,
          "| degrees", sorted(d for _, d in G.degree()), "| triangles", tri, "| 4-cycles", len(c4) // 2, "| girth", nx.girth(G))
    print("   edges", sorted(tuple(sorted(x)) for x in G.edges()))
