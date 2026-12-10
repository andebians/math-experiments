#!/usr/bin/env python3
"""Structure of the five rigid 8-vertex graphs not explained by the closure
(triangles + gluing + G2 + K23 + F7 pieces).  Experiment 009."""
import sys
import networkx as nx
from networkx.algorithms import isomorphism
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rook import parse_graph6, triangle_classes, rook_embedding

REST = ["G?qreW", "GCR`sw", "GCpdjo", "GCZJdg", "GCXmdo"]

def closure_pieces(n, edges):
    classes, _ = triangle_classes(n, edges)
    pieces = []
    for cl in classes:
        vs = set(v for e in cl for v in e)
        pieces.append((vs, set(cl)))
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    changed = True
    while changed:
        changed = False
        for vs, es in pieces:
            for p in range(n):
                if p not in vs and len(adj[p] & vs) >= 2:
                    for q in adj[p] & vs:
                        es.add((min(p, q), max(p, q)))
                    vs.add(p); changed = True
        if changed:
            continue
        for i in range(len(pieces)):
            for j in range(i + 1, len(pieces)):
                if len(pieces[i][0] & pieces[j][0]) >= 2:
                    vs = pieces[i][0] | pieces[j][0]; es = pieces[i][1] | pieces[j][1]
                    pieces = [p for t, p in enumerate(pieces) if t not in (i, j)] + [(vs, es)]
                    changed = True; break
            if changed:
                break
    return pieces

for g6 in REST:
    n, edges = parse_graph6(g6)
    G = nx.Graph(edges)
    assert rook_embedding(n, edges) is None
    tris = [c for c in nx.enumerate_all_cliques(G) if len(c) == 3]
    cycles = [c for c in nx.simple_cycles(G)]
    lens = sorted(len(c) for c in cycles)
    aut = sum(1 for _ in isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    pieces = [p for p in closure_pieces(n, edges) if len(p[0]) >= 3]
    print(f"{g6}: n={n} |E|={len(edges)} cycle rank={len(edges)-n+1} degrees={sorted(d for _, d in G.degree())} |Aut|={aut}")
    print(f"   edges: {edges}")
    print(f"   triangles: {tris}")
    print(f"   closure pieces (>=3 vertices): {[sorted(p[0]) for p in pieces]}")
    print(f"   simple cycles: {len(cycles)}; lengths: {dict((l, lens.count(l)) for l in sorted(set(lens)))}; circumference {max(lens)}, girth {min(lens)}")
    print(f"   4-cycles: {[c for c in cycles if len(c) == 4]}")
