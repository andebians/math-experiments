#!/usr/bin/env python3
"""Rook-embedding test for finite connected graphs (experiment 009).

A rook embedding of G is a red/blue colouring of the edges, both colours used,
such that no two distinct vertices are joined both by a red path and by a blue
path.  Equivalently: an injective map V -> Q^2 sending every edge to a
horizontal (red) or vertical (blue) segment.

Claim checked in the note: G has only finitely many S-realisations for every
finite S  <=>  G has no rook embedding.

This script reads graph6 lines (e.g. from `geng -c n`) on stdin and prints, per
vertex count, the numbers of graphs that are
  rigid      : no rook embedding,
  tri        : triangle-connected (G and its triangle graph connected, |V|>=3),
  H          : GHT condition (contains a triangle, H(G) connected),
  closure    : rigid by gluing rigid pieces (triangle classes, single edges,
               optionally K_{2,3}) along >= 2 common vertices,
and lists the rigid graphs that the triangle closure does not explain.
"""
import sys
from itertools import combinations
from collections import defaultdict


def parse_graph6(s):
    s = s.strip()
    data = [ord(c) - 63 for c in s]
    if data[0] <= 62:
        n = data[0]
        bits_data = data[1:]
    else:
        raise ValueError("only n <= 62 supported")
    bits = []
    for d in bits_data:
        for k in range(5, -1, -1):
            bits.append((d >> k) & 1)
    edges = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                edges.append((i, j))
            idx += 1
    return n, edges


class DSU:
    __slots__ = ("p",)

    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        p = self.p
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[ra] = rb
            return True
        return False

    def copy(self):
        d = DSU.__new__(DSU)
        d.p = self.p[:]
        return d


def is_connected(n, edges):
    d = DSU(n)
    for u, v in edges:
        d.union(u, v)
    return len({d.find(x) for x in range(n)}) == 1


def triangle_classes(n, edges):
    """Edge classes of the triangle graph G^triangle (edges in a common
    triangle are adjacent).  Returns list of lists of edges."""
    eidx = {e: i for i, e in enumerate(edges)}
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    d = DSU(len(edges))
    has_tri = False
    for u, v in edges:
        for w in adj[u] & adj[v]:
            if w > v:  # each triangle once: u < v < w
                has_tri = True
                e1 = eidx[(u, v)]
                e2 = eidx[(min(v, w), max(v, w))]
                e3 = eidx[(min(u, w), max(u, w))]
                d.union(e1, e2)
                d.union(e1, e3)
    groups = defaultdict(list)
    for i, e in enumerate(edges):
        groups[d.find(i)].append(e)
    return list(groups.values()), has_tri


def violates(n, red, blue):
    seen = set()
    for x in range(n):
        key = (red.find(x), blue.find(x))
        if key in seen:
            return True
        seen.add(key)
    return False


def rook_embedding(n, edges):
    """Return a colouring dict edge->0/1 of a rook embedding, or None."""
    classes, _ = triangle_classes(n, edges)
    # order classes: large first, then by shared vertices (cheap heuristic)
    classes.sort(key=len, reverse=True)
    k = len(classes)
    if k < 2:
        return None
    colour = [None] * k

    def rec(i, red, blue, used_blue):
        if i == k:
            return used_blue
        for c in ((0, 1) if i > 0 else (0,)):
            r2, b2 = (red.copy(), blue) if c == 0 else (red, blue.copy())
            target = r2 if c == 0 else b2
            for u, v in classes[i]:
                target.union(u, v)
            if violates(n, r2, b2):
                continue
            colour[i] = c
            if rec(i + 1, r2, b2, used_blue or c == 1):
                return True
        return False

    if rec(0, DSU(n), DSU(n), False):
        out = {}
        for cl, c in zip(classes, colour):
            for e in cl:
                out[e] = c
        return out
    return None


def contains_K23(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return any(len(adj[a] & adj[b]) >= 3 for a, b in combinations(range(n), 2))


def K23_pieces(n, edges):
    """Vertex sets of all K_{2,3} subgraphs (not necessarily induced),
    with their 6 edges."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    pieces = []
    for a, b in combinations(range(n), 2):
        common = sorted(adj[a] & adj[b])
        for trip in combinations(common, 3):
            es = set()
            for c in trip:
                es.add((min(a, c), max(a, c)))
                es.add((min(b, c), max(b, c)))
            pieces.append((frozenset((a, b) + trip), es))
    return pieces


def glue_closure(n, edges, extra_pieces=(), vertex_rule=False):
    """Start with rigid pieces (triangle classes with >=1 triangle, single
    edges not in triangles, extra pieces) as (vertexset, edgeset); merge two
    pieces sharing >= 2 vertices.  Return True if one piece ends up with all
    vertices and all edges (then G is rigid by gluing)."""
    classes, _ = triangle_classes(n, edges)
    pieces = []
    for cl in classes:
        vs = set()
        for u, v in cl:
            vs.add(u)
            vs.add(v)
        pieces.append((set(vs), set(cl)))
    for vs, es in extra_pieces:
        pieces.append((set(vs), set(es)))
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    changed = True
    while changed:
        changed = False
        if vertex_rule:
            # rule G2: a vertex with >= 2 neighbours in a rigid piece joins it
            for idx, (vs, es) in enumerate(pieces):
                for p in range(n):
                    if p in vs:
                        continue
                    nb = adj[p] & vs
                    if len(nb) >= 2:
                        vs.add(p)
                        for q in nb:
                            es.add((min(p, q), max(p, q)))
                        changed = True
            if changed:
                continue
        for i in range(len(pieces)):
            for j in range(i + 1, len(pieces)):
                if len(pieces[i][0] & pieces[j][0]) >= 2:
                    vs = pieces[i][0] | pieces[j][0]
                    es = pieces[i][1] | pieces[j][1]
                    pieces = [p for t, p in enumerate(pieces) if t not in (i, j)]
                    pieces.append((vs, es))
                    changed = True
                    break
            if changed:
                break
    return any(len(vs) == n and len(es) == len(edges) for vs, es in pieces)


def H_connected(n, edges):
    """GHT II Cor. 6.3 / Thm 7.2 hypothesis: G contains a triangle and both G
    and H(G) are connected (vertices of H(G): triangle-connected components,
    adjacent if they share >= 2 vertices)."""
    classes, has_tri = triangle_classes(n, edges)
    if not has_tri or not is_connected(n, edges):
        return False
    vsets = []
    for cl in classes:
        vs = set()
        for u, v in cl:
            vs.add(u)
            vs.add(v)
        vsets.append(vs)
    m = len(vsets)
    d = DSU(m)
    for i in range(m):
        for j in range(i + 1, m):
            if len(vsets[i] & vsets[j]) >= 2:
                d.union(i, j)
    return len({d.find(i) for i in range(m)}) == 1


def tri_connected(n, edges):
    classes, has_tri = triangle_classes(n, edges)
    return n >= 3 and has_tri and len(classes) == 1 and is_connected(n, edges)


def edge_minimal_rigid(n, edges):
    if rook_embedding(n, edges) is not None:
        return False
    for e in edges:
        rest = [f for f in edges if f != e]
        if is_connected(n, rest) and rook_embedding(n, rest) is None:
            return False
    return True


def main():
    stats = defaultdict(lambda: defaultdict(int))
    unexplained = []
    unexplainedV = []
    noK23 = []
    minimal = defaultdict(list)
    want_minimal = "--minimal" in sys.argv
    for line in sys.stdin:
        line = line.strip()
        if not line or line.startswith(">"):
            continue
        n, edges = parse_graph6(line)
        if not is_connected(n, edges) or n < 2:
            continue
        s = stats[n]
        s["connected"] += 1
        rig = rook_embedding(n, edges) is None
        tri = tri_connected(n, edges)
        H = H_connected(n, edges)
        clo = glue_closure(n, edges)
        k23 = contains_K23(n, edges)
        clo23 = glue_closure(n, edges, K23_pieces(n, edges)) if k23 else clo
        cloV = glue_closure(n, edges, vertex_rule=True)
        cloV23 = glue_closure(n, edges, K23_pieces(n, edges), vertex_rule=True) if k23 else cloV
        s["rigid"] += rig
        s["tri"] += tri
        s["H"] += H
        s["closure_tri"] += clo
        s["closure_tri_K23"] += clo23
        s["closure_tri_G2"] += cloV
        s["closure_tri_G2_K23"] += cloV23
        if (cloV or cloV23) and not rig:
            print("INCONSISTENT_V", line, flush=True)
        if rig and not cloV23:
            s["rigid_unexplained_G2_K23"] += 1
            unexplainedV.append(line)
        # sanity: every closure-rigid graph must be rook-rigid
        if (clo or clo23) and not rig:
            print("INCONSISTENT", line, flush=True)
        if H and not rig:
            print("INCONSISTENT_H", line, flush=True)
        if rig and not clo:
            s["rigid_not_closure_tri"] += 1
            unexplained.append(line)
            if k23:
                s["rigid_not_closure_tri_with_K23"] += 1
            else:
                noK23.append(line)
        if rig and not clo23:
            s["rigid_not_closure_tri_K23"] += 1
        if want_minimal and rig and edge_minimal_rigid(n, edges):
            minimal[n].append((len(edges), line, k23, tri))
    for n in sorted(stats):
        s = stats[n]
        print(f"n={n}: " + ", ".join(f"{k}={v}" for k, v in s.items()))
    print("rigid graphs not explained by triangle gluing and without K23 subgraph:",
          len(noK23))
    for line in noK23:
        n, edges = parse_graph6(line)
        print("  ", line, n, edges)
    print("rigid graphs unexplained by triangle classes + rule G2 + K23 pieces:",
          len(unexplainedV))
    for line in unexplainedV:
        n, edges = parse_graph6(line)
        print("  U", line, n, len(edges), "K23" if contains_K23(n, edges) else "noK23", edges)
    if want_minimal:
        for n in sorted(minimal):
            print(f"edge-minimal rigid graphs on {n} vertices: {len(minimal[n])}")
            for m, line, k23, tri in sorted(minimal[n]):
                _, edges = parse_graph6(line)
                print(f"   |E|={m} {line} K23={k23} tri_connected={tri} {edges}")


if __name__ == "__main__":
    main()
