"""Independent structural checks for the graphs D_d and G_k.

Standard library only. Run: python3 -B graph_checks.py [kmax_prime]
Checks, for every k in the stated ranges:
  * vertex and edge counts N(k) = 2^a + 2^b - 1, M(k) = 3(N(k)-1)/2,
    with a = floor(k/2), b = floor((k-1)/2);
  * D_d is a two-terminal series-parallel graph with terminals 0^d, 1^d
    (checked by series/parallel reduction to a single edge);
  * G_k is a two-terminal series-parallel graph with terminals o and l, has
    no K4 minor (reduction by degree <= 1 deletion, parallel-edge removal and
    series suppression to the empty graph), is 2-connected and, for k >= 4,
    triangle-free;
  * the monotone pole-to-pole routes of D_d span the cycle space of D_d,
    and the route cycles of G_k (length exactly k) span the cycle space of G_k;
  * G_k is rook-rigid, i.e. S-prime (no injective non-collinear rook
    placement), for k <= kmax_prime, by exhausting all edge 2-colourings;
  * every cycle of G_k has at most k edges, and some has exactly k (k <= 9);
  * every proper subgraph H of G_k with at least one edge satisfies
    2|E(H)| - 3|V(H)| + 3 <= -1 (k <= 7; Proposition prop:basic);
  * G_k has no matching cut (follows from S-primality; checked directly).
"""
import itertools
import sys
from fractions import Fraction


def corner_edges(d):
    """Edges of D_d on {0,1}^d, following the recursion on the first coordinate."""
    if d == 0:
        return []
    if d == 1:
        return [((0,), (1,))]
    inner = corner_edges(d - 1)
    zero, one = (0,) * (d - 1), (1,) * (d - 1)
    edges = [((0,) + zero, (1,) + zero), ((0,) + one, (1,) + one)]
    for b in (0, 1):
        edges += [((b,) + s, (b,) + t) for s, t in inner]
    return edges


def build_G(k):
    a, b = k // 2, (k - 1) // 2

    def va(s):
        return ('o',) if not any(s) else ('A',) + s

    def vb(t):
        return ('o',) if not any(t) else ('B',) + t

    verts = {va(s) for s in itertools.product((0, 1), repeat=a)}
    verts |= {vb(t) for t in itertools.product((0, 1), repeat=b)}
    edges = [(va(s), va(t)) for s, t in corner_edges(a)]
    edges += [(vb(s), vb(t)) for s, t in corner_edges(b)]
    edges.append((va((1,) * a), vb((1,) * b)))  # closing edge
    return sorted(verts), edges, a, b


def counts_ok(k):
    verts, edges, a, b = build_G(k)
    N = 2 ** a + 2 ** b - 1
    M = 3 * (N - 1) // 2
    assert len(verts) == N, (k, len(verts), N)
    assert len(edges) == M, (k, len(edges), M)
    assert len(set(frozenset(e) for e in edges)) == M  # simple graph
    assert all(u != v for u, v in edges)
    assert M == 3 * 2 ** (a - 1) + 3 * 2 ** (b - 1) - 3
    return N, M


def reduce_to_empty(edges):
    """Treewidth <= 2 test: delete vertices of degree <= 1, merge parallel
    edges, suppress vertices of degree 2.  Returns True iff no edges remain."""
    from collections import Counter
    multi = Counter(frozenset(e) for e in edges)
    changed = True
    while changed:
        changed = False
        # merge parallel edges
        for e in list(multi):
            if multi[e] > 1:
                multi[e] = 1
                changed = True
        adj = {}
        for e in multi:
            u, v = tuple(e)
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
        for v, nb in adj.items():
            if len(nb) <= 1:
                for w in nb:
                    del multi[frozenset((v, w))]
                changed = True
                break
            if len(nb) == 2:
                x, y = nb
                del multi[frozenset((v, x))]
                del multi[frozenset((v, y))]
                multi[frozenset((x, y))] += 1
                changed = True
                break
    return len(multi) == 0


def two_terminal_sp(edges, s, t):
    """Two-terminal series-parallel test: series reductions at internal
    degree-2 vertices and parallel merges must end with the single edge st."""
    from collections import Counter
    multi = Counter(frozenset(e) for e in edges)
    changed = True
    while changed:
        changed = False
        for e in list(multi):
            if multi[e] > 1:
                multi[e] = 1
                changed = True
        adj = {}
        for e in multi:
            u, v = tuple(e)
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
        for v, nb in adj.items():
            if v in (s, t):
                continue
            if len(nb) == 2:
                x, y = nb
                del multi[frozenset((v, x))]
                del multi[frozenset((v, y))]
                multi[frozenset((x, y))] += 1
                changed = True
                break
    return set(multi) == {frozenset((s, t))} and multi[frozenset((s, t))] == 1


def connected(verts, edges, removed=()):
    vs = [v for v in verts if v not in removed]
    adj = {v: [] for v in vs}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].append(v)
            adj[v].append(u)
    seen, stack = {vs[0]}, [vs[0]]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(vs)


def has_triangle(verts, edges):
    adj = {v: set() for v in verts}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return any(adj[u] & adj[v] for u, v in edges)


def rank_Q(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    rank, col = 0, 0
    ncols = len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col] != 0:
                f = rows[i][col] / rows[rank][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def routes(d):
    """Monotone routes of D_d from 0^d to 1^d as lists of oriented edges."""
    if d == 0:
        return [[]]
    if d == 1:
        return [[((0,), (1,))]]
    zero, one = (0,) * (d - 1), (1,) * (d - 1)
    out = []
    for r in routes(d - 1):
        # stay in layer 0, switch at the top
        out.append([((0,) + s, (0,) + t) for s, t in r] + [((0,) + one, (1,) + one)])
        # switch at the bottom, continue in layer 1
        out.append([((0,) + zero, (1,) + zero)] + [((1,) + s, (1,) + t) for s, t in r])
    return out


def cycle_rank_checks(d):
    edges = corner_edges(d)
    index = {e: i for i, e in enumerate(edges)}
    rs = routes(d)
    assert len(rs) == 2 ** (d - 1)
    vecs = []
    for r in rs:
        v = [0] * len(edges)
        for e in r:
            v[index[e]] += 1
        vecs.append(v)
    diffs = [[x - y for x, y in zip(v, vecs[0])] for v in vecs[1:]]
    dim_cycle = len(edges) - 2 ** d + 1
    assert dim_cycle == 2 ** (d - 1) - 1
    if diffs:
        assert rank_Q(diffs) == dim_cycle, d
    else:
        assert dim_cycle == 0


def route_cycles_span(k):
    verts, edges, a, b = build_G(k)
    index = {frozenset(e): i for i, e in enumerate(edges)}

    def va(s):
        return ('o',) if not any(s) else ('A',) + s

    def vb(t):
        return ('o',) if not any(t) else ('B',) + t

    def signed(u, v):
        e = (u, v)
        i = index[frozenset(e)]
        return i, (1 if edges[i] == e else -1)

    cycles = []
    for ra in routes(a):
        for rb in routes(b):
            vec = [0] * len(edges)
            path = [(va(s), va(t)) for s, t in ra]          # o -> A-pole
            path.append((va((1,) * a), vb((1,) * b)))       # closing edge
            path += [(vb(t), vb(s)) for s, t in reversed(rb)]  # B-pole -> o
            assert len(path) == k
            for u, v in path:
                i, sg = signed(u, v)
                vec[i] += sg
            cycles.append(vec)
    N, M = len(verts), len(edges)
    assert rank_Q(cycles) == M - N + 1, k


def s_prime(k):
    """Exhaust edge 2-colourings up to swapping colours."""
    verts, edges, a, b = build_G(k)
    idx = {v: i for i, v in enumerate(verts)}
    E = [(idx[u], idx[v]) for u, v in edges]
    n, m = len(verts), len(E)

    def comps(sel):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for j in sel:
            u, v = E[j]
            parent[find(u)] = find(v)
        return [find(x) for x in range(n)]

    bad = 0
    for mask in range(1, 2 ** (m - 1)):  # edge m-1 always colour 0; skip monochromatic
        red = [j for j in range(m) if mask >> j & 1]
        blue = [j for j in range(m) if not mask >> j & 1]
        col = comps(red)   # red edges keep the column
        row = comps(blue)  # blue edges keep the row
        if len(set(zip(col, row))) == n:
            bad += 1
    return bad == 0


def matching_cut_free(k):
    verts, edges, a, b = build_G(k)
    n = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    E = [(idx[u], idx[v]) for u, v in edges]
    for mask in range(1, 2 ** (n - 1)):
        side = [(mask >> i) & 1 for i in range(n)]
        cut = [(u, v) for u, v in E if side[u] != side[v]]
        ends = [x for e in cut for x in e]
        if len(ends) == len(set(ends)):
            return False
    return True


def longest_cycle(k):
    """Length of a longest cycle of G_k, by exhaustive search."""
    verts, edges, a, b = build_G(k)
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[idx[u]].append(idx[v])
        adj[idx[v]].append(idx[u])
    best = 0
    for s in range(n):
        # cycles whose smallest vertex is s
        stack = [(s, 1 << s, 0)]
        while stack:
            v, seen, length = stack.pop()
            for w in adj[v]:
                if w == s and length >= 2:
                    best = max(best, length + 1)
                elif w > s and not seen >> w & 1:
                    stack.append((w, seen | 1 << w, length + 1))
    return best


def proper_subgraph_bound(k):
    """Max of 2|F| - 3|V(F)| + 3 over nonempty proper edge sets F of G_k.

    V(F) is the set of ends of F; isolated vertices only lower the value.
    """
    verts, edges, a, b = build_G(k)
    idx = {v: i for i, v in enumerate(verts)}
    m = len(edges)
    emask = [(1 << idx[u]) | (1 << idx[v]) for u, v in edges]
    vmask = [0] * (1 << m)
    best = None
    for F in range(1, (1 << m) - 1):
        low = F & -F
        j = low.bit_length() - 1
        vm = vmask[F ^ low] | emask[j]
        vmask[F] = vm
        val = 2 * bin(F).count('1') - 3 * bin(vm).count('1') + 3
        if best is None or val > best:
            best = val
    return best


def main():
    kmax_prime = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for k in range(3, 25):
        counts_ok(k)
    for d in range(1, 11):
        es = corner_edges(d)
        assert two_terminal_sp(es, (0,) * d, (1,) * d), d
        cycle_rank_checks(d)
    for k in range(3, 17):
        verts, edges, a, b = build_G(k)
        assert two_terminal_sp(edges, ('o',), ('A',) + (1,) * a), k
        assert reduce_to_empty(edges), k
        assert connected(verts, edges)
        assert all(connected(verts, edges, removed=(v,)) for v in verts), k
        if k >= 4:
            assert not has_triangle(verts, edges), k
        route_cycles_span(k)
    # sanity checks of the minor and series-parallel tests themselves
    K4 = list(itertools.combinations(range(4), 2))
    assert not reduce_to_empty(K4)
    assert not two_terminal_sp(K4, 0, 1)
    bridge = [e for e in K4 if e != (2, 3)]  # Wheatstone bridge, terminals 2, 3
    assert reduce_to_empty(bridge) and not two_terminal_sp(bridge, 2, 3)
    for k in range(3, kmax_prime + 1):
        assert s_prime(k), k
    for k in range(3, 7):
        assert matching_cut_free(k), k
    for k in range(3, 10):
        assert longest_cycle(k) == k, k
    for k in range(3, 8):
        assert proper_subgraph_bound(k) == -1, k
    print('graph checks passed: counts k<=24, SP/K4-minor-free/2-connected/'
          'route spans k<=16, rook-rigid k<=%d, matching-cut-free k<=6, '
          'longest cycle = k for k<=9, proper subgraphs 2e-3v+3<=-1 for k<=7'
          % kmax_prime)
    for k in range(3, 13):
        print(k, *counts_ok(k))


if __name__ == '__main__':
    main()
