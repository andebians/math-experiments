"""Compare the formal edge list `Bridge.arcs k` with Definitions 3.1 and 3.3.

Standard library only. Reads the output of lean/ArcsDump.lean from the file
named on the command line (or from standard input) and compares it, for each
k, with the edge list built by graph_checks.corner_edges: first the closing
edge from (1^a, 0^b) to (0^a, 1^b), then the edges of arm A, then those of
arm B, each arm listed recursively (switch edges at the bottom and the top,
then the edges of layer 0, then those of layer 1), every edge oriented from
the vertex with the 0 to the vertex with the 1 in the coordinate it changes.

It also compares the set of edges with a closed form that does not use the
recursion: an edge of D_d changes one coordinate i from 0 to 1, and the
coordinates after i are all 0 or all 1.
"""
import ast
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from graph_checks import corner_edges  # noqa: E402


def parse(lines):
    out, k = {}, None
    for line in lines:
        line = line.strip()
        if not line:
            continue
        if line.startswith('k='):
            k = int(line[2:])
            out[k] = []
            continue
        left, right = line.split(' -> ')
        p = tuple(tuple(ast.literal_eval(x)) for x in left.split('|'))
        q = tuple(tuple(ast.literal_eval(x)) for x in right.split('|'))
        out[k].append((p, q))
    return out


def expected(k):
    a, b = k // 2, (k - 1) // 2
    za, zb = (0,) * a, (0,) * b
    edges = [(((1,) * a, zb), (za, (1,) * b))]
    edges += [((s, zb), (t, zb)) for s, t in corner_edges(a)]
    edges += [((za, s), (za, t)) for s, t in corner_edges(b)]
    return edges


def closed_form(d):
    """The edge set of D_d, without recursion."""
    out = set()
    for i in range(d):
        tails = [()] if i == d - 1 else [(0,) * (d - 1 - i), (1,) * (d - 1 - i)]
        for head in itertools.product((0, 1), repeat=i):
            for tail in tails:
                out.add((head + (0,) + tail, head + (1,) + tail))
    return out


def expected_set(k):
    a, b = k // 2, (k - 1) // 2
    za, zb = (0,) * a, (0,) * b
    edges = {(((1,) * a, zb), (za, (1,) * b))}
    edges |= {((s, zb), (t, zb)) for s, t in closed_form(a)}
    edges |= {((za, s), (za, t)) for s, t in closed_form(b)}
    return edges


def main():
    lines = open(sys.argv[1]).readlines() if len(sys.argv) > 1 else sys.stdin.readlines()
    formal = parse(lines)
    ok = sorted(formal) == list(range(3, 11))
    for k, edges in sorted(formal.items()):
        same = edges == expected(k)
        closed = len(set(edges)) == len(edges) and set(edges) == expected_set(k)
        print(f'k={k}: {len(edges)} edges, identical to Definitions 3.1 and 3.3: {same}, '
              f'edge set as in the closed form: {closed}')
        ok = ok and same and closed
    print('compare_arcs: all edge lists agree' if ok else 'compare_arcs: MISMATCH')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
