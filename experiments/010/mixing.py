"""Exact checks of mixing.md, Python 3.10+, assertions enabled."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from anchors import factor, PROJ


def solve(matrix, rhs):
    """Solve a consistent full-column-rank system. Return None for rank loss."""
    rows = [list(map(Fraction, row + [b])) for row, b in zip(matrix, rhs)]
    n = len(rows[0])-1
    for j in range(n):
        k = next((k for k in range(j, len(rows)) if rows[k][j]), None)
        if k is None:
            return None
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [t/rows[j][j] for t in rows[j]]
        for k, row in enumerate(rows):
            if k != j and row[j]:
                rows[k] = [t-row[j]*s for t, s in zip(row, rows[j])]
    assert all(row[-1] == 0 for row in rows[n:])
    return [row[-1] for row in rows[:n]]


def profiles(points, axis):
    groups = defaultdict(list)
    for v in points:
        groups[tuple(int(not v & x) for x in axis)].append(v)
    return groups


def check(factors, reject=False):
    # Each bit records one active local prime component. In the dihedral
    # factor of order 42 only 3 and 7 can overlap (both are rotations).
    order = prod(sum(f.values()) for f in factors)
    axes = []
    for i in range(3):
        counts = {0: 1}
        for f in factors:
            k = f[tuple(int(i == j) for j in range(3))]
            counts = {2*x+t: m*n for x, m in counts.items()
                      for t, n in ((0, 1), (1, k)) if n}
        axes.append(counts)
    X = axes[0]
    if reject:
        u = 2  # Rotation of order three, trivial second component.
        assert u in axes[1]
        cols = profiles(axes[2], X)
        matrix = [[col[r] for col in cols] for r, x in enumerate(X) if not x & u]
        assert matrix == [[1, 1]]
        assert solve(matrix, [sum(axes[2].values())]) is None
        joint = [{x for x in X if not x & v} for V in axes[1:] for v in V]
        assert all(a <= b or b <= a for a, b in product(joint, repeat=2))
        print(order, 'restricted rank 1 of 2, joint chain passes')
        return
    # Independent fibre counts from local power-map histograms.
    for i, j in ((0, 1), (0, 2), (1, 2)):
        assert any(x & y for x in axes[i] for y in axes[j])
        k = 3-i-j
        for x, y in product(axes[i], axes[j]):
            w = prod(sum(n for a, n in f.items()
                         if a[i] == (x >> r & 1) and a[j] == (y >> r & 1))
                     for r, f in enumerate(reversed(factors)))
            common = sum(n for v, n in axes[k].items() if not v & (x | y))
            assert w == axes[i][x]*axes[j][y]*common*(not x & y)
    for U, V in (axes[1:], axes[:0:-1]):
        I, J = profiles(V, X), profiles(V, U)
        mass = lambda block: sum(V[v] for v in block)
        total = sum(V.values())
        H = []
        for u in U:
            M, rhs = [], []
            for r, x in enumerate(X):
                if x & u:
                    continue
                w = mass([v for v in V if not (x | u) & v])
                assert w*total == (mass([v for v in V if not x & v]) *
                                   mass([v for v in V if not u & v]))
                M.append([col[r] for col in I])
                rhs.append(w)
            h = solve(M, rhs)
            assert h is not None
            H.append(h)
        B = [list(row) for row in zip(*J)]
        for i, block in enumerate(I.values()):
            recovered = solve(B, [h[i] for h in H])
            assert recovered is not None
            for value, other in zip(recovered, J.values()):
                assert value == mass(set(block) & set(other))
                assert value*total == mass(block)*mass(other)
        print(order, 'recovered', len(I), 'by', len(J), 'blocks')


def local_dihedral():
    counts = Counter()
    for a, b in product(range(21), range(2)):
        x = y = 0
        powers = {}
        for k in range(1, 43):
            x, y = (x + (-1)**y*a) % 21, y ^ b
            powers[k] = int((x, y) != (0, 0))
        assert not powers[42]
        counts[tuple(powers[k] for k in PROJ)] += 1
    return counts


if __name__ == '__main__':
    s, d, f = factor(3, 2, 2), factor(7, 2, 6), factor(7, 3, 2)
    for a, b, c in [(1, 1, 1), (1, 2, 3), (2, 2, 2), (3, 3, 3)]:
        check([s]*a + [d]*b + [f]*c)
    check([local_dihedral(), f], reject=True)
