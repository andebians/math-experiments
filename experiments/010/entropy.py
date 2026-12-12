"""Exact cut and entropy checks for entropy.md. Python 3.10+, no dependencies."""
from collections import Counter, defaultdict
from itertools import product
from math import prod, lcm

PROJ = (21, 28, 36)
CUT = (2, 9, 35)


def affine(m, n):
    elements = list(product(product(range(3), repeat=m), product(range(7), repeat=n),
                            range(2), range(3)))

    def mul(g, h):
        a, b, s, t = g
        c, e, i, j = h
        return (tuple((x+(-1)**s*y) % 3 for x, y in zip(a, c)),
                tuple((x+(-1)**s*2**t*y) % 7 for x, y in zip(b, e)),
                s ^ i, (t+j) % 3)
    return elements, mul


def sign_group():
    elements = list(product(range(3), range(3), range(3), range(2), range(2)))

    def mul(g, h):
        a, b, c, s, t = g
        d, e, f, i, j = h
        return ((a+(-1)**s*d) % 3, (b+(-1)**t*e) % 3,
                (c+(-1)**(s+t)*f) % 3, s ^ i, t ^ j)
    return elements, mul


def cyclic_action(order, scalar):
    return (list(product(range(7), range(order))),
            lambda g, h: ((g[0]+scalar**g[1]*h[0]) % 7, (g[1]+h[1]) % order))


def direct(*groups):
    def mul(g, h):
        return tuple(op(x, y) for (_, op), x, y in zip(groups, g, h))
    return list(product(*(a for a, _ in groups))), mul


def mass(counter):
    return prod(k**k for k in counter.values())


def check(group, expected, rectangular=False):
    elements, mul = group
    zero = elements[0]
    axis = [set() for _ in PROJ]
    rows = [defaultdict(set) for _ in PROJ]
    cells = Counter()
    orders = set()
    for g in elements:
        powers = [zero]
        for _ in range(42):
            powers.append(mul(powers[-1], g))
        assert powers[42] == zero
        orders.add(powers.index(zero, 1))
        for i, (a, b) in enumerate(zip(PROJ, CUT)):
            axis[i].add(powers[a])
            # The sixth iterate projects to the complementary face.
            rows[i][powers[a]].add(powers[pow(b, 6, 42)])
        cells[powers[28], powers[36]] += 1
    assert lcm(*orders) == 42
    X, Y, Z = axis
    if rectangular:
        assert len({frozenset(y for y in Y if mul(x, y) == mul(y, x)) for x in X}) == 4
        assert len({frozenset(x for x in X if mul(x, y) == mul(y, x)) for y in Y}) == 5
    results = []
    for i, U, V in [(1, Y, Z), (2, Z, Y)]:
        P, Q, D, QD, joint = (Counter() for _ in range(5))
        for u in U:
            p = frozenset(x for x in X if mul(x, u) == mul(u, x))
            q = frozenset(v for v in V if mul(v, u) == mul(u, v))
            d = cells[u, zero] if i == 1 else cells[zero, u]
            assert d == len(p)
            assert p == {x for x in X if u in rows[0][x]}
            assert q == {v for v in V if (cells[u, v] if i == 1 else cells[v, u])}
            P[p] += 1
            Q[q] += 1
            D[d] += 1
            QD[q, d] += 1
            joint[p, q] += 1
        cut = Counter(map(frozenset, rows[i].values()))
        assert sorted(cut.values()) == sorted(joint.values())
        test = mass(cut)*mass(D) == mass(P)*mass(QD)
        assert test == all(joint[p, q]*D[len(p)] == P[p]*QD[q, len(p)]
                           for p in P for q in Q)
        independent = all(joint[p, q]*len(U) == P[p]*Q[q] for p in P for q in Q)
        results.append((independent, test))
    print(len(elements), results)
    assert results == expected


if __name__ == '__main__':
    both, conditional, neither = (True, True), (False, True), (False, False)
    for m, n in ((1, 1), (2, 1), (1, 2)):
        check(affine(m, n), [conditional, conditional])
    check(direct(sign_group(), cyclic_action(2, 6), cyclic_action(3, 2)),
          [both, both], rectangular=True)
    check(direct(affine(0, 1), affine(0, 1)), [neither, neither])
