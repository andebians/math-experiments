"""Direct power and commuting checks for triangles.md. Run with assertions."""
from collections import Counter
from itertools import product
from math import lcm
from branches import inspect


def check(elements, mul, expected, inversion=False):
    one = elements[0]
    orders = {}
    cells = Counter()
    for g in elements:
        h = one
        for i in range(1, 43):
            h = mul(h, g)
            if h == one:
                orders.setdefault(g, i)
            if i == 28:
                a = h
            if i == 36:
                cells[a, h] += 1
        assert h == one
    assert lcm(*orders.values()) == 42
    colour = {g: p for g, p in orders.items() if p in (2, 3, 7)}
    X, Y, Z = ({g for g in colour if colour[g] == p} for p in (2, 3, 7))
    graph = {g: {h for h in colour if colour[g] != colour[h]
                 and mul(g, h) == mul(h, g)} for g in colour}
    assert inspect(colour, graph)[1] == 3
    assert cells[one, one] == 1 + len(X)
    for y in Y:
        assert cells[y, one] == 1 + len(graph[y] & X)
        for z in Z:
            assert cells[y, z] == (1 + len(graph[y] & graph[z] & X)
                                   if z in graph[y] else 0)
    for z in Z:
        assert cells[one, z] == 1 + len(graph[z] & X)
    # Each example has one triangle with complete odd contact.
    assert all(Z <= graph[y] for y in Y)
    y, z = next(iter(Y)), next(iter(Z))
    A, B = X & graph[y], X & graph[z]
    assert all(graph[t] & X == A for t in Y)
    assert all(graph[t] & X == B for t in Z)
    sizes = len(X), len(Y), len(Z), len(A)+1, len(B)+1, len(A & B)+1
    assert sizes == expected
    if inversion:
        x, = A & B
        assert all(mul(x, h) == mul(h, x) for h in elements)
        W = {h for h in elements if orders[h] % 2}
        assert len(W) == 21 and all(mul(g, h) in W for g in W for h in W)
        assert all(mul(mul(t, w), mul(t, w)) == one
                   for t in X - {x} for w in W)
        size = max(cells[g, h] for g in Y for h in Z) - 1
        touched = {g for g in Y if cells[g, one] > 1}
        touched |= {h for h in Z if cells[one, h] > 1}
        recovered = Counter({frozenset(touched): size, frozenset(): len(X)-size})
        assert recovered == Counter(frozenset(graph[g]) for g in X)
    else:
        assert len(X)+1 == (len(A)+1)*(len(B)+1)//(len(A & B)+1)
    print(len(elements), sizes)


def dihedral(g, h):
    a, b, c = g
    i, j, k = h
    return ((a + (-1)**b * i) % 21, b ^ j, c ^ k)


def scale(a, i, cycle):
    return cycle[(cycle.index(a)+i) % len(cycle)] if a else 0


def affine(g, h):
    # Multiplication by a primitive element of F4 or F8 in a binary basis.
    a, b, c, i, j = g
    u, v, w, r, s = h
    return (a ^ scale(u, i, (1, 2, 3)), b ^ scale(v, j, (1, 2, 4, 3, 6, 7, 5)),
            c ^ w, (i+r) % 3, (j+s) % 7)


if __name__ == '__main__':
    for n in (2, 8):
        check(list(product(range(1), range(1), range(n), range(3), range(7))),
              affine, (n-1, 2, 6, n, n, n))
    check(list(product(range(21), range(2), range(2))), dihedral,
          (43, 2, 6, 2, 2, 2), inversion=True)
    check(list(product(range(4), range(8), range(2), range(3), range(7))),
          affine, (63, 8, 48, 16, 8, 2))
