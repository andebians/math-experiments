#!/usr/bin/env python3
"""Section 6: a number that separates the groups G_pi of exponent 42 and is determined by {14, 21}.

For y with y^3 = 1 let c(y) be the number of x with x^2 = 1 that commute with y (x = 1 included).
S(pi) is the sum of c(y)^2. A witness for {14, 21} preserves S. The program computes S for n = 2
by enumeration in the group and compares it with the transfer matrix used for n = 4.
"""
import itertools
from collections import Counter

B0 = [(x, y, e, c) for x in range(3) for y in range(3) for e in (1, 2) for c in range(3)]


def m0(g, h):
    return ((g[0] + g[2] * (h[0] + g[3] * h[1])) % 3, (g[1] + g[2] * h[1]) % 3,
            g[2] * h[2] % 3, (g[3] + h[3]) % 3)


ONE = (0, 0, 1, 0)
INV2 = [g for g in B0 if m0(g, g) == ONE]
INV3 = [g for g in B0 if m0(m0(g, g), g) == ONE]
COMM = {y: [x for x in INV2 if m0(x, y) == m0(y, x)] for y in INV3}


def scalar(b, b2):
    """Action on a coordinate: sign of b times character of b2, modulo 7."""
    return (1 if b[2] == 1 else 6) * (1, 2, 4)[b2[3]] % 7


# lifts v in [x, V] of x that commute with (w, y): v (1 - a) = w (1 - l), with l for x and a for y
LIFT = {(l, a, w): sum((v * (1 - a) - w * (1 - l)) % 7 == 0 for v in (range(7) if l != 1 else (0,)))
        for l in range(1, 7) for a in range(1, 7) for w in range(7)}


def enumerate_two(pi):
    dist = Counter()
    for y in itertools.product(INV3, repeat=2):
        a = [scalar(y[i], y[pi[i]]) for i in range(2)]
        xs = Counter(tuple(scalar(x[i], x[pi[i]]) for i in range(2)) for x in itertools.product(COMM[y[0]], COMM[y[1]]))
        for w in itertools.product(*[range(7) if t != 1 else (0,) for t in a]):
            dist[sum(k * LIFT[l[0], a[0], w[0]] * LIFT[l[1], a[1], w[1]] for l, k in xs.items())] += 1
    return dist


def matrix(s):
    # states: character of y_i trivial / non-trivial; entries sum (factor of c)^s over the classes of B0
    return [[64**s + 8, 10**s + 8], [7 * (6 * 22**s + 12), 7 * (6 * 4**s + 12)]]


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def tr(a):
    return a[0][0] + a[1][1]


for pi, power in (((0, 1), lambda a: tr(a) ** 2), ((1, 0), lambda a: tr(mm(a, a)))):
    d = enumerate_two(pi)
    sums = [sum(k * c**s for c, k in d.items()) for s in (1, 2)]
    assert sums == [power(matrix(1)), power(matrix(2))], (pi, sums)
    print("n = 2, pi =", pi, "sum c =", sums[0], "sum c^2 =", sums[1])
out = []
for s in (1, 2):
    a = matrix(s)
    a2 = mm(a, a)
    out.append((tr(mm(a2, a2)), tr(a2) ** 2))
assert out[0][0] == out[0][1] and out[1][0] != out[1][1]
print("n = 4, sum c =", out[0][0], "; sum c^2: 4-cycle", out[1][0], ", two 2-cycles", out[1][1])
