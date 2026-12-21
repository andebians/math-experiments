"""Shared exact helpers: number fields Q[T]/(F), evaluation ranks, Sturm counts."""
from fractions import Fraction as Q

class NF:
    """Q[T]/(F) for a monic F given by its coefficients from low to high degree."""
    def __init__(s, F):
        s.F = [Q(c) for c in F]; s.n = len(F) - 1
        assert s.F[-1] == 1
    def red(s, a):
        a = [Q(c) for c in a]
        while len(a) > s.n:
            c = a.pop()
            for i in range(s.n): a[len(a) - s.n + i] -= c * s.F[i]
        return tuple(a + [Q(0)] * (s.n - len(a)))
    def c(s, q): return s.red([q])
    def add(s, a, b): return tuple(x + y for x, y in zip(a, b))
    def sc(s, q, a): return tuple(q * x for x in a)
    def mul(s, a, b):
        r = [Q(0)] * (2 * s.n - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b): r[i + j] += x * y
        return s.red(r)
    def inv(s, a):
        n = s.n
        cols = [s.mul(a, tuple(Q(int(i == j)) for i in range(n))) for j in range(n)]
        A = [[cols[j][i] for j in range(n)] + [Q(int(i == 0))] for i in range(n)]
        for col in range(n):
            p = next(r for r in range(col, n) if A[r][col])
            A[col], A[p] = A[p], A[col]
            A[col] = [x / A[col][col] for x in A[col]]
            for r in range(n):
                if r != col and A[r][col]:
                    f = A[r][col]; A[r] = [x - f * y for x, y in zip(A[r], A[col])]
        b = tuple(A[i][n] for i in range(n))
        assert s.mul(a, b) == s.c(1)
        return b
    def israt(s, a): return all(x == 0 for x in a[1:])

def rank(rows):
    m = [list(map(Q, r)) for r in rows]; n = 0
    for j in range(len(m[0])):
        k = next((k for k in range(n, len(m)) if m[k][j]), None)
        if k is None: continue
        m[k], m[n] = m[n], m[k]
        m[n] = [x / m[n][j] for x in m[n]]
        for k in range(n + 1, len(m)):
            if m[k][j]:
                f = m[k][j]; m[k] = [a - f * b for a, b in zip(m[k], m[n])]
        n += 1
    return n

def qrow(x):
    """Evaluation row of all monomials of degree at most two."""
    x = list(x)
    return [1] + x + [x[i] * x[j] for i in range(len(x)) for j in range(i, len(x))]

def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i + j] += x * y
    return c

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def _rem(a, b):
    a = [Q(x) for x in a]; b = [Q(x) for x in b]
    while len(a) >= len(b):
        c = a[-1] / b[-1]
        for i in range(len(b)): a[len(a) - len(b) + i] -= c * b[i]
        a.pop()
    while a and a[-1] == 0: a.pop()
    return a

def real_roots(f):
    """Sturm: (number of distinct real roots, whether f is squarefree)."""
    f = [Q(x) for x in f]; seq = [f, [i * f[i] for i in range(1, len(f))]]
    while True:
        r = _rem(seq[-2], seq[-1])
        if not r: break
        seq.append([-x for x in r])
    def var(sign):
        s = [p[-1] * (sign ** (len(p) - 1)) for p in seq]
        return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))
    return var(-1) - var(1), len(seq[-1]) == 1

def roots_above(f, a):
    """Sturm: number of distinct real roots of f in (a, infinity); f(a) must be nonzero."""
    f = [Q(x) for x in f]; seq = [f, [i * f[i] for i in range(1, len(f))]]
    while True:
        r = _rem(seq[-2], seq[-1])
        if not r: break
        seq.append([-x for x in r])
    ev = lambda p, x: sum(c * Q(x) ** i for i, c in enumerate(p))
    assert ev(f, a) != 0
    va = [ev(p, a) for p in seq]; va = [x for x in va if x != 0]
    vi = [p[-1] for p in seq]
    ch = lambda s: sum(1 for x, y in zip(s, s[1:]) if (x > 0) != (y > 0))
    return ch(va) - ch(vi)

def _divisors(n):
    n = abs(n); return [d for d in range(1, n + 1) if n % d == 0]

def irreducible(f):
    """Irreducibility over Q of a monic integer polynomial of degree 2, 3 or 4 with nonzero
    constant term, by Gauss's lemma: no integer root, and in degree 4 no product of two monic
    integer quadratics."""
    from math import isqrt
    assert all(int(c) == c for c in f) and f[-1] == 1 and f[0] != 0
    f = [int(c) for c in f]; n = len(f) - 1; assert n in (2, 3, 4)
    for d in _divisors(f[0]):
        for x in (d, -d):
            if sum(c * x ** i for i, c in enumerate(f)) == 0: return False
    if n < 4: return True
    f0, f1, f2, f3 = f[:4]
    # (x^2 + a x + b)(x^2 + c x + d): a + c = f3, b + d + a c = f2, a d + b c = f1, b d = f0.
    for b in [s * d for d in _divisors(f0) for s in (1, -1)]:
        d = f0 // b; disc = f3 * f3 - 4 * (f2 - b - d)
        if disc < 0 or isqrt(disc) ** 2 != disc or (f3 + isqrt(disc)) % 2: continue
        for a in ((f3 + isqrt(disc)) // 2, (f3 - isqrt(disc)) // 2):
            if a * d + b * (f3 - a) == f1: return False
    return True
