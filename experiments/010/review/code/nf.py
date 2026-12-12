"""Exact arithmetic in L = Q(e, j), e^8 - 4 e^4 + 1 = 0, j^2 = -1 (standard library only).
e is interpreted as sqrt(T), T = (sqrt6+sqrt2)/2 > 0 (real); j = i.  Complex conjugation fixes e, sends j -> -j."""
from fractions import Fraction as Fr

N = 8  # degree in e

def _reduce_e(c):  # c: list of Fractions, polynomial in e of any length -> length 8
    c = list(c)
    for k in range(len(c) - 1, N - 1, -1):
        t = c[k]
        if t:
            c[k] = 0
            c[k - 4] += 4 * t   # e^8 = 4 e^4 - 1
            c[k - 8] -= t
    c = c[:N] + [Fr(0)] * (N - len(c[:N]))
    return c

def _mul_e(a, b):
    r = [Fr(0)] * (2 * N - 1)
    for i, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                if y:
                    r[i + k] += x * y
    return _reduce_e(r)

class El:
    __slots__ = ("re", "im")  # re, im: lists of 8 Fractions (polys in e); value = re + j*im
    def __init__(self, re=None, im=None):
        self.re = [Fr(x) for x in re] + [Fr(0)] * (N - len(re)) if re is not None else [Fr(0)] * N
        self.im = [Fr(x) for x in im] + [Fr(0)] * (N - len(im)) if im is not None else [Fr(0)] * N
    @staticmethod
    def of(x):
        return x if isinstance(x, El) else El([Fr(x)])
    def __add__(s, o):
        o = El.of(o); return El([a + b for a, b in zip(s.re, o.re)], [a + b for a, b in zip(s.im, o.im)])
    __radd__ = __add__
    def __neg__(s):
        return El([-a for a in s.re], [-a for a in s.im])
    def __sub__(s, o):
        return s + (-El.of(o))
    def __rsub__(s, o):
        return El.of(o) - s
    def __mul__(s, o):
        o = El.of(o)
        rr = _mul_e(s.re, o.re); ii = _mul_e(s.im, o.im)
        ri = _mul_e(s.re, o.im); ir = _mul_e(s.im, o.re)
        return El([a - b for a, b in zip(rr, ii)], [a + b for a, b in zip(ri, ir)])
    __rmul__ = __mul__
    def conj(s):
        return El(s.re, [-a for a in s.im])
    def is_zero(s):
        return not any(s.re) and not any(s.im)
    def __eq__(s, o):
        return (s - El.of(o)).is_zero()
    def vec(s):
        return s.re + s.im
    def mulmat(s):  # 16x16 matrix of multiplication in basis e^k, j e^k
        cols = []
        for t in range(2 * N):
            b = [Fr(0)] * (2 * N); b[t] = Fr(1)
            cols.append((s * El(b[:N], b[N:])).vec())
        return [[cols[c][r] for c in range(2 * N)] for r in range(2 * N)]
    def inv(s):
        M = s.mulmat(); rhs = [Fr(1)] + [Fr(0)] * (2 * N - 1)
        x = solve(M, rhs)
        return El(x[:N], x[N:])
    def __truediv__(s, o):
        return s * El.of(o).inv()
    def __rtruediv__(s, o):
        return El.of(o) * s.inv()
    def __pow__(s, k):
        r = El([1])
        for _ in range(k):
            r = r * s
        return r
    def is_rational(s):
        return not any(s.im) and not any(s.re[1:])
    def __repr__(s):
        return "El(re=%s, im=%s)" % ([str(x) for x in s.re], [str(x) for x in s.im])

def solve(M, b):
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[r][n] for r in range(n)]

def rank(rows):
    A = [r[:] for r in rows]
    if not A:
        return 0
    m = len(A[0]); rk = 0
    for c in range(m):
        p = next((r for r in range(rk, len(A)) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        piv = A[rk][c]
        A[rk] = [x / piv for x in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[rk])]
        rk += 1
    return rk

def numeric(x, eval_e=None):
    import cmath, math
    T = (math.sqrt(6) + math.sqrt(2)) / 2
    ev = math.sqrt(T) if eval_e is None else eval_e
    r = sum(float(c) * ev ** k for k, c in enumerate(x.re))
    i = sum(float(c) * ev ** k for k, c in enumerate(x.im))
    return complex(r, i)

E = El([0, 1])
J = El([0], [1])
