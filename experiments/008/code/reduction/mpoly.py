"""Minimal exact multivariate polynomial arithmetic over Q (Python standard library only).

A polynomial is a dict {exponent tuple: Fraction}; all polynomials of one computation use the same
variable list.  Complex polynomials are pairs (real part, imaginary part).
"""
from fractions import Fraction

def clean(a):
    return {k: v for k, v in a.items() if v != 0}

def const(c, n):
    return clean({(0,) * n: Fraction(c)})

def var(j, n):
    e = [0] * n; e[j] = 1
    return {tuple(e): Fraction(1)}

def add(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
    return clean(r)

def neg(a):
    return {k: -v for k, v in a.items()}

def sub(a, b):
    return add(a, neg(b))

def smul(c, a):
    c = Fraction(c)
    return clean({k: c * v for k, v in a.items()})

def mul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            r[k] = r.get(k, 0) + v1 * v2
    return clean(r)

def pw(a, e, n):
    r = const(1, n)
    for _ in range(e):
        r = mul(r, a)
    return r

def deg_in(a, j):
    return max((k[j] for k in a), default=-1)

def coeff_in(a, j, d):
    """coefficient of x_j^d, as a polynomial (x_j set to 0 in exponents)"""
    r = {}
    for k, v in a.items():
        if k[j] == d:
            kk = list(k); kk[j] = 0
            r[tuple(kk)] = v
    return r

def subs(a, j, b, n):
    """substitute polynomial b for variable j"""
    r = {}
    cache = {0: const(1, n)}
    for k, v in a.items():
        e = k[j]
        if e not in cache:
            cache[e] = pw(b, e, n)
        kk = list(k); kk[j] = 0
        mono = {tuple(kk): v}
        r = add(r, mul(mono, cache[e]))
    return r

def evalp(a, vals):
    s = Fraction(0)
    for k, v in a.items():
        m = v
        for x, e in zip(vals, k):
            if e:
                m *= Fraction(x) ** e
        s += m
    return s

def total_deg(a):
    return max((sum(k) for k in a), default=-1)

def det(m, n):
    """determinant by Laplace expansion along the first row (small matrices only)"""
    size = len(m)
    if size == 1:
        return m[0][0]
    r = {}
    for c in range(size):
        if not m[0][c]:
            continue
        minor = [row[:c] + row[c + 1:] for row in m[1:]]
        term = mul(m[0][c], det(minor, n))
        r = add(r, term if c % 2 == 0 else neg(term))
    return r

def divexact(a, b, n):
    """exact division a/b in Q[x_1..x_n] (raises if not exact); lex order on exponents"""
    if not b:
        raise ZeroDivisionError
    lb = max(b)
    q = {}
    r = dict(a)
    while r:
        lr = max(r)
        if any(x < y for x, y in zip(lr, lb)):
            raise ValueError('not divisible')
        e = tuple(x - y for x, y in zip(lr, lb))
        c = r[lr] / b[lb]
        q[e] = q.get(e, 0) + c
        r = sub(r, mul({e: c}, b))
    return clean(q)

def divides(b, a, n):
    try:
        divexact(a, b, n)
        return True
    except ValueError:
        return False

# complex polynomials: (re, im)
def cadd(x, y): return (add(x[0], y[0]), add(x[1], y[1]))
def csub(x, y): return (sub(x[0], y[0]), sub(x[1], y[1]))
def cmul(x, y):
    return (sub(mul(x[0], y[0]), mul(x[1], y[1])), add(mul(x[0], y[1]), mul(x[1], y[0])))
def cconj(x): return (x[0], neg(x[1]))
def creal(a): return (a, {})

def show(a, names):
    if not a:
        return '0'
    out = []
    for k in sorted(a, reverse=True):
        v = a[k]
        mono = '*'.join(f'{x}^{e}' if e > 1 else x for x, e in zip(names, k) if e)
        out.append(f'{v}' + (f'*{mono}' if mono else ''))
    return ' + '.join(out)
