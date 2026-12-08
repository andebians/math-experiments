#!/usr/bin/env python3
"""
common.py -- shared exact-arithmetic helpers for the independent recheck.

Written from scratch.  Python 3 standard library only.  Everything in this file
is exact (int / fractions.Fraction); there is no floating point here.

Univariate polynomials are lists of coefficients, LOWEST degree first, with
entries int or Fraction.  The zero polynomial is the empty list [].
"""
from fractions import Fraction
from math import gcd, comb
from itertools import product

# ----------------------------------------------------------------------------
# The nine binary linear forms  L = a*s + b*u, listed row by row (L11..L33).
# ----------------------------------------------------------------------------
FORMS = [
    (1367, 59), (277, 1), (87, -1),
    (107, -1), (1877, 65), (193, 1),
    (238, 1), (61, -1), (2273, 71),
]
NAMES = ["L11", "L12", "L13", "L21", "L22", "L23", "L31", "L32", "L33"]
ROWS = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
COLS = [(0, 3, 6), (1, 4, 7), (2, 5, 8)]

# Cone:  s >= 1  and  -494 s <= 100 u <= 96 s,  i.e. t = u/s in [T_LO, T_HI].
T_LO = Fraction(-494, 100)
T_HI = Fraction(96, 100)


def form_values(s, u):
    return [a * s + b * u for (a, b) in FORMS]


# ----------------------------------------------------------------------------
# polynomial arithmetic
# ----------------------------------------------------------------------------
def ptrim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return ptrim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                  for i in range(n)])


def pneg(p):
    return [-c for c in p]


def psub(p, q):
    return padd(p, pneg(q))


def pscale(p, c):
    return ptrim([c * x for x in p])


def pmul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            r[i + j] += a * b
    return ptrim(r)


def peval(p, x):
    """Horner evaluation (exact if x is int/Fraction)."""
    r = 0
    for c in reversed(p):
        r = r * x + c
    return r


def pderiv(p):
    return ptrim([i * p[i] for i in range(1, len(p))])


def pdivmod(p, q):
    """Exact division with remainder over Q:  p = quo*q + rem, deg rem < deg q."""
    p = [Fraction(c) for c in ptrim(p)]
    q = [Fraction(c) for c in ptrim(q)]
    if not q:
        raise ZeroDivisionError("polynomial division by zero")
    quo = [Fraction(0)] * max(0, len(p) - len(q) + 1)
    r = p[:]
    while r and len(r) >= len(q):
        c = r[-1] / q[-1]
        d = len(r) - len(q)
        quo[d] = c
        for i, b in enumerate(q):
            r[i + d] -= c * b
        assert r[-1] == 0
        r = ptrim(r)
    return ptrim(quo), r


def _lcm(a, b):
    return a // gcd(a, b) * b


def pprim(p):
    """Multiply p by a POSITIVE rational so that the coefficients become coprime
    integers.  (Sign of the polynomial is preserved.)"""
    p = ptrim(p)
    if not p:
        return []
    den = 1
    for c in p:
        den = _lcm(den, Fraction(c).denominator)
    ints = [int(Fraction(c) * den) for c in p]
    g = 0
    for c in ints:
        g = gcd(g, abs(c))
    return [c // g for c in ints]


def pgcd(p, q):
    """gcd over Q (primitive integer polynomial, sign arbitrary)."""
    p = pprim(p)
    q = pprim(q)
    while q:
        _, r = pdivmod(p, q)
        p, q = q, pprim(r)
    return p


def squarefree_part(p):
    p = pprim(p)
    if len(p) <= 1:
        return p
    g = pgcd(p, pderiv(p))
    if len(g) <= 1:
        return p
    quo, rem = pdivmod(p, g)
    assert not rem
    return pprim(quo)


def sign(x):
    return (x > 0) - (x < 0)


# ----------------------------------------------------------------------------
# Sturm sequences
# ----------------------------------------------------------------------------
def sturm_chain(p):
    """Standard Sturm chain p0=p, p1=p', p_{i+1} = -rem(p_{i-1}, p_i), each
    member rescaled by a POSITIVE rational (does not change signs)."""
    p0 = pprim(p)
    if not p0:
        raise ValueError("zero polynomial has no Sturm chain")
    chain = [p0]
    p1 = pprim(pderiv(p0))
    if not p1:
        return chain
    chain.append(p1)
    while True:
        _, r = pdivmod(chain[-2], chain[-1])
        if not r:
            break
        chain.append(pprim(pneg(r)))
    return chain


def variations(chain, x):
    """Number of sign changes of the chain at the point x (zeros dropped)."""
    signs = [sign(peval(q, x)) for q in chain]
    signs = [s for s in signs if s != 0]
    return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])


def sturm_positive_on(p, lo, hi):
    """Rigorous test:  p(x) > 0 for all real x in the CLOSED interval [lo, hi].

    Uses: if p(lo) != 0 != p(hi) then V(lo) - V(hi) equals the number of
    distinct real roots of p in (lo, hi) (Sturm's theorem; valid also for
    non-squarefree p because the chain is the chain of the squarefree part
    times gcd(p,p'), which does not vanish at lo, hi when p does not).
    Returns (ok, info)."""
    p = ptrim(p)
    if not p:
        return False, "zero polynomial"
    vlo = peval(p, lo)
    vhi = peval(p, hi)
    if vlo <= 0 or vhi <= 0:
        return False, "nonpositive at an endpoint"
    chain = sturm_chain(p)
    nroots = variations(chain, lo) - variations(chain, hi)
    if nroots != 0:
        return False, "%d real root(s) inside" % nroots
    return True, "no real root in [lo,hi], positive at both ends"


def cauchy_bound(p):
    """B such that every real (indeed complex) root x of p has |x| < B."""
    p = ptrim(p)
    lead = abs(Fraction(p[-1]))
    if len(p) == 1:
        return Fraction(1)
    return 1 + max(abs(Fraction(c)) / lead for c in p[:-1])


def isolate_real_roots(p):
    """Return (intervals, chain): 'intervals' is a sorted list of pairs (lo, hi)
    of rationals such that each half-open interval (lo, hi] contains exactly one
    real root of p and every real root of p lies in one of them.  'chain' is the
    Sturm chain of the squarefree part (usable for refinement).  For a
    squarefree polynomial V(lo)-V(hi) counts the roots in (lo, hi] for ANY
    rational lo < hi (roots at hi are counted, roots at lo are not)."""
    sf = squarefree_part(p)
    if len(sf) <= 1:
        return [], None
    chain = sturm_chain(sf)
    B = cauchy_bound(sf)
    out = []
    stack = [(-B, B, variations(chain, -B), variations(chain, B))]
    while stack:
        lo, hi, vlo, vhi = stack.pop()
        k = vlo - vhi
        if k == 0:
            continue
        if k == 1:
            out.append((lo, hi))
            continue
        mid = (lo + hi) / 2
        vm = variations(chain, mid)
        stack.append((lo, mid, vlo, vm))
        stack.append((mid, hi, vm, vhi))
    out.sort()
    return out, chain


def refine_root(chain, lo, hi, width):
    """Shrink an isolating interval (lo, hi] (exactly one root) to length <= width."""
    vlo = variations(chain, lo)
    while hi - lo > width:
        mid = (lo + hi) / 2
        vm = variations(chain, mid)
        if vlo - vm == 1:
            hi = mid
        else:
            lo, vlo = mid, vm
    return lo, hi


# ----------------------------------------------------------------------------
# Bernstein positivity certificates (independent of Sturm)
# ----------------------------------------------------------------------------
def compose_affine(p, lo, hi):
    """Coefficients of q(x) = p(lo + (hi-lo) x)."""
    lin = [lo, hi - lo]
    res = []
    for c in reversed(p):
        res = padd(pmul(res, lin), [c])
    return res


def bernstein_coeffs(q, d):
    """Bernstein coefficients (degree d, interval [0,1]) of the power-basis
    polynomial q:  q(x) = sum_j beta_j * C(d,j) x^j (1-x)^(d-j),
    beta_j = sum_{i<=j} C(j,i)/C(d,i) * q_i."""
    q = list(q) + [0] * (d + 1 - len(q))
    return [sum(Fraction(comb(j, i), comb(d, i)) * q[i] for i in range(j + 1))
            for j in range(d + 1)]


def bernstein_positive_on(p, lo, hi, maxdepth=60):
    """Rigorous test: p > 0 on the closed interval [lo, hi], by exhibiting a
    subdivision of [lo, hi] into closed pieces on each of which ALL Bernstein
    coefficients of p are > 0 (then p >= min coefficient > 0 on the piece,
    because the Bernstein basis is nonnegative and sums to 1).
    Returns (ok, pieces, maxdepth_used)."""
    p = ptrim(p)
    if not p:
        return False, 0, 0
    d = len(p) - 1
    stack = [(Fraction(lo), Fraction(hi), 0)]
    pieces = 0
    deepest = 0
    while stack:
        a, b, depth = stack.pop()
        beta = bernstein_coeffs(compose_affine(p, a, b), d)
        if all(c > 0 for c in beta):
            pieces += 1
            deepest = max(deepest, depth)
            continue
        # beta[0] = p(a), beta[d] = p(b): a nonpositive value kills positivity
        if beta[0] <= 0 or beta[-1] <= 0 or depth >= maxdepth:
            return False, pieces, depth
        m = (a + b) / 2
        stack.append((a, m, depth + 1))
        stack.append((m, b, depth + 1))
    return True, pieces, deepest


# ----------------------------------------------------------------------------
# maps / partitions of the nine forms into three labelled classes
# ----------------------------------------------------------------------------
def canon(pi):
    """Canonical relabelling: labels renamed 0,1,2 in order of first occurrence.
    Two maps have the same canon() iff they differ by a permutation of labels,
    i.e. iff they define the same unordered partition (and the same box)."""
    m = {}
    out = []
    for x in pi:
        if x not in m:
            m[x] = len(m)
        out.append(m[x])
    return tuple(out)


def classes(key):
    cl = [[], [], []]
    for i, x in enumerate(key):
        cl[x].append(i)
    return cl


ROW_MAP = (0, 0, 0, 1, 1, 1, 2, 2, 2)
COL_MAP = (0, 1, 2, 0, 1, 2, 0, 1, 2)
ROW_KEY = canon(ROW_MAP)
COL_KEY = canon(COL_MAP)


def all_maps():
    return product(range(3), repeat=9)


def all_partitions():
    """All set partitions of {0..8} into at most three blocks (canonical keys)."""
    return sorted({canon(pi) for pi in all_maps()})


# dehomogenised forms  l_i(t) = a_i + b_i t   (L_i(s, t s) = s * l_i(t))
ELL = [[a, b] for (a, b) in FORMS]


def prod_poly(idxs):
    r = [1]
    for i in idxs:
        r = pmul(r, ELL[i])
    return r


def e2_poly(blocks):
    """For three blocks of indices: sum over pairs of blocks of the product of
    the two block-polynomials (dehomogenised)."""
    P = [prod_poly(b) for b in blocks]
    return padd(padd(pmul(P[0], P[1]), pmul(P[1], P[2])), pmul(P[0], P[2]))


def label_block(key):
    return "{" + " | ".join(",".join(NAMES[i] for i in c) for c in classes(key) if c) + "}"
