#!/usr/bin/env python3
"""Direct check of part (b) of the theorem on the first family, for any abelian group B of odd order
(also non-cyclic), and of the exponent of the two groups.

B = Z/m_1 x ... x Z/m_s is given by the list m_1 ... m_s of odd integers.  A = B x B.
Q = <c> x <k1> x <k2> extended by tau, elements c^i k1^j1 k2^j2 tau^e (i mod 4; j1, j2, e mod 2), with
    variant G:  tau c tau = c k1,  tau k1 tau = k1,  tau k2 tau = k2 c^2
    variant H:  tau c tau = c,     tau k1 tau = k1,  tau k2 tau = k2 k1
acting on A by  q.(a1, a2) = ((-1)^i a1, (-1)^(i+e) a2).   G_B, H_B = A : Q.

For each group the program computes by brute force
    r(w)  = number of x with x^2 = w,
    w0    = the element with the largest r (it must be unique, with r(w0) = 8 m^2 + 4 m),
    S     = { w : w^u = w0 and r(w) = 4 m },
    R     = the multiset { r(w^2) : w in S }.
A bijection f with f(x^2) = f(x)^2 and f(x^u) = f(x)^u preserves r, maps w0 to w0 and S onto S, and preserves
r(w^2).  So if the multisets R of the two groups differ, no such bijection exists.
The check is run for u = exp(B) and u = 3 exp(B).  Both groups have exponent 4 exp(B), so x^u depends only on
u mod 4 exp(B), and every odd multiple k exp(B) of exp(B), negative ones included, is congruent to exp(B) or to
3 exp(B) modulo 4 exp(B) according as k = 1 or 3 mod 4.  The two runs therefore cover every u of the theorem.

usage: family_a_b.py m_1 [m_2 ...]
"""
import sys, itertools, math
from collections import Counter

def build(ms, variant):
    Bel = list(itertools.product(*[range(m) for m in ms]))
    def badd(x, y): return tuple((a + b) % m for a, b, m in zip(x, y, ms))
    def bneg(x): return tuple((-a) % m for a, m in zip(x, ms))
    def tau(k):
        i, j1, j2 = k
        if variant == 'G':
            return ((i + 2 * j2) % 4, (i + j1) % 2, j2)
        return (i, (j1 + j2) % 2, j2)
    def mulQ(q, r):
        (i, j1, j2, e), (i2, j12, j22, e2) = q, r
        if e:
            i2, j12, j22 = tau((i2, j12, j22))
        return ((i + i2) % 4, (j1 + j12) % 2, (j2 + j22) % 2, (e + e2) % 2)
    def act(q, a):
        i, j1, j2, e = q
        a1, a2 = a
        return (bneg(a1) if i % 2 else a1, bneg(a2) if (i + e) % 2 else a2)
    def mul(x, y):
        (a, q), (b, r) = x, y
        qb = act(q, b)
        return ((badd(a[0], qb[0]), badd(a[1], qb[1])), mulQ(q, r))
    Qel = [(i, j1, j2, e) for i in range(4) for j1 in range(2) for j2 in range(2) for e in range(2)]
    elems = [((a1, a2), q) for a1 in Bel for a2 in Bel for q in Qel]
    zero = tuple(0 for _ in ms)
    return elems, mul, ((zero, zero), (0, 0, 0, 0))

def power(x, n, mul, one):
    res = one
    base = x
    while n:
        if n & 1: res = mul(res, base)
        base = mul(base, base)
        n >>= 1
    return res

def analyse(ms, variant, us):
    elems, mul, one = build(ms, variant)
    m = math.prod(ms)
    expB = math.lcm(*ms)
    assert len(elems) == 32 * m * m
    # group axioms on a sample: associativity
    import random
    rnd = random.Random(1)
    for _ in range(3000):
        x, y, z = rnd.choice(elems), rnd.choice(elems), rnd.choice(elems)
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
    sq = {x: mul(x, x) for x in elems}
    r = Counter(sq.values())
    # exponent
    e = 4 * expB
    assert all(power(x, e, mul, one) == one for x in elems)
    exponent_ok = any(power(x, e // 2, mul, one) != one and all(power(x, e // pp, mul, one) != one
                                                                 for pp in set(pf(expB))) for x in elems)
    rmax = max(r.values())
    tops = [w for w in elems if r[w] == rmax]
    assert len(tops) == 1 and rmax == 8 * m * m + 4 * m, (len(tops), rmax)
    w0 = tops[0]
    out = {}
    for u in us:
        S = [w for w in elems if r[w] == 4 * m and power(w, u, mul, one) == w0]
        out[u] = (len(S), tuple(sorted(Counter(r[sq[w]] for w in S).items())))
    return exponent_ok, out

def pf(n):
    res = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            res.append(d); n //= d
        d += 1
    if n > 1: res.append(n)
    return res

def main():
    ms = [int(x) for x in sys.argv[1:]]
    assert ms and all(m % 2 == 1 and m > 1 for m in ms)
    m = math.prod(ms)
    expB = math.lcm(*ms)
    u1 = expB
    u2 = 3 * expB
    us = sorted({u1, u2})
    eG, oG = analyse(ms, 'G', us)
    eH, oH = analyse(ms, 'H', us)
    print(f"B = {' x '.join('Z/%d' % x for x in ms)}: order {32 * m * m}; exponent 4*exp(B) = {4 * expB}: "
          f"{'confirmed' if eG and eH else 'NOT CONFIRMED'}; unique w0 with r(w0) = 8m^2+4m = {8 * m * m + 4 * m}: yes")
    ok = True
    for u in us:
        differ = oG[u][1] != oH[u][1]
        ok = ok and differ and oG[u][0] > 0 and oH[u][0] > 0
        print(f"  u = {u} (u mod 4 = {u % 4}): |S| = {oG[u][0]} and {oH[u][0]}; values r(w^2) on S, with multiplicities: "
              f"G_B {list(oG[u][1])}, H_B {list(oH[u][1])}; expected {[(8 + 4 * m, m - 1)]} and {[(8, m - 1)]}; "
              f"{'different: no common bijection for (2, %d)' % u if differ else 'EQUAL'}")
        ok = ok and oG[u] == (m - 1, ((8 + 4 * m, m - 1),)) and oH[u] == (m - 1, ((8, m - 1),))
    print("  result:", "as stated in the theorem" if ok and eG and eH else "MISMATCH")
    return ok and eG and eH

if __name__ == '__main__':
    sys.exit(0 if main() else 1)
