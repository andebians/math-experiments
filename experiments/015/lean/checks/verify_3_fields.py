"""Exact controls for Sections 3, 5, 7 and 9: prescribed totally real fields,
Dixon's rectangles, and the 2-adic obstruction in the cubic example."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, gcd
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # nf.py, also under python3 -I
from nf import NF, rank, qrow, real_roots, roots_above, irreducible
if not __debug__: raise RuntimeError('assertions required')

def realise(F, poles, name):
    """Section 5 for the minimal polynomial F and rational poles p_1 > ... > p_k."""
    k = len(poles); K = NF(F); t = K.red([0, 1])
    assert real_roots(F) == (k + 1, True)
    # F is irreducible over Q, so Q[T]/(F) is a field and every root of F gives an embedding.
    assert irreducible(F)
    # The intended embedding. With positive residues the secular function tends to +infinity at
    # both ends of the interval above the largest pole, so F has exactly two roots there; theta is
    # one of them (the paper takes the largest root), and every theta - p_i is positive. The
    # identities below hold in Q[T]/(F), hence in every embedding.
    assert roots_above(F, max(poles)) == 2
    ev = lambda x: sum(Q(c) * Q(x) ** i for i, c in enumerate(F))
    # Sign pattern forced by the interlacing of Section 5.
    for i, p in enumerate(poles, 1):
        assert (ev(p) > 0) == (i % 2 == 1)
    assert all(a > b for a, b in zip(poles, poles[1:]))
    rho = []
    for i in range(k):
        den = Q(1)
        for j in range(k):
            if j != i: den *= poles[i] - poles[j]
        rho.append(ev(poles[i]) / den)
    assert all(x > 0 for x in rho)
    sq = lambda x: Q(isqrt(x.numerator), isqrt(x.denominator))
    j0 = next(i for i in range(k) if sq(rho[i]) ** 2 == rho[i])   # a residue that is a square
    q = sq(rho[j0]); assert q * q == rho[j0]
    C = -Q(F[k]) - sum(poles)
    lam = [K.add(t, K.c(-p)) for p in poles]; lami = [K.inv(l) for l in lam]
    s = K.add(t, K.c(-C))
    for r_, li in zip(rho, lami): s = K.add(s, K.sc(r_, li))
    assert s == K.c(0)
    xi0 = [q if i == j0 else Q(0) for i in range(k)]; E = [xi0, [-x for x in xi0]]
    for d in product(range(-3, 4), repeat=k):
        if not any(d): continue
        bvv = sum(Q(d[i]) ** 2 / rho[i] for i in range(k)); b0v = sum(xi0[i] * d[i] / rho[i] for i in range(k))
        if b0v == 0: continue
        pt = [xi0[i] - 2 * b0v / bvv * d[i] for i in range(k)]
        if pt not in E: E.append(pt)
    assert all(sum(x * x / r_ for x, r_ in zip(pt, rho)) == 1 for pt in E)
    N = (k + 1) * (k + 2) // 2
    assert rank([qrow(pt) for pt in E]) == N - 1
    S = [list(sg) for sg in product([1, -1], repeat=k)]
    assert rank([qrow(sg) for sg in S]) == N - k
    for pt in E:
        for sg in S:
            e = K.c(0)
            for i in range(k):
                e = K.add(e, K.sc(pt[i] ** 2 / rho[i], lam[i])); e = K.add(e, K.c(-2 * pt[i] * sg[i]))
                e = K.add(e, K.sc(rho[i], lami[i]))
            assert K.israt(e) and e[0] > 0
            assert e[0] == C - sum(poles[i] * pt[i] ** 2 / rho[i] for i in range(k)) - 2 * sum(a * b for a, b in zip(pt, sg))
    g = K.sc(4, lam[j0]); pw = [K.c(1)]          # squared distance of the points from xi0 and -xi0
    for _ in range(k): pw.append(K.mul(pw[-1], g))
    assert rank([list(x) for x in pw]) == k + 1
    print('realised', name, '- degree', k + 1, 'defects 1 and', k, '-', len(E), 'x', len(S), 'rational cross-squares, residues', [str(x) for x in rho])

realise([1, -3, 0, 1], [Q(0), Q(-4)], 'x^3-3x+1')
realise([2, 0, -4, 0, 1], [Q(0), Q(-1), Q(-2)], 'x^4-4x^2+2')
realise([-1, -1, 1], [Q(-1)], 'x^2-x-1')
# The pole choice of Section 5: theta = eta^2, smallest pole 0, the other poles rational squares.
realise([1, -3, 1], [Q(0)], 'x^2-3x+1 (theta = eta^2, eta^2 = eta+1)')
realise([-1, 9, -6, 1], [Q(1), Q(0)], 'x^3-6x^2+9x-1 (theta = eta^2, eta^3 = 3 eta+1)')
# The cubic of Section 9 has three real roots.
assert real_roots([1, -2, -3, 1]) == (3, True) and irreducible([1, -2, -3, 1])
# Controls for the two helpers: reducible inputs are rejected, interval counts are right.
assert not irreducible([2, -3, 1]) and not irreducible([4, 0, -5, 0, 1])
assert not irreducible([1, 2, 3, 2, 1]) and irreducible([1, 0, 0, 0, 1]) and irreducible([-2, 0, 1])
assert roots_above([4, 0, -5, 0, 1], Q(3, 2)) == 1 and roots_above([4, 0, -5, 0, 1], 0) == 2

# Section 7: rectangles (+-a,+-b) and (+-c,+-d). Cross-squares depend only on
# ac, bd and a^2+b^2+c^2+d^2; both evaluation ranks are four.
for a, b, c, d in [(Q(3, 2), Q(5, 7), Q(2, 3), Q(7, 5)), (Q(2), Q(1, 3), Q(1, 2), Q(3))]:
    A = [(sa * a, sb * b) for sa in (1, -1) for sb in (1, -1)]
    B = [(sc * c, sd * d) for sc in (1, -1) for sd in (1, -1)]
    S = a * a + b * b + c * c + d * d
    assert {(x - u) ** 2 + (y - v) ** 2 for x, y in A for u, v in B} == {S - 2*a*c - 2*b*d, S - 2*a*c + 2*b*d, S + 2*a*c - 2*b*d, S + 2*a*c + 2*b*d}
    assert rank([qrow(p) for p in A]) == 4 == rank([qrow(p) for p in B])
print('rectangles: ranks 4 and 4, cross-squares depend only on ac, bd and the sum of squares')

# Section 9: with the circle point x = 2q^2/s, y = 2pq/s, s = p^2+q^2, the cross-square
# times s^2 is the integer below. It is never a square modulo 16 unless p and q are both even.
squares = {a * a % 16 for a in range(16)}
for p in range(16):
    for q in range(16):
        if p % 2 == 0 and q % 2 == 0: continue
        s = p * p + q * q
        for u in (0, -2):
            for v in (0, -2):
                n = (6 + 2 * u) * s * s + 4 * p * p * q * q - 4 * q * q * (1 + u) * s - 4 * p * q * (1 + v) * s
                assert n % 16 not in squares
for p, q in [(1, 3), (2, 5), (-7, 4)]:           # the integer really is the numerator
    s = p * p + q * q; x = Q(2 * q * q, s); y = Q(2 * p * q, s)
    for u in (0, -2):
        for v in (0, -2):
            assert (6 + 2*u + y*y - 2*x*(1+u) - 2*y*(1+v)) * s * s == (6 + 2*u)*s*s + 4*p*p*q*q - 4*q*q*(1+u)*s - 4*p*q*(1+v)*s
print('cubic example: no cross-distance is rational (obstruction modulo 16)')
