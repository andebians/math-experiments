#!/usr/bin/env python3
"""
check_n1.py -- exact checks for Lemma 4.15 ((N1) as a linear system), Lemma 4.16(c) (the case
E2 = i) and the degree of Wr used in Corollary 4.19 of the note (Subsection 4.3, added in
revision 5).  Python 3 standard library only; all arithmetic is exact (polynomials over Q).

Notation of the note: E1 = p + i q, E2 = r + i s, P = t^2 + h1 t + h0 (h1 = eta_1, h0 = eta_0),
kappa = k1 + i k2, F_oo = P (t - conj E1)(t - conj E2), L = (t - E2)(t - i)^2, F0 = F_oo + kappa L,
d = Im[(t - conj E1)^2 (t - conj E2)], M = (t - conj E1)(t - E2)(t - i)^2 = M_R + i M_I, and
(K|c) is the augmented matrix of Lemma 4.15(a) (K is written in a sans-serif font in the note).
A complex polynomial is a pair (real part, imaginary part) of polynomials over Q in the real
variables p, q, r, s, h1, h0, k1, k2, t, x, y.  Every check is an identity of polynomials; no
hypothesis on the variables is used.

Usage: python3 check_n1.py
The last line is 'all checks passed (N/N)', and the exit status is 0 if and only if every check
passed.
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpoly import (var, const, add, sub, neg, smul, mul, pw, deg_in, coeff_in, subs,  # noqa: E402
                   total_deg, det, divexact, cadd, csub, cmul, cconj, creal)

NV = 11
p, q, r, s, h1, h0, k1, k2, t, x, y = (var(j, NV) for j in range(NV))
IR, IS, IT, IX, IY = 2, 3, 8, 9, 10          # indices of the variables r, s, t, x, y
ONE = const(1, NV)
ZERO = ({}, {})
I = ({}, ONE)
E1, E2, K = (p, q), (r, s), (k1, k2)

results = []


def check(name, ok):
    results.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name)
    sys.stdout.flush()


def lin(z, v=t):
    """v - z for a complex number z and a real variable v"""
    return csub(creal(v), z)


def cprod(*factors):
    out = (ONE, {})
    for f in factors:
        out = cmul(out, f)
    return out


def dpoly(a, j):
    """partial derivative of the polynomial a with respect to variable j"""
    out = {}
    for k, v in a.items():
        if k[j]:
            kk = list(k)
            kk[j] -= 1
            out[tuple(kk)] = out.get(tuple(kk), 0) + v * k[j]
    return {k: v for k, v in out.items() if v != 0}


def cderiv(u):
    """derivative with respect to t of a complex polynomial"""
    return (dpoly(u[0], IT), dpoly(u[1], IT))


def ceval_t(u, z):
    """the complex polynomial u with the complex value z substituted for t"""
    out = ZERO
    zpow = (ONE, {})
    for k in range(max(deg_in(u[0], IT), deg_in(u[1], IT)) + 1):
        out = cadd(out, cmul((coeff_in(u[0], IT, k), coeff_in(u[1], IT, k)), zpow))
        zpow = cmul(zpow, z)
    return out


def at_E2_i(u):
    """substitute E2 = i, that is r = 0 and s = 1, in a complex polynomial"""
    return tuple(subs(subs(part, IR, {}, NV), IS, ONE, NV) for part in u)


P = add(add(mul(t, t), mul(h1, t)), h0)
Finf = cprod(creal(P), lin(cconj(E1)), lin(cconj(E2)))
L = cprod(lin(E2), lin(I), lin(I))
F0 = cadd(Finf, cmul(K, L))
M = cprod(lin(cconj(E1)), lin(E2), lin(I), lin(I))
MR, MI = M
d = cprod(lin(cconj(E1)), lin(cconj(E1)), lin(cconj(E2)))[1]      # the imaginary part
d2 = add(smul(2, q), s)
d1 = smul(-2, add(add(mul(p, q), mul(p, s)), mul(q, r)))
d0 = add(mul(sub(mul(p, p), mul(q, q)), s), smul(2, mul(mul(p, q), r)))

print('[1] Lemma 4.15(a): (N1) as a linear system')
lhs = cmul(lin(cconj(E1)), F0)
diff = csub(lhs, cconj(lhs))                       # 2i Im[(t - conj E1) F0]
imKM = cmul(K, M)[1]
check('Im[(t - conj E1) F0] = P d + Im(kappa M)',
      diff[0] == {} and sub(diff[1], smul(2, add(mul(P, d), imKM))) == {})
check('Im(kappa M) = k1 M_I + k2 M_R', sub(imKM, add(mul(k1, MI), mul(k2, MR))) == {})
check('d = (2q+s) t^2 - 2(pq+ps+qr) t + (p^2-q^2) s + 2pqr',
      sub(d, add(add(mul(d2, pw(t, 2, NV)), mul(d1, t)), d0)) == {})
o = ONE
PRINTED = [  # (K | c) as printed in Lemma 4.15(a); rows t^4..t^0; columns eta_1, eta_0, kappa_1, kappa_2, c
    [{}, {}, {}, o, d2],
    [d2, {}, sub(sub(q, s), smul(2, o)), neg(add(p, r)), d1],
    [d1, d2, add(sub(mul(p, s), mul(q, r)), add(smul(2, p), smul(2, r))),
     add(add(add(mul(p, r), mul(q, s)), sub(smul(2, q), smul(2, s))), neg(o)), d0],
    [d0, d1, sub(sub(s, q), add(smul(2, mul(p, r)), smul(2, mul(q, s)))),
     add(sub(smul(2, mul(p, s)), smul(2, mul(q, r))), add(p, r)), {}],
    [{}, d0, sub(mul(q, r), mul(p, s)), neg(add(mul(p, r), mul(q, s))), {}]]
SYSTEM = add(mul(P, d), add(mul(k1, MI), mul(k2, MR)))


def matches(rows):
    ok = deg_in(SYSTEM, IT) <= 4
    for row, k in zip(rows, range(4, -1, -1)):
        rhs = add(add(add(add(mul(row[0], h1), mul(row[1], h0)), mul(row[2], k1)), mul(row[3], k2)),
                  row[4])
        ok = ok and sub(coeff_in(SYSTEM, IT, k), rhs) == {}
    return ok


check('P d + k1 M_I + k2 M_R has degree <= 4 in t, and its coefficients of t^4..t^0 are '
      'K x + c with the printed matrix (K | c)', matches(PRINTED))

print('[2] Lemma 4.15(b): kappa_2 = -(2q+s), and d is not 0 when q is not 0')
check('M is monic of degree 4 (t^4-coefficient of M_R is 1, M_I has degree <= 3)',
      coeff_in(MR, IT, 4) == ONE and deg_in(MR, IT) == 4 and deg_in(MI, IT) <= 3)
check('the t^4-coefficient of P d + k1 M_I + k2 M_R is k2 + 2q + s',
      sub(coeff_in(SYSTEM, IT, 4), add(k2, d2)) == {})
minus2q = neg(smul(2, q))
check('with s = -2q: d_1 = -2q (r - p)',
      sub(subs(d1, IS, minus2q, NV), smul(-2, mul(q, sub(r, p)))) == {})
check('with s = -2q and r = p: d_0 = 2 q^3',
      sub(subs(subs(d0, IS, minus2q, NV), IR, p, NV), smul(2, pw(q, 3, NV))) == {})

print('[3] Lemma 4.15(d): the determinant Phi = det(K|c) and its Bezoutian form')
Phi = det(PRINTED, NV)
Phi8 = divexact(divexact(Phi, q, NV), s, NV)
in_pqrs = all(sum(k[4:]) == 0 for k in Phi8)
integral = all(Fraction(v).denominator == 1 for v in Phi8.values())
check('Phi = q s Phi_8 with Phi_8 in Z[p,q,r,s] of total degree 8 with 97 terms',
      sub(Phi, mul(mul(q, s), Phi8)) == {} and in_pqrs and integral and total_deg(Phi8) == 8
      and len(Phi8) == 97)
Mx = cprod(lin(cconj(E1), x), lin(E2, x), lin(I, x), lin(I, x))
My = cprod(lin(cconj(E1), y), lin(E2, y), lin(I, y), lin(I, y))
num = csub(cmul(Mx, cconj(My)), cmul(cconj(Mx), My))   # M(x) conj(M)(y) - conj(M)(x) M(y)
Bxy = smul(Fraction(1, 2), divexact(num[1], sub(x, y), NV))   # num / (2i (x - y))


def to_sym(f):
    """write a polynomial f, symmetric in x and y, as sum B_ab (x+y)^a (xy)^b; return {(a,b): B_ab}"""
    res = {}
    f = dict(f)
    while f:
        a = max(k[IX] for k in f)
        b = max(k[IY] for k in f if k[IX] == a)
        if a < b:
            raise ValueError('not symmetric')
        c = {}
        for k, v in f.items():
            if k[IX] == a and k[IY] == b:
                kk = list(k)
                kk[IX] = kk[IY] = 0
                c[tuple(kk)] = v
        f = sub(f, mul(c, mul(pw(mul(x, y), b, NV), pw(add(x, y), a - b, NV))))
        res[(a - b, b)] = add(res.get((a - b, b), {}), c)
    return res


Bab = to_sym(Bxy)
back = {}
for (a, b), c in Bab.items():
    back = add(back, mul(c, mul(pw(add(x, y), a, NV), pw(mul(x, y), b, NV))))
check('M(x) conj(M)(y) - conj(M)(x) M(y) = 2i (x - y) sum_{a+b<=3} B_ab (x+y)^a (xy)^b, '
      'B_ab in Q[p,q,r,s]',
      num[0] == {} and sub(num[1], smul(2, mul(sub(x, y), back))) == {}
      and all(a + b <= 3 for a, b in Bab) and all(sum(k[4:]) == 0 for c in Bab.values() for k in c))
total = {}
for (a, b), c in Bab.items():
    total = add(total, mul(c, mul(mul(pw(neg(d1), a, NV), pw(d0, b, NV)), pw(d2, 3 - a - b, NV))))
check('Phi = sum B_ab (2(pq+ps+qr))^a ((p^2-q^2)s+2pqr)^b (2q+s)^(3-a-b)', sub(total, Phi) == {})

print('[4] Lemma 4.16(c) and Corollary 4.19: the polynomial Wr = F0\' F_oo - F0 F_oo\'')
W = csub(cmul(cderiv(L), Finf), cmul(L, cderiv(Finf)))          # L' F_oo - L F_oo'
Wr = csub(cmul(cderiv(F0), Finf), cmul(F0, cderiv(Finf)))
check("Wr = kappa (L' F_oo - L F_oo')", csub(Wr, cmul(K, W)) == ZERO)
check("L' F_oo - L F_oo' has degree 6 in t with leading coefficient -1",
      deg_in(W[0], IT) == 6 and deg_in(W[1], IT) <= 5 and coeff_in(W[0], IT, 6) == const(-1, NV))
check("L' F_oo - L F_oo' vanishes at t = i (so t - i divides Wr)", ceval_t(W, I) == ZERO)
Finf_i = at_E2_i(Finf)
rhs_i = cmul(cprod(lin(I), lin(I)),
             csub(cmul(creal(const(3, NV)), Finf_i), cmul(lin(I), cderiv(Finf_i))))
check("for E2 = i: L = (t - i)^3 and L' F_oo - L F_oo' = (t - i)^2 (3 F_oo - (t - i) F_oo')",
      csub(at_E2_i(L), cprod(lin(I), lin(I), lin(I))) == ZERO and csub(at_E2_i(W), rhs_i) == ZERO)

print('[5] negative controls (each must fail to match)')
bad_rows = [row[:] for row in PRINTED]
bad_rows[1][2] = sub(sub(q, s), smul(-2, o))     # q - s + 2 instead of q - s - 2
bad_total = {}
for (a, b), c in Bab.items():
    bad_total = add(bad_total, mul(c, mul(mul(pw(d1, a, NV), pw(d0, b, NV)), pw(d2, 3 - a - b, NV))))
check('a perturbed matrix entry, and the Bezoutian form with d_1 in place of -d_1, are rejected',
      not matches(bad_rows) and sub(bad_total, Phi) != {})

if all(results):
    print('all checks passed (%d/%d)' % (sum(results), len(results)))
    sys.exit(0)
print('SOME CHECK FAILED (%d/%d passed)' % (sum(results), len(results)))
sys.exit(1)
