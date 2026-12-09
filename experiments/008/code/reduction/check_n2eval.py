#!/usr/bin/env python3
"""
check_n2eval.py -- exact checks for Lemma 4.17 ((N2) in evaluated form) of the note
(Subsection 4.3, added in revision 5).  Python 3 standard library only; exact arithmetic over Q.

Notation of the note: E1 = p + i q, E2 = r + i s, R = rho + i sig, P = t^2 + h1 t + h0,
F_oo = P (t - conj E1)(t - conj E2), L = (t - E2)(t - i)^2; lambda = k1 + i k2 is a free complex
variable in [1].  In [2] and [3], H = Im[(t - conj R)^2 (F_oo + lambda L)] with
lambda = -F_oo(R)/L(R); to avoid the division, the polynomial
G = (t - conj R)^2 (F_oo(t) L(R) - F_oo(R) L(t)) = L(R) (t - conj R)^2 (F_oo + lambda L) is used, so
that G(x) conj(L(R)) - conj(G)(x) L(R) = L(R) conj(L(R)) 2i H(x) for every complex x
(conj(L(R)) = conj(L)(conj R)).  A(R) and B(R) are the polynomials of Lemma 4.17(iv), written in
calligraphic letters in the note.  Every check is an identity of polynomials in the real
variables; no hypothesis is used.

Usage: python3 check_n2eval.py
The last line is 'all checks passed (N/N)', and the exit status is 0 if and only if every check
passed.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpoly import (var, const, add, sub, smul, mul, deg_in, coeff_in, cadd, csub,  # noqa: E402
                   cmul, cconj, creal)

NV = 11
p, q, r, s, rho, sig, h1, h0, k1, k2, t = (var(j, NV) for j in range(NV))
IT = 10
ONE = const(1, NV)
ZERO = ({}, {})
I = ({}, ONE)
E1, E2, R, LAM = (p, q), (r, s), (rho, sig), (k1, k2)
Rb = cconj(R)

results = []


def check(name, ok):
    results.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name)
    sys.stdout.flush()


def lin(z):
    return csub(creal(t), z)


def cprod(*factors):
    out = (ONE, {})
    for f in factors:
        out = cmul(out, f)
    return out


def ceval_t(u, z):
    """the complex polynomial u with the complex value z substituted for t"""
    out = ZERO
    zpow = (ONE, {})
    for k in range(max(deg_in(u[0], IT), deg_in(u[1], IT)) + 1):
        out = cadd(out, cmul((coeff_in(u[0], IT, k), coeff_in(u[1], IT, k)), zpow))
        zpow = cmul(zpow, z)
    return out


P = add(add(mul(t, t), mul(h1, t)), h0)
Finf = cprod(creal(P), lin(cconj(E1)), lin(cconj(E2)))
L = cprod(lin(E2), lin(I), lin(I))

print('[1] Lemma 4.17(iii): the linear system in (eta_1, eta_0, lambda)')
sq = cprod(lin(Rb), lin(Rb))
dR = cprod(sq, lin(cconj(E1)), lin(cconj(E2)))[1]        # d_R = Im[(t - conj R)^2 (t - conj E1)(t - conj E2)]
MRL = cmul(sq, L)                                         # (t - conj R)^2 L
lhs = cmul(sq, cadd(Finf, cmul(LAM, L)))
diff = csub(lhs, cconj(lhs))
SYS = add(mul(P, dR), cmul(LAM, MRL)[1])
check('Im[(t - conj R)^2 (F_oo + lambda L)] = P d_R + Im(lambda (t - conj R)^2 L)',
      diff[0] == {} and sub(diff[1], smul(2, SYS)) == {})
check('(t - conj R)^2 L is monic of degree 5; d_R has degree 3 with t^3-coefficient 2 sig + q + s',
      coeff_in(MRL[0], IT, 5) == ONE and deg_in(MRL[0], IT) == 5 and deg_in(MRL[1], IT) <= 4
      and deg_in(dR, IT) == 3 and sub(coeff_in(dR, IT, 3), add(add(smul(2, sig), q), s)) == {})
check('the system has degree <= 5 in t, and its t^5-equation is Im(lambda) + 2 sig + q + s = 0',
      deg_in(SYS, IT) <= 5 and sub(coeff_in(SYS, IT, 5), add(add(add(k2, smul(2, sig)), q), s)) == {})

print('[2] Lemma 4.17(iv): the values of 2i H at E2 and at i')
LR, FR = ceval_t(L, R), ceval_t(Finf, R)
LbRb = cconj(LR)                                          # conj(L)(conj R)
G = cmul(sq, csub(cmul(Finf, LR), cmul(FR, L)))           # L(R) (t - conj R)^2 (F_oo + lambda L)
Gb = cconj(G)


def Pat(z):
    return ceval_t(creal(P), z)


def A_of():
    return csub(cprod(csub(E2, Rb), csub(E2, cconj(E1)), csub(Rb, cconj(E2)), cadd(Rb, I), cadd(Rb, I),
                      Pat(E2)),
                cprod(csub(E2, R), csub(E2, R), cadd(E2, I), cadd(E2, I), csub(Rb, E1), Pat(Rb)))


A = A_of()
four = creal(const(4, NV))
B = csub(csub(cprod(csub(I, Rb), csub(I, Rb), csub(I, cconj(E1)), csub(I, cconj(E2)), csub(Rb, cconj(E2)),
                    cadd(Rb, I), cadd(Rb, I), Pat(I)),
              cprod(csub(I, R), csub(I, R), csub(I, E1), csub(I, E2), csub(Rb, cconj(E2)), cadd(Rb, I),
                    cadd(Rb, I), Pat(I))),
         cprod(four, csub(I, R), csub(I, R), csub(I, cconj(E2)), csub(Rb, E1), csub(Rb, E2), Pat(Rb)))
twoiH_E2 = csub(cmul(ceval_t(G, E2), LbRb), cmul(ceval_t(Gb, E2), LR))    # = L(R) conj(L(R)) 2i H(E2)
twoiH_i = csub(cmul(ceval_t(G, I), LbRb), cmul(ceval_t(Gb, I), LR))       # = L(R) conj(L(R)) 2i H(i)
check('L(R) conj(L)(conj R) 2i H(E2) = L(R) (E2 - conj E2)(E2 - conj R) A(R)',
      csub(twoiH_E2, cprod(LR, csub(E2, cconj(E2)), csub(E2, Rb), A)) == ZERO)
check('L(R) conj(L)(conj R) 2i H(i) = L(R) B(R)', csub(twoiH_i, cmul(LR, B)) == ZERO)
check('2i H(R) = 0 for lambda = -F_oo(R)/L(R) (in the form G(R) conj(L)(conj R) - conj(G)(R) L(R) = 0)',
      csub(cmul(ceval_t(G, R), LbRb), cmul(ceval_t(Gb, R), LR)) == ZERO)

print('[3] negative control (must fail to match)')
A_bad = csub(cprod(csub(E2, Rb), csub(E2, cconj(E1)), csub(Rb, cconj(E2)), cadd(Rb, I), cadd(Rb, I),
                   Pat(E2)),
             cprod(csub(E2, R), csub(E2, R), cadd(E2, I), cadd(E2, I), csub(Rb, cconj(E1)), Pat(Rb)))
check('A(R) with (conj R - conj E1) in place of (conj R - E1) is rejected',
      csub(twoiH_E2, cprod(LR, csub(E2, cconj(E2)), csub(E2, Rb), A_bad)) != ZERO)

if all(results):
    print('all checks passed (%d/%d)' % (sum(results), len(results)))
    sys.exit(0)
print('SOME CHECK FAILED (%d/%d passed)' % (sum(results), len(results)))
sys.exit(1)
