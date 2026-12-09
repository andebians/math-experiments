#!/usr/bin/env python3
"""
check_n2red.py -- exact checks for Lemma 4.18 ((N2) under (N1)) of the note (Subsection 4.3, added
in revision 5): the conditions A(R) = 0, B(R) = 0 of Lemma 4.17 once (N1) holds.  A(R), B(R)
and the subscripts of Z_A, Z_B are written in calligraphic letters in the note, and Xi is the
polynomial written with the Greek capital Xi there.  Python 3 standard library only; exact
arithmetic over Q.

Variables (all real): E1 = p + i q, E2 = r + i s, R = rho + i sig, P = t^2 + h1 t + h0 (only its
values are used), kappa = k1 + i k2.  Complex polynomials are pairs (real part, imaginary part) of
polynomials over Q in these ten variables.  Every check is an identity of polynomials; no
hypothesis is used.

Usage: python3 check_n2red.py
The last line is 'all checks passed (N/N)', and the exit status is 0 if and only if every check
passed.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpoly import var, const, sub, subs, cadd, csub, cmul, cconj, creal  # noqa: E402

NV = 10
p, q, r, s, rho, sig, h1, h0, k1, k2 = (var(j, NV) for j in range(NV))
IR, IS = 2, 3
ONE = const(1, NV)
ZERO = ({}, {})
I = ({}, ONE)
E1, E2, R, K = (p, q), (r, s), (rho, sig), (k1, k2)
E1b, E2b, Rb, Kb = cconj(E1), cconj(E2), cconj(R), cconj(K)

results = []


def check(name, ok):
    results.append(bool(ok))
    print(('PASS ' if ok else 'FAIL ') + name)
    sys.stdout.flush()


def m(*xs):
    out = (ONE, {})
    for u in xs:
        out = cmul(out, u)
    return out


def sm(c, u):
    return cmul(creal(const(c, NV)), u)


def Pz(z):                 # P(z) for complex z (P is real, so conj(P) = P)
    return cadd(cadd(cmul(z, z), cmul(creal(h1), z)), creal(h0))


def Finf(z):               # F_oo(z) = P(z)(z - conj E1)(z - conj E2)
    return m(Pz(z), csub(z, E1b), csub(z, E2b))


def Finfb(z):              # conj(F_oo)(z) = P(z)(z - E1)(z - E2)
    return m(Pz(z), csub(z, E1), csub(z, E2))


def L(z):                  # L(z) = (z - E2)(z - i)^2
    return m(csub(z, E2), csub(z, I), csub(z, I))


def Lb(z):                 # conj(L)(z) = (z - conj E2)(z + i)^2
    return m(csub(z, E2b), cadd(z, I), cadd(z, I))


def F0(z):
    return cadd(Finf(z), cmul(K, L(z)))


def F0b(z):
    return cadd(Finfb(z), cmul(Kb, Lb(z)))


def Xi(z):                 # Xi(t) = F0(t)(t - conj E1) - conj(F0)(t)(t - E1), at t = z
    return csub(cmul(F0(z), csub(z, E1b)), cmul(F0b(z), csub(z, E1)))


print('[1] (N1) evaluated at E2 and at i')
N1E2 = csub(m(csub(E2, E1b), csub(E2, E1b), Pz(E2)), m(csub(E2, E1), Kb, cadd(E2, I), cadd(E2, I)))
Nn = csub(m(csub(I, E1), csub(I, E1), csub(I, E2)), m(csub(I, E1b), csub(I, E1b), csub(I, E2b)))
N1i = cadd(csub(ZERO, cmul(Pz(I), Nn)), sm(4, m(Kb, csub(I, E1), csub(I, E2b))))
check('Xi(E2) = (E2 - conj E2) N_E2', csub(Xi(E2), cmul(csub(E2, E2b), N1E2)) == ZERO)
check('Xi(i) = N_i = -P(i) N + 4 conj(kappa)(i - E1)(i - conj E2)', csub(Xi(I), N1i) == ZERO)

print('[2] A(R) and B(R) of Lemma 4.17 under (N1)')
A = csub(m(csub(E2, Rb), csub(E2, E1b), csub(Rb, E2b), cadd(Rb, I), cadd(Rb, I), Pz(E2)),
         m(csub(E2, R), csub(E2, R), cadd(E2, I), cadd(E2, I), csub(Rb, E1), Pz(Rb)))
D = csub(m(csub(I, Rb), csub(I, Rb), csub(I, E1b), csub(I, E2b)),
         m(csub(I, R), csub(I, R), csub(I, E1), csub(I, E2)))
B = csub(csub(m(csub(I, Rb), csub(I, Rb), csub(I, E1b), csub(I, E2b), csub(Rb, E2b), cadd(Rb, I),
                cadd(Rb, I), Pz(I)),
              m(csub(I, R), csub(I, R), csub(I, E1), csub(I, E2), csub(Rb, E2b), cadd(Rb, I), cadd(Rb, I),
                Pz(I))),
         sm(4, m(csub(I, R), csub(I, R), csub(I, E2b), csub(Rb, E1), csub(Rb, E2), Pz(Rb))))
check('B = P(i) conj(L)(conj R) D(R) - 4 (i - R)^2 (i - conj E2) conj(F_oo)(conj R)',
      csub(B, csub(m(Pz(I), Lb(Rb), D), sm(4, m(csub(I, R), csub(I, R), csub(I, E2b), Finfb(Rb)))))
      == ZERO)
# With U = 1 - conj(z(R)) = 1 - conj(F0)(conj R)/conj(F_oo)(conj R):  U F~ = -conj(kappa) L~.
check('conj(F_oo)(conj R) - conj(F0)(conj R) = -conj(kappa) conj(L)(conj R)',
      csub(csub(Finfb(Rb), F0b(Rb)), csub(ZERO, cmul(Kb, Lb(Rb)))) == ZERO)
ZA = csub(csub(ZERO, m(csub(E2, E1), csub(E2, Rb), csub(E2, Rb), Kb, Lb(Rb))),
          m(csub(E2, E1b), csub(E2, R), csub(E2, R), Finfb(Rb)))
ZB = csub(m(Nn, csub(I, R), csub(I, R), Finfb(Rb)), m(Kb, Lb(Rb), csub(I, E1), D))
check('(conj R - E2)(E2 - conj E1) A = (conj R - E2)(E2 - conj R) L~ N_E2 + (E2 + i)^2 Z_A',
      csub(m(csub(Rb, E2), csub(E2, E1b), A),
           cadd(m(csub(Rb, E2), csub(E2, Rb), Lb(Rb), N1E2), m(cadd(E2, I), cadd(E2, I), ZA))) == ZERO)
check('N B = -L~ D(R) N_i - 4 (i - conj E2) Z_B',
      csub(cmul(Nn, B), csub(csub(ZERO, m(Lb(Rb), D, N1i)), sm(4, cmul(csub(I, E2b), ZB)))) == ZERO)


def Q_of(E1_, E2_, R_):
    E1b_, E2b_, Rb_ = cconj(E1_), cconj(E2_), cconj(R_)
    N_ = csub(m(csub(I, E1_), csub(I, E1_), csub(I, E2_)), m(csub(I, E1b_), csub(I, E1b_), csub(I, E2b_)))
    D_ = csub(m(csub(I, Rb_), csub(I, Rb_), csub(I, E1b_), csub(I, E2b_)),
              m(csub(I, R_), csub(I, R_), csub(I, E1_), csub(I, E2_)))
    return cadd(m(csub(E2_, E1b_), csub(I, E1_), csub(E2_, R_), csub(E2_, R_), D_),
                m(csub(E2_, E1_), N_, csub(E2_, Rb_), csub(E2_, Rb_), csub(I, R_), csub(I, R_)))


Q = Q_of(E1, E2, R)
check('(E2 - E1)(E2 - conj R)^2 Z_B = (i - E1) D(R) Z_A + conj(F_oo)(conj R) Q(R)',
      csub(csub(m(csub(E2, E1), csub(E2, Rb), csub(E2, Rb), ZB), m(csub(I, E1), D, ZA)),
           cmul(Finfb(Rb), Q)) == ZERO)
check('Q involves only p, q, r, s, rho, sig (not P or kappa)',
      all(sum(k[6:]) == 0 for part in Q for k in part))

print('[3] the excluded case E2 = i (r = 0, s = 1)')
Q_i = tuple(subs(subs(part, IR, {}, NV), IS, ONE, NV) for part in Q)
check('for E2 = i the polynomial Q vanishes identically', Q_i == ZERO)

print('[4] negative controls (each must fail to match)')
A_bad = csub(m(csub(E2, Rb), csub(E2, E1b), csub(Rb, E2b), cadd(Rb, I), cadd(Rb, I), Pz(E2)),
             m(csub(E2, R), csub(E2, R), cadd(E2, I), cadd(E2, I), csub(Rb, E1b), Pz(Rb)))
ctrl1 = csub(m(csub(Rb, E2), csub(E2, E1b), A_bad),
             cadd(m(csub(Rb, E2), csub(E2, Rb), Lb(Rb), N1E2), m(cadd(E2, I), cadd(E2, I), ZA))) != ZERO
Q_bad = cadd(m(csub(E2, E1b), csub(I, E1), csub(E2, R), csub(E2, R), D),
             m(csub(E2, E1), Nn, csub(E2, R), csub(E2, Rb), csub(I, R), csub(I, R)))
ctrl2 = csub(csub(m(csub(E2, E1), csub(E2, Rb), csub(E2, Rb), ZB), m(csub(I, E1), D, ZA)),
             cmul(Finfb(Rb), Q_bad)) != ZERO
ctrl3 = tuple(subs(subs(part, IR, ONE, NV), IS, ONE, NV) for part in Q) != ZERO   # E2 = 1 + i
check('perturbed A and perturbed Q are rejected, and Q does not vanish identically for E2 = 1 + i',
      ctrl1 and ctrl2 and ctrl3)

if all(results):
    print('all checks passed (%d/%d)' % (sum(results), len(results)))
    sys.exit(0)
print('SOME CHECK FAILED (%d/%d passed)' % (sum(results), len(results)))
sys.exit(1)
