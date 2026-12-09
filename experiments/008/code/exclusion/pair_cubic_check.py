"""Floating-point sanity checks of the relations on the cubic of pairs used in the proof of
Theorem 4.22 (Subsection 4.4 of the note, added in revision 6).  They prove nothing; the proof does
not use them.  Python 3 standard library only; deterministic examples, no searches.  The program
prints ALL AS PREDICTED and exits with status 0 if every check behaves as predicted, and exits with
status 1 otherwise.

Points of P^2 = Sym^2 P^1: the pair {t,u} is the coefficient vector (1, -(t+u), t*u) of the form
(X - tY)(X - uY), the pair {t, oo} is (0, 1, -t), and a quadratic q2 t^2 + q1 t + q0 with roots
X, Y gives (q2, q1, q0).

Checks, for a map z of degree four with simple ramification:
  C1  the six residual pairs of the ramification points lie on a conic (by Lemma 4.21 they are
      the points {R_k,R_k} (+) e, and their sum is O);
  C2  control: five residual pairs and another point of E do not;
  C3  for each ramification point R_k: the nine points {T_b,T_c}, {R_k,R_k} and the residual
      pairs of the other five ramification points are a cubic section (predicted sum O);
  C4  the nine points {T_b,T_c}, {D_1,D_2} and the residual pairs of the other five are not
      (predicted sum {B_1,B_2} (-) u_k, where u_k is the residual pair of R_k; not O, as the
      values of z at the members of these two pairs differ);
Decision rule: the determinant predicted to vanish (C1, C3) must be at least 1e5 times smaller than
its control (C2, C4) computed from the same map; the absolute sizes depend on the conditioning of
the example.
A cubic section test: the 10 x 10 determinant of cubic monomials at the nine points and one fixed
point off E is zero iff the nine points lie on a second cubic.  That the fixed point is off E is
checked for each map (C0).
"""
import cmath

def trim(p):
    p = list(p)
    while len(p) > 1 and abs(p[-1]) == 0:
        p.pop()
    return p

def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])

def pscale(a, c):
    return trim([c * x for x in a])

def pmul(a, b):
    r = [0j] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return trim(r)

def pder(a):
    return trim([k * a[k] for k in range(1, len(a))]) if len(a) > 1 else [0j]

def pev(a, x):
    s = 0j
    for c in reversed(a):
        s = s * x + c
    return s

def fromroots(rs, lead=1):
    p = [complex(lead)]
    for r in rs:
        p = pmul(p, [-r, 1])
    return p

def divlin(a, r):
    """quotient of a by (t - r), remainder discarded"""
    n = len(a) - 1
    q = [0j] * n
    acc = 0j
    for k in range(n, 0, -1):
        acc = acc * r + a[k]
        q[k - 1] = acc
    return trim(q)

def roots(a):
    """all roots of a (Aberth iteration, deterministic start, Newton polish)"""
    a = trim([complex(c) for c in a])
    n = len(a) - 1
    rad = 1 + max(abs(c / a[-1]) for c in a[:-1])
    z = [rad * 0.7 * cmath.exp(2j * cmath.pi * (k + 0.25) / n) for k in range(n)]
    da = pder(a)
    for _ in range(500):
        mx = 0
        for k in range(n):
            f = pev(a, z[k]); g = pev(da, z[k])
            if g == 0:
                continue
            ratio = f / g
            s = sum(1 / (z[k] - z[j]) for j in range(n) if j != k)
            w = ratio / (1 - ratio * s)
            z[k] -= w
            mx = max(mx, abs(w))
        if mx < 1e-15:
            break
    for k in range(n):
        for _ in range(5):
            g = pev(da, z[k])
            if g != 0:
                z[k] -= pev(a, z[k]) / g
    return z

def det(m):
    m = [row[:] for row in m]
    n = len(m); d = 1 + 0j
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(m[r][c]))
        if abs(m[piv][c]) == 0:
            return 0j
        if piv != c:
            m[c], m[piv] = m[piv], m[c]; d = -d
        d *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            for k in range(c, n):
                m[r][k] -= f * m[c][k]
    return d

def unit(v):
    s = sum(abs(x) ** 2 for x in v) ** 0.5
    return [x / s for x in v]

def pair(t, u):
    if u is None:
        return [0j, 1 + 0j, -t]
    return [1 + 0j, -(t + u), t * u]

def mono(p, deg):
    x, y, w = unit(p)
    out = []
    for i in range(deg, -1, -1):
        for j in range(deg - i, -1, -1):
            out.append(x ** i * y ** j * w ** (deg - i - j))
    return unit(out)

def conic_det(pts):
    return abs(det([mono(p, 2) for p in pts]))

OFF = [1 + 0j, 0.31 - 0.47j, -0.83 + 0.29j]   # a fixed point of P^2, checked to be off E below

def cubic_section_det(pts):
    assert len(pts) == 9
    return abs(det([mono(p, 3) for p in pts] + [mono(OFF, 3)]))

class Map:
    def __init__(self, F0, Finf):
        self.F0, self.Finf = trim(F0), trim(Finf)
        self.Wr = padd(pmul(pder(self.F0), self.Finf), pscale(pmul(self.F0, pder(self.Finf)), -1))
    def z(self, t):
        return pev(self.F0, t) / pev(self.Finf, t)
    def residual(self, R):
        """the residual quadratic (F0 - z(R) Finf)/(t - R)^2, as [q2, q1, q0] and low degree first;
        no coefficient is dropped, so that a residual pair containing oo is (0, q1, q0)"""
        a = self.z(R)
        F0 = self.F0 + [0j] * (5 - len(self.F0))
        Fi = self.Finf + [0j] * (5 - len(self.Finf))
        q = [x - a * y for x, y in zip(F0, Fi)]
        for _ in range(2):              # divide by (t - R) twice, remainder discarded
            n = len(q) - 1
            out = [0j] * n
            acc = 0j
            for k in range(n, 0, -1):
                acc = acc * R + q[k]
                out[k - 1] = acc
            q = out
        return [q[2], q[1], q[0]], q

def report(name, zero_val, nonzero_val):
    """the value predicted to vanish must be at least 1e5 times smaller than its control"""
    ratio = zero_val / nonzero_val
    ok = ratio < 1e-5
    print('  %-48s %.2e  vs %.2e  ratio %.1e  %s' % (name, zero_val, nonzero_val, ratio, 'ok' if ok else 'UNEXPECTED'))
    return ok

def run(label, M, Ts, Ds, Bs, crit=None):
    print(label)
    if crit is None:
        crit = roots(M.Wr)
    print('  ramification points:', len(crit), ' max |Wr(R)| = %.1e' % max(abs(pev(M.Wr, R)) for R in crit))
    res = [M.residual(R)[0] for R in crit]
    good = True
    t, u = roots([OFF[2], OFF[1], OFF[0]])
    off_dist = abs(M.z(t) - M.z(u))
    print('  C0 fixed point {t,u} off E: |z(t) - z(u)| = %.3f  %s' % (off_dist, 'ok' if off_dist > 1e-3 else 'UNEXPECTED'))
    good &= off_dist > 1e-3
    good &= report('C1 six residual pairs vs C2 control (conic)', conic_det(res),
                   conic_det(res[:5] + [pair(Ts[0], Ts[1])]))
    tp = [pair(Ts[0], Ts[1]), pair(Ts[0], Ts[2]), pair(Ts[1], Ts[2])]
    dp = pair(Ds[0], Ds[1])
    for k in range(len(crit)):
        others = [res[j] for j in range(len(crit)) if j != k]
        good &= report('C3 vs C4, k=%d (cubic section)' % k,
                       cubic_section_det(tp + [pair(crit[k], crit[k])] + others),
                       cubic_section_det(tp + [dp] + others))
    return good


# ---------------------------------------------------------------------------------------------
# (N) the normal form of Proposition 4.14 with an actual solution of (N1)
from fractions import Fraction as Fr
from itertools import permutations

def qp_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def qp_mul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def kc_matrix(p, q, r, s):
    """(K | c) of Lemma 4.15(a); entries are polynomials in q (lists, low degree first)"""
    c = lambda x: [Fr(x)]
    Q = [Fr(0), Fr(1)]
    lin = lambda a0, a1: [Fr(a0), Fr(a1)]                      # a0 + a1*q
    d2 = lin(s, 2); d1 = lin(-2 * p * s, -2 * (p + r))
    d0 = [Fr(p * p * s), Fr(2 * p * r), Fr(-s)]                  # (p^2-q^2)s + 2pqr
    return [[c(0), c(0), c(0), c(1), d2],
            [d2, c(0), lin(-s - 2, 1), c(-(p + r)), d1],
            [d1, d2, lin(p * s + 2 * p + 2 * r, -r), lin(p * r - 2 * s - 1, s + 2), d0],
            [d0, d1, lin(s - 2 * p * r, -1 - 2 * s), lin(2 * p * s + p + r, -2 * r), c(0)],
            [c(0), d0, lin(-p * s, r), lin(-p * r, -s), c(0)]]

def qp_det(m):
    n = len(m); tot = [Fr(0)]
    for perm in permutations(range(n)):
        sign = 1
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    sign = -sign
        term = [Fr(sign)]
        for i in range(n):
            term = qp_mul(term, m[i][perm[i]])
        tot = qp_add(tot, term)
    return tot

def solve_ls(K, rhs):
    """least squares solution of K x = rhs (real 5 x 4), via normal equations"""
    n = len(K[0])
    A = [[sum(K[k][i] * K[k][j] for k in range(len(K))) for j in range(n)] for i in range(n)]
    b = [sum(K[k][i] * rhs[k] for k in range(len(K))) for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        A[c], A[piv] = A[piv], A[c]; b[c], b[piv] = b[piv], b[c]
        for r in range(n):
            if r != c:
                f = A[r][c] / A[c][c]
                for k in range(c, n):
                    A[r][k] -= f * A[c][k]
                b[r] -= f * b[c]
    return [b[i] / A[i][i] for i in range(n)]

def normal_form_case(p, r, s):
    phi = qp_det(kc_matrix(p, None, r, s))
    qs = [q.real for q in roots([complex(c) for c in phi]) if abs(q.imag) < 1e-9 and abs(q) > 1e-6]
    good = True
    for q in sorted(qs):
        E1 = complex(p, q); E2 = complex(r, s)
        d2 = 2 * q + s; d1 = -2 * (p * q + p * s + q * r); d0 = (p * p - q * q) * s + 2 * p * q * r
        K = [[0, 0, 0, 1], [d2, 0, q - s - 2, -(p + r)], [d1, d2, p * s - q * r + 2 * p + 2 * r, p * r + q * s + 2 * q - 2 * s - 1],
             [d0, d1, s - q - 2 * p * r - 2 * q * s, 2 * p * s - 2 * q * r + p + r], [0, d0, q * r - p * s, -(p * r + q * s)]]
        cvec = [d2, d1, d0, 0, 0]
        eta1, eta0, k1, k2 = solve_ls(K, [-x for x in cvec])
        resid = max(abs(sum(K[i][j] * v for j, v in enumerate((eta1, eta0, k1, k2))) + cvec[i]) for i in range(5))
        kap = complex(k1, k2)
        P = [complex(eta0), complex(eta1), 1 + 0j]
        Finf = pmul(P, fromroots([E1.conjugate(), E2.conjugate()]))
        L = fromroots([E2, 1j, 1j])
        F0 = padd(Finf, pscale(L, kap))
        FT = divlin(F0, E1)
        Ts = roots(FT); Ds = roots(P)
        M = Map(F0, Finf)
        crit = roots(M.Wr)
        ki = min(range(len(crit)), key=lambda k: abs(crit[k] - 1j))
        print('(N) p=%s r=%s s=%s  root q=%.12f  linear residual %.1e  |F0(E1)| %.1e  max|Im F_T| %.1e'
              % (p, r, s, q, resid, abs(pev(F0, E1)), max(abs(c.imag) for c in FT)))
        print('    eta1=%.6f eta0=%.6f kappa=%.6f%+.6fi  ramification point nearest to i: %.1e away'
              % (eta1, eta0, k1, k2, abs(crit[ki] - 1j)))
        zs = [M.z(R) for j, R in enumerate(crit) if j != ki]
        vals = [0j, 1 + 0j] + zs
        sep = min(abs(a - b) for i, a in enumerate(vals) for b in vals[i + 1:])
        cop = min(abs(a - b) for a in roots(F0) for b in roots(Finf))
        print('    min distance among 0, 1, z(R_j): %.3f   min distance roots F0/Finf: %.3f' % (sep, cop))
        for j, R in enumerate(crit):
            if j == ki:
                continue
            _, qq = M.residual(R)
            print('    R = %+.5f%+.5fi   (N2) residuals |Im(q1/q2)| = %.3e, |Im(q0/q2)| = %.3e'
                  % (R.real, R.imag, abs((qq[1] / qq[2]).imag), abs((qq[0] / qq[2]).imag)))
        good &= run('    checks for this solution (B = {conj E1, conj E2}, R_k = i is k=%d)' % ki,
                    M, Ts, Ds, [E1.conjugate(), E2.conjugate()], crit=crit)
    return good

if __name__ == '__main__':
    allgood = True
    # (G) a generic map: fibre over 0 = {A, T1, T2, T3}, fibre over oo = {D1, D2, B1, B2}
    A = 0.3 + 1.1j; Ts = [-1.2 + 0j, 0.4 + 0.5j, 1.7 - 0.3j]
    Ds = [0.8 + 0.9j, -0.6 - 1.3j]; Bs = [1.4 + 0.6j, -1.1 + 0.2j]
    M = Map(fromroots([A] + Ts, lead=2), fromroots(Ds + Bs))
    allgood &= run('(G) generic map of degree four', M, Ts, Ds, Bs)
    allgood &= normal_form_case(-3, 1, 1)
    print('ALL AS PREDICTED' if allgood else 'SOME CHECK FAILED')
    raise SystemExit(0 if allgood else 1)
