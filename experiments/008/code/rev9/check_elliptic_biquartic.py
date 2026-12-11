#!/usr/bin/env python3
"""Exact check of a curve of type II for seven anchors (revision 9 of the note).

The curve, found by the AI review of version 2 of the note on certXiv, is
    C:  F(z, w) = z^4 + w^4 + g(zw) = 0  in P^1 x P^1,
    g(t) = sqrt3 (t^4 - 1) - 4 sqrt2 (t^3 - t),   T = (sqrt6 + sqrt2)/2,  U = 1/T = (sqrt6 - sqrt2)/2,
with the eight marks (a, conj(a)), where a runs over the roots of (a^4 - T^2)(a^4 + U^2).
All checks except E7 (that is, E1-E6, E8 and the negative controls N) are exact, in the field
K = Q(sqrt2, sqrt3) with fractions.Fraction coefficients; E7 consists of numerical cross-checks
in floating point and is marked as such.

  E1  T^2 = 2 + sqrt3, U^2 = 2 - sqrt3, TU = 1; |a|^2 = T on the first four marks, U on the others.
  E2  On the vertical ruling z = a through a mark, with t = aw, F equals 2(t^2 - sqrt2 t - 1)^2 if
      a^4 = T^2 and -2(t^2 + sqrt2 t - 1)^2 if a^4 = -U^2; the double roots are t = T resp. U
      (the mark, as conj(a) = T/a resp. U/a) and t = -U resp. -T (the residual point).
      F(z, w) = F(w, z), so the horizontal rulings behave in the same way.
  E3  The discriminant of F with respect to w is kappa (z^4 - T^2)^3 (z^4 + U^2)^3 with
      kappa != 0, of the full degree 24.
  E4  No ruling z = c or w = c (c in P^1) lies on C, (inf, inf) is not on C, and the
      discriminant is not zero, so C has no multiple component.
  E5  F is invariant under (z, w) -> (iz, -iw); with t = zw, u = z^4 one has
      z^4 F = u^2 + g(t) u + t^4.  The discriminant g^2 - 4t^4 equals (t - T)^2 (t - U)^2 q(t)
      with q squarefree of degree 4.
  E6  The (2,2)-forms vanishing at the eight marks form a space of dimension one, spanned by
      (zw - T)(zw - U) = (zw)^2 - sqrt6 zw + 1.
  E8  The identities used in the proof by hand in the note: g'(T) = -4T, g''(T) = 12,
      g'(U) = 4U, g''(U) = -12; the gradient of F vanishes at the marks and the Hessian
      determinants there are 512 T^2 and 512 U^2; g + 2t^2 = (t - T)^2 (sqrt3 t^2 + 2U t + 3 - 2 sqrt3)
      and g - 2t^2 = (t - U)^2 (sqrt3 t^2 - 2T t - 3 - 2 sqrt3), with quadratic factors of
      discriminants 16 U^2, 16 T^2 and roots U/sqrt3, -sqrt3 U, sqrt3 T, -T/sqrt3, distinct from
      each other and from T, U; the fixed points of (z, w) -> (iz, -iw) are not on C; F(0, w) has
      no multiple root.
  N   negative controls: for two perturbations of g the exact checks E2 and E3 fail.
  E7  (numerical) the marks are singular points with non-degenerate Hessian; after the Moebius
      change z' = 1/(z - a8), w' = 1/(w - conj(a8)) the seven other marks give seven distinct
      anchors not on a line, and (z' - b)(w' - conj(b)) is a constant times
      (z - a)(w - conj(a)) / ((z - a8)(w - conj(a8))); x -> -x permutes the eight values without
      fixed points; C has the real point (e^{i pi/8}, e^{-i pi/8}), which is not a mark.

The note proves the Example by hand; E2, E5, E6 and E8 check the identities that its proof uses,
and E3 confirms the singularities by a second route.  In outline: by E2 and E3 each mark is an
ordinary node whose branches are transversal to both rulings, the residual point on each ruling
through a mark is a smooth point of simple tangency, and C has no other singular point and no
other ramification of either projection (the order of the discriminant at z = a is
2 delta + ramification, summed over the fibre).  By E5 every component of C maps onto the
quotient curve u^2 + g(t)u + t^4 = 0, whose normalisation has genus one, so every component has
genus at least one and both projection degrees at least two; C is irreducible, since otherwise it
would be the union of two smooth (2,2)-curves meeting in the eight nodes, both through all eight
marks, which E6 and E4 exclude.  Hence g_C = 9 - 8 = 1.  By E2, z^*(a) = X + Y + 2R and
w^*(conj a) = X + Y + 2R' at every mark, so after sending one mark a8 to infinity each of the
seven functions (z' - b)(w' - conj b) has even order everywhere: Sigma is empty, all eight
multiplicities are 2, and C is of type II for the seven anchors b.

Run with:  python3 -I -B check_elliptic_biquartic.py      (exit status 0 if every check passes)
Standard library only.
"""
from fractions import Fraction as Fr
import cmath
import itertools
import sys

# ---------------------------------------------------------------- the field K = Q(sqrt2, sqrt3)
# an element is (a, b, c, d) = a + b sqrt2 + c sqrt3 + d sqrt6


def K(a=0, b=0, c=0, d=0):
    return (Fr(a), Fr(b), Fr(c), Fr(d))


ZERO, ONE = K(), K(1)


def kadd(x, y):
    return tuple(p + q for p, q in zip(x, y))


def kneg(x):
    return tuple(-p for p in x)


def ksub(x, y):
    return kadd(x, kneg(y))


def kmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + 2 * b * f + 3 * c * g + 6 * d * h,
            a * f + b * e + 3 * c * h + 3 * d * g,
            a * g + c * e + 2 * b * h + 2 * d * f,
            a * h + d * e + b * g + c * f)


def kconj(x, s2, s3):
    a, b, c, d = x
    return (a, s2 * b, s3 * c, s2 * s3 * d)


def kinv(x):
    p = kmul(kmul(kconj(x, -1, 1), kconj(x, 1, -1)), kconj(x, -1, -1))
    n = kmul(x, p)
    assert n[1] == n[2] == n[3] == 0 and n[0] != 0, "norm must be a nonzero rational"
    return tuple(q / n[0] for q in p)


def kfloat(x):
    return (float(x[0]) + float(x[1]) * 2 ** 0.5 + float(x[2]) * 3 ** 0.5
            + float(x[3]) * 6 ** 0.5)


S2, S3, S6 = K(0, 1), K(0, 0, 1), K(0, 0, 0, 1)

# ---------------------------------------------------------------- polynomials over K
# a polynomial is a list of coefficients, index = degree; the zero polynomial is [ZERO]


def ptrim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == ZERO:
        p.pop()
    return p if p else [ZERO]


def padd(p, q):
    n = max(len(p), len(q))
    return ptrim([kadd(p[i] if i < len(p) else ZERO, q[i] if i < len(q) else ZERO)
                  for i in range(n)])


def psub(p, q):
    return padd(p, [kneg(c) for c in q])


def pmul(p, q):
    r = [ZERO] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x == ZERO:
            continue
        for j, y in enumerate(q):
            r[i + j] = kadd(r[i + j], kmul(x, y))
    return ptrim(r)


def pscale(c, p):
    return ptrim([kmul(c, x) for x in p])


def ppow(p, n):
    r = [ONE]
    for _ in range(n):
        r = pmul(r, p)
    return r


def pdeg(p):
    p = ptrim(p)
    return -1 if p == [ZERO] else len(p) - 1


def pdivmod(p, q):
    p, q = ptrim(p), ptrim(q)
    dq = pdeg(q)
    assert dq >= 0
    inv_lc = kinv(q[-1])
    quo = [ZERO] * max(1, len(p) - dq)
    r = p
    while pdeg(r) >= dq:
        k = pdeg(r) - dq
        c = kmul(r[-1], inv_lc)
        quo[k] = kadd(quo[k], c)
        r = psub(r, pmul([ZERO] * k + [c], q))
    return ptrim(quo), r


def pgcd(p, q):
    while pdeg(q) >= 0:
        p, q = q, pdivmod(p, q)[1]
    return p


def pderiv(p):
    return ptrim([kmul(K(i), p[i]) for i in range(1, len(p))] or [ZERO])


def peval(p, x):
    r = ZERO
    for c in reversed(p):
        r = kadd(kmul(r, x), c)
    return r


def X(n):  # the monomial of degree n
    return [ZERO] * n + [ONE]


# ---------------------------------------------------------------- linear algebra over K


def krank(rows):
    m = [list(r) for r in rows]
    rank, ncols = 0, len(m[0])
    for col in range(ncols):
        piv = next((r for r in range(rank, len(m)) if m[r][col] != ZERO), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = kinv(m[rank][col])
        m[rank] = [kmul(inv, x) for x in m[rank]]
        for r in range(len(m)):
            if r != rank and m[r][col] != ZERO:
                f = m[r][col]
                m[r] = [ksub(x, kmul(f, y)) for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


# ---------------------------------------------------------------- quartic discriminant


def quartic_disc(a, b, c, d, e):
    """Discriminant of a w^4 + b w^3 + c w^2 + d w + e; the coefficients are polynomials."""
    def t(k, *fs):
        r = [K(k)]
        for f in fs:
            r = pmul(r, f)
        return r
    terms = [t(256, a, a, a, e, e, e), t(-192, a, a, b, d, e, e), t(-128, a, a, c, c, e, e),
             t(144, a, a, c, d, d, e), t(-27, a, a, d, d, d, d), t(144, a, b, b, c, e, e),
             t(-6, a, b, b, d, d, e), t(-80, a, b, c, c, d, e), t(18, a, b, c, d, d, d),
             t(16, a, c, c, c, c, e), t(-4, a, c, c, c, d, d), t(-27, b, b, b, b, e, e),
             t(18, b, b, b, c, d, e), t(-4, b, b, b, d, d, d), t(-4, b, b, c, c, c, e),
             t(1, b, b, c, c, d, d)]
    r = [ZERO]
    for x in terms:
        r = padd(r, x)
    return r


# ---------------------------------------------------------------- the checks

FAILS = []


def check(name, ok, detail=""):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}{(': ' + detail) if detail else ''}")
    if not ok:
        FAILS.append(name)


def exact_core(g, T, U):
    """E2 and E3 for the curve z^4 + w^4 + g(zw) = 0; returns (restrictions ok, discriminant ok)."""
    T2, U2 = kmul(T, T), kmul(U, U)
    Fd = {(4, 0): ONE, (0, 4): ONE}
    for k, ck in enumerate(g):
        if ck != ZERO:
            Fd[(k, k)] = kadd(Fd.get((k, k), ZERO), ck)
    r1 = padd(padd([T2], pscale(U2, X(4))), g)
    r2 = padd(padd([kneg(U2)], pscale(kneg(T2), X(4))), g)
    m1, m2 = [K(-1), kneg(S2), ONE], [K(-1), S2, ONE]
    ok_restr = r1 == pscale(K(2), pmul(m1, m1)) and r2 == pscale(K(-2), pmul(m2, m2))
    cz = [ptrim([Fd.get((i, j), ZERO) for i in range(5)]) for j in (4, 3, 2, 1, 0)]
    disc = quartic_disc(*cz)
    target = pmul(ppow(padd([kneg(T2)], X(4)), 3), ppow(padd([U2], X(4)), 3))
    quo, rem = pdivmod(disc, target)
    return ok_restr, (pdeg(rem) < 0 and pdeg(quo) == 0)


def main():
    T = K(0, Fr(1, 2), 0, Fr(1, 2))
    U = K(0, Fr(-1, 2), 0, Fr(1, 2))
    T2, U2 = kmul(T, T), kmul(U, U)
    sq4 = kmul(K(4), S2)
    g = [kneg(S3), sq4, ZERO, kneg(sq4), S3]          # sqrt3 (t^4 - 1) - 4 sqrt2 (t^3 - t)
    # F as a dictionary {(i, j): coefficient of z^i w^j}, built from its definition
    Fd = {(4, 0): ONE, (0, 4): ONE}
    for k, ck in enumerate(g):
        if ck != ZERO:
            Fd[(k, k)] = kadd(Fd.get((k, k), ZERO), ck)

    def coeff_poly_in_z(j):       # coefficient of w^j, a polynomial in z
        return ptrim([Fd.get((i, j), ZERO) for i in range(5)])

    def coeff_poly_in_w(i):       # coefficient of z^i, a polynomial in w
        return ptrim([Fd.get((i, j), ZERO) for j in range(5)])

    # E1
    check("E1 T^2 = 2 + sqrt3, U^2 = 2 - sqrt3, TU = 1",
          T2 == K(2, 0, 1) and U2 == K(2, 0, -1) and kmul(T, U) == ONE)
    check("E1 T + U = sqrt6, T - U = sqrt2", kadd(T, U) == S6 and ksub(T, U) == S2)
    check("E1 F(z, w) = F(w, z)", all(Fd.get((j, i), ZERO) == c for (i, j), c in Fd.items()))

    # E2: F(a, t/a) = sum c_ij a^(i-j) t^j, and every monomial has i - j in {-4, 0, 4}
    check("E2 every monomial z^i w^j of F has i - j in {-4, 0, 4}",
          all(i - j in (-4, 0, 4) for (i, j) in Fd))

    def restriction(a4, a4inv):   # F(a, t/a) as a polynomial in t, given a^4 and a^-4
        r = [ZERO]
        for (i, j), cij in Fd.items():
            f = {4: a4, 0: ONE, -4: a4inv}[i - j]
            r = padd(r, pscale(kmul(cij, f), X(j)))
        return r
    r1 = restriction(T2, U2)                            # a^4 = T^2, a^-4 = U^2
    m1 = [K(-1), kneg(S2), ONE]                         # t^2 - sqrt2 t - 1
    check("E2 a^4 = T^2: F(a, t/a) = 2 (t^2 - sqrt2 t - 1)^2", r1 == pscale(K(2), pmul(m1, m1)))
    r2 = restriction(kneg(U2), kneg(T2))                # a^4 = -U^2, a^-4 = -T^2
    m2 = [K(-1), S2, ONE]                               # t^2 + sqrt2 t - 1
    check("E2 a^4 = -U^2: F(a, t/a) = -2 (t^2 + sqrt2 t - 1)^2", r2 == pscale(K(-2), pmul(m2, m2)))
    check("E2 roots: T and -U of the first factor, U and -T of the second, all distinct",
          peval(m1, T) == ZERO and peval(m1, kneg(U)) == ZERO and peval(m2, U) == ZERO
          and peval(m2, kneg(T)) == ZERO and T != kneg(U) and U != kneg(T))

    # E3: self-tests of the discriminant formula, then disc_w F
    st1 = quartic_disc([K(1)], [K(-10)], [K(35)], [K(-50)], [K(24)])   # roots 1, 2, 3, 4
    st2 = quartic_disc([K(2)], [K(-2)], [K(-14)], [K(2)], [K(12)])    # 2(w-1)(w+1)(w-3)(w+2)
    check("E3 self-tests of the quartic discriminant formula (144 and 2^6 * 240^2)",
          st1 == [K(144)] and st2 == [K(2 ** 6 * 240 ** 2)])
    a, b, c, d, e = (coeff_poly_in_z(j) for j in (4, 3, 2, 1, 0))
    disc = quartic_disc(a, b, c, d, e)
    target = pmul(ppow(padd([kneg(T2)], X(4)), 3), ppow(padd([U2], X(4)), 3))
    quo, rem = pdivmod(disc, target)
    check("E3 disc_w F = kappa (z^4 - T^2)^3 (z^4 + U^2)^3, kappa != 0, degree 24",
          pdeg(rem) < 0 and pdeg(quo) == 0 and quo[0] != ZERO and pdeg(disc) == 24,
          f"kappa = {kfloat(quo[0]):.6g}")
    base = pmul(padd([kneg(T2)], X(4)), padd([U2], X(4)))
    check("E3 the eight values a are distinct", pdeg(pgcd(base, pderiv(base))) == 0)

    # E4
    cg = [ZERO]
    for j in range(5):
        cg = pgcd(cg, coeff_poly_in_z(j)) if pdeg(cg) >= 0 else coeff_poly_in_z(j)
    check("E4 no ruling z = c, c finite, lies on C (the coefficients in w have no common zero)",
          pdeg(cg) == 0)
    check("E4 the ruling z = infinity is not on C (the coefficient of z^4 is not zero)",
          pdeg(coeff_poly_in_w(4)) >= 0)
    check("E4 the point (inf, inf) is not on C (the coefficient of z^4 w^4 is not zero)",
          Fd.get((4, 4), ZERO) != ZERO)
    check("E4 the discriminant is not zero, so C has no multiple component", pdeg(disc) >= 0)

    # E5
    check("E5 F is invariant under (z, w) -> (iz, -iw): i = j mod 4 for every monomial",
          all((i - j) % 4 == 0 for (i, j) in Fd))
    # z^4 F = sum c_ij t^j u^((i - j + 4)/4) with t = zw, u = z^4
    tu = {}
    for (i, j), cij in Fd.items():
        tu[(j, (i - j + 4) // 4)] = kadd(tu.get((j, (i - j + 4) // 4), ZERO), cij)
    expect = {(0, 2): ONE, (4, 0): ONE}
    for k, ck in enumerate(g):
        if ck != ZERO:
            expect[(k, 1)] = kadd(expect.get((k, 1), ZERO), ck)
    check("E5 z^4 F = u^2 + g(t) u + t^4 with t = zw, u = z^4",
          {k: v for k, v in tu.items() if v != ZERO} == expect)
    D = psub(pmul(g, g), pscale(K(4), X(4)))
    lin = lambda r: [kneg(r), ONE]
    q, rem = pdivmod(D, pmul(pmul(lin(T), lin(T)), pmul(lin(U), lin(U))))
    check("E5 g^2 - 4t^4 = (t - T)^2 (t - U)^2 q(t), deg q = 4", pdeg(rem) < 0 and pdeg(q) == 4)
    check("E5 q is squarefree (genus one quotient)", pdeg(pgcd(q, pderiv(q))) == 0)
    check("E5 g(1) = 0, so g^2 - 4t^4 < 0 at t = 1 (real points, see E7)", peval(g, ONE) == ZERO)

    # E6: H = sum h_ij z^i w^j (0 <= i, j <= 2) vanishes at (a, r/a) for the four roots of
    # a^4 = s  iff  x^2 H(x, r/x) = lambda (x^4 - s).  Unknowns h_ij (index 3i + j), lambda, lambda'.
    rows = []
    for blk, (r, s) in enumerate(((T, T2), (U, kneg(U2)))):
        rpow = [ONE, r, kmul(r, r)]
        for m in range(5):
            row = [ZERO] * 11
            for i in range(3):
                for j in range(3):
                    if i - j + 2 == m:
                        row[3 * i + j] = rpow[j]
            if m == 4:
                row[9 + blk] = K(-1)
            if m == 0:
                row[9 + blk] = s
            rows.append(row)
    rk = krank(rows)
    sol = [ZERO] * 11
    sol[0], sol[4], sol[8] = ONE, kneg(S6), ONE        # 1 - sqrt6 zw + (zw)^2, lambda = lambda' = 0

    def dot(row, vec):
        acc = ZERO
        for x, y in zip(row, vec):
            acc = kadd(acc, kmul(x, y))
        return acc
    check("E6 the (2,2)-forms through the eight marks form a space of dimension one",
          rk == 10, f"rank {rk} of 10 conditions in 11 unknowns")
    check("E6 it is spanned by (zw)^2 - sqrt6 zw + 1 = (zw - T)(zw - U)",
          all(dot(row, sol) == ZERO for row in rows))

    # E8: the identities used in the proof by hand in the note
    g1, g2 = pderiv(g), pderiv(pderiv(g))
    check("E8 g'(T) = -4T, g''(T) = 12, g'(U) = 4U, g''(U) = -12",
          peval(g1, T) == kneg(kmul(K(4), T)) and peval(g2, T) == K(12)
          and peval(g1, U) == kmul(K(4), U) and peval(g2, U) == K(-12))
    ok_grad, dets = True, []
    for t0, e4, c in ((T, T2, ONE), (U, kneg(U2), K(-1))):   # conj(e)^2 = c e^2 at the mark
        gp, gpp = peval(g1, t0), peval(g2, t0)
        # e^3 * dG/dw at (e, conj e) = 4 t0^3 + e^4 g'(t0), as conj(e) = t0 / e
        ok_grad = ok_grad and kadd(kmul(K(4), kmul(t0, kmul(t0, t0))), kmul(e4, gp)) == ZERO
        gzz_over_s = kadd(K(12), kmul(c, gpp))             # G_zz = s (12 + c g''), s = e^2
        gww_over_s = kadd(kmul(K(12), c), gpp)             # G_ww = s (12 c + g'')
        gzw = kadd(gp, kmul(t0, gpp))
        det = ksub(kmul(e4, kmul(gzz_over_s, gww_over_s)), kmul(gzw, gzw))
        dets.append(det == kmul(K(512), kmul(t0, t0)))
    check("E8 the partial derivatives of G vanish at the eight marks", ok_grad)
    check("E8 the Hessian determinants at the marks are 512 T^2 and 512 U^2", all(dets))
    q1 = [K(3, 0, -2), kmul(K(2), U), S3]                 # sqrt3 t^2 + 2U t + 3 - 2 sqrt3
    q2 = [K(-3, 0, -2), kneg(kmul(K(2), T)), S3]          # sqrt3 t^2 - 2T t - 3 - 2 sqrt3
    check("E8 g + 2t^2 = (t - T)^2 (sqrt3 t^2 + 2U t + 3 - 2 sqrt3)",
          padd(g, pscale(K(2), X(2))) == pmul(pmul(lin(T), lin(T)), q1))
    check("E8 g - 2t^2 = (t - U)^2 (sqrt3 t^2 - 2T t - 3 - 2 sqrt3)",
          psub(g, pscale(K(2), X(2))) == pmul(pmul(lin(U), lin(U)), q2))
    disc2 = lambda p: ksub(kmul(p[1], p[1]), kmul(K(4), kmul(p[2], p[0])))
    check("E8 the quadratic factors have the discriminants 16 U^2 and 16 T^2",
          disc2(q1) == kmul(K(16), U2) and disc2(q2) == kmul(K(16), T2))
    inv3 = kinv(S3)
    roots = [kmul(U, inv3), kneg(kmul(S3, U)), kmul(S3, T), kneg(kmul(T, inv3))]
    check("E8 their roots are U/sqrt3, -sqrt3 U and sqrt3 T, -T/sqrt3",
          peval(q1, roots[0]) == ZERO and peval(q1, roots[1]) == ZERO
          and peval(q2, roots[2]) == ZERO and peval(q2, roots[3]) == ZERO)
    six = roots + [T, U]
    check("E8 these four roots and T, U are six distinct numbers",
          all(x != y for x, y in itertools.combinations(six, 2)))
    check("E8 G(0,0) = -sqrt3; the coefficients of w^4, z^4, z^4 w^4 have constant terms 1, 1, sqrt3",
          Fd.get((0, 0), ZERO) == kneg(S3) and Fd.get((0, 4), ZERO) == ONE
          and Fd.get((4, 0), ZERO) == ONE and Fd.get((4, 4), ZERO) == S3)
    g0w = coeff_poly_in_w(0)                               # G(0, w) = w^4 - sqrt3
    check("E8 G(0, w) = w^4 - sqrt3 has no multiple root",
          g0w == padd([kneg(S3)], X(4)) and pdeg(pgcd(g0w, pderiv(g0w))) == 0)

    # E7: numerical cross-checks
    Tn, Un = kfloat(T), kfloat(U)
    marks = ([Tn ** 0.5 * 1j ** k for k in range(4)]
             + [Un ** 0.5 * cmath.exp(1j * cmath.pi / 4) * 1j ** k for k in range(4)])
    gn = lambda t: 3 ** 0.5 * (t ** 4 - 1) - 4 * 2 ** 0.5 * (t ** 3 - t)
    Fn = lambda z, w: z ** 4 + w ** 4 + gn(z * w)

    def grad_hess(z, w, h=1e-4):
        fz = (Fn(z + h, w) - Fn(z - h, w)) / (2 * h)
        fw = (Fn(z, w + h) - Fn(z, w - h)) / (2 * h)
        fzz = (Fn(z + h, w) - 2 * Fn(z, w) + Fn(z - h, w)) / h ** 2
        fww = (Fn(z, w + h) - 2 * Fn(z, w) + Fn(z, w - h)) / h ** 2
        fzw = (Fn(z + h, w + h) - Fn(z + h, w - h) - Fn(z - h, w + h) + Fn(z - h, w - h)) / (4 * h * h)
        return abs(fz) + abs(fw), abs(fzz * fww - fzw * fzw)
    worst_val = max(abs(Fn(m, m.conjugate())) for m in marks)
    gh = [grad_hess(m, m.conjugate()) for m in marks]
    check("E7 (numerical) the marks lie on C and are singular with non-degenerate Hessian",
          worst_val < 1e-10 and max(x for x, _ in gh) < 1e-6 and min(y for _, y in gh) > 1e-3,
          f"max |F| {worst_val:.1e}, max |grad| {max(x for x, _ in gh):.1e}, "
          f"min |Hessian| {min(y for _, y in gh):.3g}")
    a8 = marks[0]
    bs = [1 / (m - a8) for m in marks[1:]]
    dmin = min(abs(p - q) for p, q in itertools.combinations(bs, 2))
    area = max(abs(((q - p).conjugate() * (r - p)).imag) for p, q, r in itertools.combinations(bs, 3))
    check("E7 (numerical) the seven anchors b = 1/(a - a8) are distinct and not on a line",
          dmin > 1e-3 and area > 1e-3, f"min distance {dmin:.3g}, max |cross product| {area:.3g}")
    worst = 0.0
    for z, w in ((0.3 + 0.7j, -1.1 + 0.2j), (2.5 - 0.4j, 0.9 + 1.3j)):
        zp, wp = 1 / (z - a8), 1 / (w - a8.conjugate())
        for m, bb in zip(marks[1:], bs):
            lhs = (zp - bb) * (wp - bb.conjugate())
            rhs = (z - m) * (w - m.conjugate()) / ((z - a8) * (w - a8.conjugate()) * abs(m - a8) ** 2)
            worst = max(worst, abs(lhs - rhs))
    check("E7 (numerical) (z'-b)(w'-conj b) = (z-a)(w-conj a)/((z-a8)(w-conj a8)|a-a8|^2)",
          worst < 1e-12, f"max deviation {worst:.1e}")
    perm_ok = all(min(abs(-m - n) for n in marks) < 1e-12 for m in marks) and min(abs(m) for m in marks) > 0
    check("E7 (numerical) x -> -x permutes the eight values without fixed points (pairing position)",
          perm_ok)
    zr = cmath.exp(1j * cmath.pi / 8)
    check("E7 (numerical) (e^{i pi/8}, e^{-i pi/8}) is a real point of C and not a mark",
          abs(Fn(zr, zr.conjugate())) < 1e-12 and min(abs(zr - m) for m in marks) > 0.1)

    # N: negative controls; perturbed curves must fail the exact core checks E2 and E3
    check("N  the exact core reproduces E2 and E3 for g", exact_core(g, T, U) == (True, True))
    for label, gp in (("sqrt3 (t^4 - 1) replaced by (sqrt3 + 1/10)(t^4 - 1)",
                       [kneg(kadd(S3, K(Fr(1, 10)))), sq4, ZERO, kneg(sq4), kadd(S3, K(Fr(1, 10)))]),
                      ("-4 sqrt2 (t^3 - t) replaced by -4 sqrt3 (t^3 - t)",
                       [kneg(S3), kmul(K(4), S3), ZERO, kneg(kmul(K(4), S3)), S3])):
        res = exact_core(gp, T, U)
        check(f"N  control ({label}): E2 and E3 fail", res == (False, False), f"result {res}")

    print()
    if FAILS:
        print(f"RESULT: {len(FAILS)} check(s) FAILED: {FAILS}")
        return 1
    print("RESULT: all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
