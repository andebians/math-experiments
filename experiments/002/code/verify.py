#!/usr/bin/env python3
"""
verify.py -- minimal stand-alone verifier for

    "Infinitely many squarefree volumes with nonunique minimum-surface integral boxes".

Python 3 standard library only; exact integer / rational arithmetic throughout; no input files
needed.  Typical run time: well under a minute.  Exit status 0 iff every check passes.

    python3 verify.py                  # all checks
    python3 verify.py --members FILE   # additionally brute-force every "s u" pair listed in FILE

What is checked (numbers of statements refer to the note, note.tex / note.pdf):

  [1] Section 3: Lemma 3.1 (as identities between polynomials in the nine matrix entries, and
      identity (3.2) for random rational matrices), Proposition 3.2 (also for random rational
      parameters), the four identities (3.8) and the identical tie  F(rows) = F(columns);
      formula (3.9).
  [2] Table 1 and Lemma 4.1: the nine forms are primitive and pairwise non-proportional; on the
      closed cone  s >= 1, -494 s <= 100 u <= 96 s  they are positive and strictly ordered as
      stated; L12 + L13 = 364 s (used for injectivity in Section 5).
  [3] Section 5, local conditions: for every prime p some residue class avoids all nine forms
      (complete argument + brute-force confirmation for p < 3000); beta_2 = 128.
  [4] Lemma 4.2 (boxes with a side carrying at most two primes): the constants of the proof.
  [5] Proposition 4.3, certificate A (coefficient signs): for ALL 3^9 = 19683 assignments of the
      nine forms to three sides, exactly the 12 labellings of rows/columns tie, and every other
      assignment has strictly larger half-surface on the whole cone.
  [6] Proposition 4.3, certificate B (Sturm sequences, a different method): the 278 balanced
      partitions and the 36 seven-form products, by exact real-root counting on [-4.94, 0.96].
  [7] Example 2.4 and Section 8: all integer points of the cone with s <= 320 and nine prime
      values, each verified by brute force over ALL divisor triples; the member of least volume.
  [8] Cross-check of the brute-force routine on volumes published by other authors (n0, the
      volume N of pull request #8687 and its row/column structure) and on n1 and the
      eleven-prime squarefree example of Section 8.
  [9] Lemma 6.1 (dimension lift): exhaustive test on small cases, on both sides of the threshold.
 [10] Remark 4.4 and the proof of Theorem 2.1: the two factorisations that bound the sector, and
      the ray 3u = -8s; the remark on the boundary ray u/s = 53/55 in the second question of
      Section 8.
 [11] Small numerical constants of Sections 5 and 6; and, if the files ../note.tex and
      ../lean/BoxFamily/Main.lean are present, that the Lean statement printed in the note is
      the statement of `main_theorem` in the Lean source (up to white space) and that the
      checksums of the Lean sources printed in the note are those of the files.

Nothing here is a formal proof in the sense of Lean; it is a re-computation, independent of
Lean, of every finite computation the note relies on.  (The script was written by the same AI
system as the note.)  The Lean development proves [1], [2] (distinctness),
[5] and the instance (282,-275) of [7] in the kernel.
"""
import itertools
import os
import random
import re
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt

# --------------------------------------------------------------------------------------------
# Data
# --------------------------------------------------------------------------------------------
FORMS = [(1367, 59), (277, 1), (87, -1),      # L_j(s,u) = m_j*s + b_j*u, 3x3 matrix, row-major
         (107, -1), (1877, 65), (193, 1),
         (238, 1), (61, -1), (2273, 71)]
LO, HI = Fr(-494, 100), Fr(96, 100)           # cone: s >= 1 and LO*s <= u <= HI*s
ROWS = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
COLS = [(0, 3, 6), (1, 4, 7), (2, 5, 8)]
FULL = (1 << 9) - 1

RESULTS = []


def check(label, ok, detail=""):
    RESULTS.append((label, bool(ok)))
    print(("PASS  " if ok else "FAIL  ") + label + (("   [" + detail + "]") if detail else ""))
    return ok


def mask(idx):
    m = 0
    for j in idx:
        m |= 1 << j
    return m


ROWMASKS = frozenset(mask(r) for r in ROWS)
COLMASKS = frozenset(mask(c) for c in COLS)


# --------------------------------------------------------------------------------------------
# Small exact tools
# --------------------------------------------------------------------------------------------
def conv(p, q):
    """product of two coefficient lists (univariate, or homogeneous bivariate of fixed degree)"""
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def psub(p, q):
    return padd(p, [-c for c in q])


def subset_products(linear):
    """prod[mask] = product of linear[j] over the bits j of mask"""
    prod = [None] * (1 << 9)
    prod[0] = [1]
    for m in range(1, 1 << 9):
        low = (m & -m).bit_length() - 1
        prod[m] = conv(prod[m & (m - 1)], linear[low])
    return prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(fact):
    ds = [1]
    for p, e in fact.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def minimal_3boxes(fact):
    """All 3-boxes a<=b<=c with abc=n by brute force over divisor pairs.
    Returns (minimum half-surface, sorted list of minimisers, second smallest half-surface)."""
    n = 1
    for p, e in fact.items():
        n *= p ** e
    ds = divisors(fact)
    best, second, arg = None, None, []
    for a in ds:
        if a * a * a > n:
            break
        na = n // a
        for b in ds:
            if b < a:
                continue
            if b * b > na:
                break
            if na % b:
                continue
            c = na // b
            f = a * b + b * c + a * c
            if best is None or f < best:
                best, second, arg = f, best, [(a, b, c)]
            elif f == best:
                arg.append((a, b, c))
            elif second is None or f < second:
                second = f
    return best, sorted(arg), second


def values(s, u):
    return [m * s + b * u for m, b in FORMS]


def in_cone(s, u):
    return s >= 1 and -494 * s <= 100 * u <= 96 * s


# --------------------------------------------------------------------------------------------
# [1] identities, as polynomial identities in (s,u): a binary form of degree d that vanishes
#     at d+1 points (1,u), u = 0..d, and has no other monomials, is zero.  We expand exactly.
# --------------------------------------------------------------------------------------------
def biv(m, b):
    return {(1, 0): m, (0, 1): b}            # m*s + b*u as {(deg_s,deg_u): coeff}


def bmul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + a * b
    return r


def badd(p, q, sign=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + sign * v
    return {k: v for k, v in r.items() if v != 0}


def bprod(idx):
    r = {(0, 0): 1}
    for j in idx:
        r = bmul(r, biv(*FORMS[j]))
    return r


def lemma31():
    """Lemma 3.1.  Entries x11..x33 are numbered 0..8 row by row.  With z_i the numerator of
    zeta_i (so zeta_i = z_i / x_ii) and c_i = (x23*x32, x13*x31, x12*x21)_i the lemma follows from
        e_i - d_i = x_ii * z_i      and      d_i * e_i * c_i = x_ii^2 * Omega,
    because then 1/d_i - 1/e_i = (e_i - d_i)/(d_i e_i) = zeta_i * c_i / Omega.  Both are checked
    as identities between polynomials in the nine entries (dictionaries exponent vector -> coeff)."""
    def mono(*idx):
        e = [0] * 9
        for j in idx:
            e[j] += 1
        return {tuple(e): 1}

    def mmul(p, q):
        r = {}
        for a, x in p.items():
            for b, y in q.items():
                k = tuple(i + j for i, j in zip(a, b))
                r[k] = r.get(k, 0) + x * y
        return {k: v for k, v in r.items() if v}

    def msub(p, q):
        r = dict(p)
        for k, v in q.items():
            r[k] = r.get(k, 0) - v
        return {k: v for k, v in r.items() if v}

    d = [mono(*r) for r in ROWS]
    e = [mono(*c) for c in COLS]
    omega = mono(1, 2, 3, 5, 6, 7)
    z = [msub(mono(3, 6), mono(1, 2)), msub(mono(1, 7), mono(3, 5)), msub(mono(2, 5), mono(6, 7))]
    comp = [mono(5, 7), mono(2, 6), mono(1, 3)]
    diag = [0, 4, 8]
    ok = True
    for i in range(3):
        ok &= msub(e[i], d[i]) == mmul(mono(diag[i]), z[i])
        ok &= mmul(mmul(d[i], e[i]), comp[i]) == mmul(mono(diag[i], diag[i]), omega)
    check("[1] Lemma 3.1: e_i - d_i = zeta_i x_ii^2 and d_i e_i c_i = x_ii^2 Omega as identities in "
          "the nine entries (together they give (3.2))", ok)
    rnd = random.Random(31)
    ok = True
    for _ in range(200):
        x = [Fr(rnd.randint(1, 60), rnd.randint(1, 9)) for _ in range(9)]
        n = Fr(1)
        for v in x:
            n *= v
        dd = [x[a] * x[b] * x[c] for a, b, c in ROWS]
        ee = [x[a] * x[b] * x[c] for a, b, c in COLS]
        om = x[1] * x[2] * x[3] * x[5] * x[6] * x[7]
        ze = [(x[3] * x[6] - x[1] * x[2]) / x[0], (x[1] * x[7] - x[3] * x[5]) / x[4],
              (x[2] * x[5] - x[6] * x[7]) / x[8]]
        lhs = n * sum(1 / v for v in dd) - n * sum(1 / v for v in ee)
        rhs = n / om * (ze[0] * x[5] * x[7] + ze[1] * x[2] * x[6] + ze[2] * x[1] * x[3])
        ok &= lhs == rhs and all(ee[i] - dd[i] == ze[i] * x[4 * i] ** 2 for i in range(3))
    check("[1] Lemma 3.1: identity (3.2) for 200 random positive rational matrices", ok)


def section1():
    lemma31()
    L = [biv(m, b) for m, b in FORMS]
    L11, L12, L13, L21, L22, L23, L31, L32, L33 = L
    S = {(1, 0): 1}
    i1 = badd(badd(bmul(L21, L31), bmul(L12, L13), -1), bmul(S, L11), -1)
    i2 = badd(badd(bmul(L21, L23), bmul(L12, L32), -1), bmul({(1, 0): 2}, L22), -1)
    i3 = badd(badd(bmul(L13, L23), bmul(L31, L32), -1), bmul(S, L33), -1)
    i4 = badd(badd(bmul(L12, L21), bmul(L23, L32)), bmul({(0, 0): 2}, bmul(L13, L31)), -1)
    check("[1] (I1) L21*L31 - L12*L13 = s*L11", i1 == {})
    check("[1] (I2) L21*L23 - L12*L32 = 2s*L22", i2 == {})
    check("[1] (I3) L13*L23 - L31*L32 = s*L33", i3 == {})
    check("[1] (I4) L12*L21 + L23*L32 = 2*L13*L31", i4 == {})

    def F(parts):
        tot = {}
        for k in range(3):
            others = [j for q, part in enumerate(parts) if q != k for j in part]
            tot = badd(tot, bprod(others))
        return tot
    check("[1] F(rows) = F(columns) identically in (s,u)", badd(F(ROWS), F(COLS), -1) == {})
    # e_i - d_i = lambda_i * s * L_ii^2 with lambda = (1,-2,1)
    ok = True
    for i, lam in enumerate((1, -2, 1)):
        diff = badd(bprod(COLS[i]), bprod(ROWS[i]), -1)
        rhs = bmul({(1, 0): lam}, bmul(L[4 * i], L[4 * i]))
        ok &= badd(diff, rhs, -1) == {}
    check("[1] e_i - d_i = (1,-2,1)_i * s * L_ii^2", ok)

    # Proposition 3.2: the family is the case (a,b,c,d,e,f) = (277,87,107,193,238,61) ...
    def prop32(a, b, c, d, e, f):
        x = {(1, 2): (a, 1), (1, 3): (b, -1), (2, 1): (c, -1), (2, 3): (d, 1), (3, 1): (e, 1),
             (3, 2): (f, -1),
             (1, 1): (c * e - a * b, a - b + c - e),
             (2, 2): (Fr(c * d - a * f, 2), Fr(a + c - d - f, 2)),
             (3, 3): (b * d - e * f, b - d + e - f)}
        return [x[(i, j)] for i in (1, 2, 3) for j in (1, 2, 3)]

    def ties(forms):
        X = [biv(m, b) for m, b in forms]
        x11, x12, x13, x21, x22, x23, x31, x32, x33 = X
        S1 = {(1, 0): 1}
        ids = [badd(badd(bmul(x21, x31), bmul(x12, x13), -1), bmul(S1, x11), -1),
               badd(badd(bmul(x21, x23), bmul(x12, x32), -1), bmul({(1, 0): 2}, x22), -1),
               badd(badd(bmul(x13, x23), bmul(x31, x32), -1), bmul(S1, x33), -1),
               badd(badd(bmul(x12, x21), bmul(x23, x32)), bmul({(0, 0): 2}, bmul(x13, x31)), -1)]

        def prod_of(idx):
            r = {(0, 0): 1}
            for j in idx:
                r = bmul(r, X[j])
            return r

        def Fp(parts):
            tot = {}
            for k in range(3):
                tot = badd(tot, prod_of([j for q, part in enumerate(parts) if q != k for j in part]))
            return tot
        return all(i == {} for i in ids) and badd(Fp(ROWS), Fp(COLS), -1) == {}

    a, b, c, d, e, f = 277, 87, 107, 193, 238, 61
    check("[1] Proposition 3.2: (a,..,f) = (277,87,107,193,238,61) satisfies (3.3) and gives the "
          "matrix (2.1)",
          a * c + d * f == 2 * b * e == 41412 and c + f + 2 * e == a + d + 2 * b == 644
          and [(Fr(m), Fr(bb)) for m, bb in prop32(a, b, c, d, e, f)]
          == [(Fr(m), Fr(bb)) for m, bb in FORMS])
    rnd = random.Random(20261208)
    ok = True
    trials = 0
    while trials < 200:
        a, b, d, f = [Fr(rnd.randint(-60, 60), rnd.randint(1, 9)) for _ in range(4)]
        if a + b == 0:
            continue
        e = (a * a + a * d + 2 * a * b - a * f + d * f) / (2 * (a + b))     # Remark 3.3
        c = a + d + 2 * b - f - 2 * e
        ok &= a * c + d * f == 2 * b * e and c + f + 2 * e == a + d + 2 * b
        ok &= ties(prop32(a, b, c, d, e, f))
        trials += 1
    check("[1] Proposition 3.2 and Remark 3.3 for 200 random rational parameter sets "
          "(identities (3.4)-(3.7) and the tie, as polynomial identities)", ok)


# --------------------------------------------------------------------------------------------
# [2] primitivity, non-proportionality, positivity and distinctness on the cone
# --------------------------------------------------------------------------------------------
def section2():
    check("[2] every form has coprime coefficients", all(gcd(m, abs(b)) == 1 for m, b in FORMS))
    dets = [FORMS[i][0] * FORMS[j][1] - FORMS[j][0] * FORMS[i][1]
            for i in range(9) for j in range(i + 1, 9)]
    check("[2] the nine forms are pairwise non-proportional (36 determinants nonzero)",
          all(d != 0 for d in dets))
    # a linear function of t = u/s on [LO,HI] is positive iff positive at both end points
    ends = [(m + b * LO, m + b * HI) for m, b in FORMS]
    check("[2] all forms positive on the closed cone", all(x > 0 and y > 0 for x, y in ends),
          "min over cone of L_j/s = %s" % min(min(x, y) for x, y in ends))
    ok = True
    for i in range(9):
        for j in range(i + 1, 9):
            dlo, dhi = ends[i][0] - ends[j][0], ends[i][1] - ends[j][1]
            ok &= (dlo > 0 and dhi > 0) or (dlo < 0 and dhi < 0)
    check("[2] the nine forms are pairwise distinct on the closed cone (36 pairs)", ok)
    # Table 1 and Lemma 4.1 exactly as printed in the note (order: L32 L13 L21 L23 L31 L12 L11 L22 L33)
    order = [7, 2, 3, 5, 6, 1, 0, 4, 8]
    row_lo = ["65.94", "91.94", "111.94", "188.06", "233.06", "272.06", "1075.54", "1555.90",
              "1922.26"]
    row_hi = ["60.04", "86.04", "106.04", "193.96", "238.96", "277.96", "1423.64", "1939.40",
              "2341.16"]
    tab_ok = all(ends[j][0] == Fr(x) and ends[j][1] == Fr(y)
                 for j, x, y in zip(order, row_lo, row_hi))
    inc = all(ends[order[i]][0] < ends[order[i + 1]][0] and ends[order[i]][1] < ends[order[i + 1]][1]
              for i in range(8))
    check("[2] Table 1 as printed; both rows strictly increasing; all entries in (60, 2342)",
          tab_ok and inc and all(60 < v < 2342 for e2 in ends for v in e2))
    check("[2] L12 + L13 = 364 s and L12 - 277 s = u (injectivity of (s,u) -> n, Section 5)",
          FORMS[1][0] + FORMS[2][0] == 364 and FORMS[1][1] + FORMS[2][1] == 0
          and FORMS[1] == (277, 1))
    ratios = [Fr(m, b) for m, b in FORMS]
    check("[2] the nine ratios m/b as printed in Section 5 are pairwise different",
          len(set(ratios)) == 9 and Fr(1367, 59) < 24 < Fr(1877, 65) < 29 < 32 < Fr(2273, 71))


# --------------------------------------------------------------------------------------------
# [3] local conditions
# --------------------------------------------------------------------------------------------
def section3():
    pm, pb = set(), set()
    for m, b in FORMS:
        pm |= set(prime_factors(m))
        pb |= set(prime_factors(abs(b)))
    # (s,u)=(1,0): values m_j, bad only for p in pm.  (s,u)=(0,1): values b_j, bad only for p in pb.
    check("[3] primes dividing some m_j and primes dividing some b_j are disjoint",
          not (pm & pb), "pm=%s pb=%s" % (sorted(pm), sorted(pb)))
    ok = True
    for p in range(2, 3000):
        if not is_prime(p):
            continue
        good = sum(1 for s in range(p) for u in range(p)
                   if all((m * s + b * u) % p for m, b in FORMS)) if p < 60 else None
        wit = (1, 0) if p not in pm else (0, 1)
        ok &= all((m * wit[0] + b * wit[1]) % p for m, b in FORMS)
        if good is not None:
            ok &= good > 0
    check("[3] an admissible residue class exists for every prime p < 3000 (brute force)", ok)
    check("[3] the two sets of primes are as printed in Section 5",
          sorted(pm) == [2, 3, 7, 17, 29, 61, 107, 193, 277, 1367, 1877, 2273]
          and sorted(pb) == [5, 13, 59, 71]
          and all(is_prime(q) for q in (1367, 277, 107, 1877, 193, 61, 2273)))
    good2 = [(s, u) for s in range(2) for u in range(2) if all((m * s + b * u) % 2 for m, b in FORMS)]
    check("[3] mod 2 the forms are all odd exactly for s even, u odd; beta_2 = 128 (Remark 5.2)",
          good2 == [(0, 1)] and Fr(1, 4) / Fr(1, 2) ** 9 == 128)


# --------------------------------------------------------------------------------------------
# [4] Lemma 4.2: a side with at most two primes
# --------------------------------------------------------------------------------------------
def section4():
    lo = [min(m + b * LO, m + b * HI) for m, b in FORMS]
    hi = [max(m + b * LO, m + b * HI) for m, b in FORMS]
    dmin = [lo[r[0]] * lo[r[1]] * lo[r[2]] for r in ROWS]       # d_i >= dmin_i * s^3
    top = sorted(hi)[-2:]
    U = top[0] * top[1]                                         # a side with <= 2 primes is <= U*s^2
    ratio = (1 / U) / sum(1 / d for d in dmin)                  # co-product / F(rows) >= ratio * s
    check("[4] Lemma 4.2: (product of the other two sides) / F(rows) >= c*s with c > 1",
          ratio > 1 and min(lo) >= 1,
          "c = %.6f, two largest sup-values %s, %s" % (float(ratio), float(top[0]), float(top[1])))
    # the rounded constants used in the printed proof of Lemma 4.2
    paper = (dmin[0] > Fr(251, 100) * 10 ** 7 and dmin[1] > Fr(310, 100) * 10 ** 7
             and dmin[2] > Fr(268, 100) * 10 ** 7
             and Fr(100, 251) + Fr(100, 310) + Fr(100, 268) < Fr(11, 10)      # sum 1/d_i < 1.1e-7/s^3
             and top == [Fr("1939.40"), Fr("2341.16")] and U < Fr(455, 100) * 10 ** 6
             and 1 / (Fr(455, 100) * 10 ** 6) > 2 * Fr(1, 10 ** 7))            # n/D > 2e-7 n/s^2
    check("[4] Lemma 4.2: the rounded constants printed in the proof "
          "(2.51e7, 3.10e7, 2.68e7; 1.1e-7; 4.55e6; 2e-7)", paper)
    return lo


# --------------------------------------------------------------------------------------------
# [5] certificate A: coefficient signs in the coordinates A = 100u+494s >= 0, B = 96s-100u >= 0
#     59000*(m s + b u) = P*A + Q*B with P = 100m+96b, Q = 100m-494b; A + B = 590 s.
#     A homogeneous polynomial in (A,B) with all coefficients > 0 is > 0 for A,B >= 0, A+B > 0.
#     Coefficient lists are indexed by the power of A.
# --------------------------------------------------------------------------------------------
def section5():
    PQ = [(100 * m + 96 * b, 100 * m - 494 * b) for m, b in FORMS]
    check("[5] 59000*L_j = P_j*A + Q_j*B (as identities) and all P_j, Q_j > 0",
          all(494 * P + 96 * Q == 59000 * m and 100 * (P - Q) == 59000 * b and P > 0 and Q > 0
              for (P, Q), (m, b) in zip(PQ, FORMS)))
    prod = subset_products([[Q, P] for P, Q in PQ])
    R = [0] * 7
    for r in ROWS:
        R = padd(R, prod[FULL ^ mask(r)])
    special = unbalanced = balanced_strict = 0
    bad = []
    margin = None
    cmin = cmax = None
    for pi in itertools.product(range(3), repeat=9):
        side = [0, 0, 0]
        for j, k in enumerate(pi):
            side[k] |= 1 << j
        sizes = [bin(x).count("1") for x in side]
        if min(sizes) <= 2:
            # the product of the other two sides alone beats F(rows): compare
            # prod_{l not on side k} (59000 L_l)  with  (100A+100B)^(d-6) * 59000^6 F(rows),
            # where 100A+100B = 59000 s >= 59000.
            k = sizes.index(min(sizes))
            G = prod[FULL ^ side[k]]
            Rh = R
            for _ in range(len(G) - 1 - 6):
                Rh = conv(Rh, [100, 100])
            ok = len(G) == len(Rh) and all(g > r for g, r in zip(G, Rh))
            unbalanced += 1
        else:
            Fp = [0] * 7
            for k in range(3):
                Fp = padd(Fp, prod[FULL ^ side[k]])
            fs = frozenset(side)
            if fs == ROWMASKS or fs == COLMASKS:
                ok = Fp == R
                special += 1
            else:
                D = psub(Fp, R)
                ok = all(c > 0 for c in D)
                balanced_strict += 1
                cmin = min(D) if cmin is None else min(cmin, min(D))
                cmax = max(D) if cmax is None else max(cmax, max(D))
                # relative margin at the two boundary rays (A=0 or B=0), for information only
                for c, r in ((D[0], R[0]), (D[6], R[6])):
                    q = Fr(c, r)
                    margin = q if margin is None or q < margin else margin
        if not ok:
            bad.append(pi)
    check("[5] certificate A: all 19683 assignments pass", not bad,
          "special(ties)=%d, unbalanced=%d, balanced strict=%d, failures=%d; "
          "least relative gap on the boundary rays = %.3e"
          % (special, unbalanced, balanced_strict, len(bad), float(margin)))
    check("[5] counts: 12 special, 18003 unbalanced, 1668 balanced non-special",
          (special, unbalanced, balanced_strict) == (12, 18003, 1668))
    check("[5] size of the coefficients c_m(pi) as stated after Proposition 4.3",
          5.2e21 < cmin < 5.3e21 and 1.1e30 < cmax < 1.2e30,
          "min %d, max %d" % (cmin, cmax))


# --------------------------------------------------------------------------------------------
# [6] certificate B: Sturm sequences in t = u/s on [LO, HI]  (independent of certificate A)
# --------------------------------------------------------------------------------------------
def pdivmod_rem(a, b):
    a = a[:]
    while len(a) >= len(b) and any(a):
        q = a[-1] / b[-1]
        sh = len(a) - len(b)
        for i, c in enumerate(b):
            a[i + sh] -= q * c
        a.pop()
    while a and a[-1] == 0:
        a.pop()
    return a


def peval(p, x):
    r = Fr(0)
    for c in reversed(p):
        r = r * x + c
    return r


def sturm_no_root(p, lo, hi):
    """True iff p (exact rational coefficients, nonzero at lo and hi) has no real root in [lo,hi]."""
    p = [Fr(c) for c in p]
    while p and p[-1] == 0:
        p.pop()
    if len(p) <= 1:
        return bool(p)
    chain = [p, [i * c for i, c in enumerate(p)][1:]]
    while len(chain[-1]) > 1:
        r = pdivmod_rem(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-c for c in r])

    def var(x):
        signs = [v for v in (peval(q, x) for q in chain) if v != 0]
        return sum(1 for a, b in zip(signs, signs[1:]) if (a > 0) != (b > 0))
    if peval(p, lo) == 0 or peval(p, hi) == 0:
        return False
    return var(lo) - var(hi) == 0


def section6():
    prod = subset_products([[m, b] for m, b in FORMS])      # polynomials in t: m + b t
    fR = [0] * 7
    for r in ROWS:
        fR = padd(fR, prod[FULL ^ mask(r)])
    mid = (LO + HI) / 2
    n_bal = n_tie = 0
    ok = True
    rest0 = list(range(1, 9))
    for pair0 in itertools.combinations(rest0, 2):
        b0 = (0,) + pair0
        rest1 = [j for j in rest0 if j not in pair0]
        for pair1 in itertools.combinations(rest1[1:], 2):
            b1 = (rest1[0],) + pair1
            b2 = tuple(j for j in rest1 if j not in b1)
            parts = frozenset((mask(b0), mask(b1), mask(b2)))
            f = [0] * 7
            for mk in parts:
                f = padd(f, prod[FULL ^ mk])
            g = psub(f, fR)
            n_bal += 1
            if parts == ROWMASKS or parts == COLMASKS:
                ok &= not any(g)
                n_tie += 1
            else:
                ok &= peval(g, mid) > 0 and peval(g, LO) > 0 and peval(g, HI) > 0 \
                    and sturm_no_root(g, LO, HI)
    check("[6] certificate B: 280 balanced partitions, 2 identical ties, 278 strictly larger on "
          "[-4.94, 0.96] (Sturm)", ok and n_bal == 280 and n_tie == 2)
    ok = True
    for i, j in itertools.combinations(range(9), 2):
        g = psub(prod[FULL ^ mask((i, j))], fR)              # degree 7 minus degree 6
        ok &= peval(g, mid) > 0 and peval(g, LO) > 0 and peval(g, HI) > 0 \
            and sturm_no_root(g, LO, HI)
    check("[6] certificate B: each of the 36 seven-form products exceeds F(rows)/s^6 on "
          "[-4.94, 0.96] (Sturm)", ok)


# --------------------------------------------------------------------------------------------
# [7] explicit members
# --------------------------------------------------------------------------------------------
def brute_member(s, u):
    v = values(s, u)
    if not (in_cone(s, u) and all(is_prime(x) for x in v) and len(set(v)) == 9):
        return None
    n = 1
    for x in v:
        n *= x
    best, arg, second = minimal_3boxes({x: 1 for x in v})
    rows = tuple(sorted(v[a] * v[b] * v[c] for a, b, c in ROWS))
    cols = tuple(sorted(v[a] * v[b] * v[c] for a, b, c in COLS))
    ok = arg == sorted([rows, cols]) and rows != cols and second > best
    return ok, n, best, second, rows, cols


def section7(lo, extra_file):
    members = []
    for s in range(1, 321):
        umin = -((494 * s) // 100)
        umax = (96 * s) // 100
        for u in range(umin, umax + 1):
            if not in_cone(s, u):
                continue
            if all(is_prime(x) for x in values(s, u)):
                members.append((s, u))
    res = {su: brute_member(*su) for su in members}
    check("[7] integer points of the cone with s <= 320 and nine prime values: each has exactly "
          "the two minimal boxes rows/columns (brute force over all divisor triples)",
          members and all(r is not None and r[0] for r in res.values()),
          "members: %s" % members)
    s0, u0 = 282, -275
    r = res.get((s0, u0))
    ok = r is not None and r[0] \
        and r[1] == 436562491500608696898589560250102453026438043 \
        and r[2] == 1731242814295558728543286416519 \
        and r[3] == 1732645193080598213458106555247 \
        and r[4] == (713098228104019, 725978408549377, 843283023716761) \
        and r[5] == (695757627910117, 751551633713821, 834890692964299)
    check("[7] the member (282,-275): volume, the two minimal boxes, minimum and runner-up as "
          "stated in the note", ok, "values: %s" % values(s0, u0))
    # least volume: n >= c*s^9 with c = product of the minimal values of L_j/s on the cone
    c = Fr(1)
    for x in lo:
        c *= x
    nmin = min(v[1] for v in res.values())
    check("[7] (282,-275) has the least volume in the whole family "
          "(n >= c*s^9 > n(282,-275) for s >= 321)",
          c * 321 ** 9 > nmin and nmin == res[(s0, u0)][1],
          "c*321^9 = %.4e > %.4e" % (float(c * 321 ** 9), float(nmin)))
    if extra_file:
        pts = []
        with open(extra_file) as fh:
            for line in fh:
                tok = re.findall(r"-?\d+", line)       # accepts "282 -275" and "s=282 u=-275 ..."
                if len(tok) >= 2:
                    pts.append((int(tok[0]), int(tok[1])))
        outs = [brute_member(s, u) for s, u in pts]
        check("[7] every point listed in %s is a member with exactly two minimal boxes"
              % extra_file, pts and all(o is not None and o[0] for o in outs),
              "%d points" % len(pts))


# --------------------------------------------------------------------------------------------
# [8] cross-check of the brute-force routine on volumes published by other authors
# --------------------------------------------------------------------------------------------
def section8():
    b, arg, sec = minimal_3boxes(prime_factors(3232819590))
    check("[8] n0 = 3232819590 (Smith): two minimal boxes (1183,1617,1690), (1274,1365,1859)",
          b == 6644911 and arg == [(1183, 1617, 1690), (1274, 1365, 1859)], "runner-up %d" % sec)
    b, arg, sec = minimal_3boxes(prime_factors(31675202790))
    check("[8] n1 = 31675202790: two minimal boxes (2645,3381,3542), (2695,3174,3703)",
          b == 30286837 and arg == [(2645, 3381, 3542), (2695, 3174, 3703)] and sec == 30323867)
    ps = [443, 631, 1103, 1601, 2309, 2707, 3499, 5171, 6299]
    b, arg, sec = minimal_3boxes({p: 1 for p in ps})
    check("[8] N = 443*631*...*6299 (formal-conjectures PR #8687): exactly the two minimal boxes "
          "stated there",
          all(is_prime(p) for p in ps) and b == 150136331390474545767
          and arg == [(6178894597, 7534038409, 7553767099), (6363445069, 6894260689, 8015344747)],
          "runner-up %d" % sec)
    M = [[1601, 1103, 3499], [631, 2309, 5171], [6299, 2707, 443]]
    rowsM = sorted(r[0] * r[1] * r[2] for r in M)
    colsM = sorted(M[0][j] * M[1][j] * M[2][j] for j in range(3))
    check("[8] these are the row box and the column box of the matrix of primes given in the note",
          sorted(x for r in M for x in r) == sorted(ps)
          and [tuple(rowsM), tuple(colsM)] == arg)
    v = [2687, 107, 222, 137, 2053, 251, 193, 283, 1103]
    n = 1
    for x in v:
        n *= x
    b, arg, sec = minimal_3boxes(prime_factors(n))
    f = prime_factors(n)
    check("[8] n = 271460668059909618443346: squarefree, two minimal boxes",
          n == 271460668059909618443346 and all(e == 1 for e in f.values())
          and arg == [(60244757, 63826998, 70596511), (61461366, 62166893, 71046967)],
          "%d prime factors, F = %d" % (len(f), b))


# --------------------------------------------------------------------------------------------
# [9] lifting lemma, exhaustive on small cases
# --------------------------------------------------------------------------------------------
def kboxes(n, k, least=1):
    """all multisets of k positive integers (nondecreasing, all >= least) with product n"""
    if k == 1:
        if n >= least:
            yield (n,)
        return
    d = least
    while d ** k <= n:
        if n % d == 0:
            for rest in kboxes(n // d, k - 1, d):
                yield (d,) + rest
        d += 1


def minimal_kboxes(n, k):
    best, arg = None, []
    for bx in kboxes(n, k):
        f = sum(n // a for a in bx)
        if best is None or f < best:
            best, arg = f, [bx]
        elif f == best:
            arg.append(bx)
    return best, sorted(arg)


def section9():
    primes = [p for p in range(2, 60) if is_prime(p)]
    tested = viol = below_fail = 0
    for k in (2, 3):
        for n in range(1, 241):
            _, base = minimal_kboxes(n, k)
            for T in primes:
                if n % T == 0:
                    continue
                _, lifted = minimal_kboxes(T * n, k + 1)
                expected = sorted(tuple(sorted(bx + (T,))) for bx in base)
                if T ** k > n:
                    tested += 1
                    viol += lifted != expected
                elif lifted != expected:
                    below_fail += 1
    check("[9] lifting lemma: no violation in %d cases with T^k > n (k=2,3; n<=240; T<60)" % tested,
          viol == 0 and tested > 0,
          "for comparison, the conclusion fails in %d cases with T^k <= n" % below_fail)


# --------------------------------------------------------------------------------------------
# [10] Remark 4.4 (the sector cannot be enlarged) and the ray 3u = -8s
# --------------------------------------------------------------------------------------------
def section10():
    L = [biv(m, b) for m, b in FORMS]
    L11, L12, L13, L21, L22, L23, L31, L32, L33 = L
    s1 = {(1, 0): 1}
    lhs = badd(bmul(L12, L32), bmul(L13, L23), -1)
    rhs = bmul(s1, {(1, 0): 106, (0, 1): -110})
    check("[10] L12*L32 - L13*L23 = s*(106 s - 110 u)   (zero at u/s = 53/55)",
          badd(lhs, rhs, -1) == {})
    lhs = badd(bmul(L11, L12), bmul(L22, L23), -1)
    rhs = {(0, 2): -6, (1, 1): 6 * 548, (2, 0): 6 * 2733}
    check("[10] L11*L12 - L22*L23 = -6*(u^2 - 548 s u - 2733 s^2)   (roots 274 +- sqrt(77809))",
          badd(lhs, rhs, -1) == {} and 274 * 274 + 2733 == 77809
          and Fr(-494265, 100000) ** 2 - 548 * Fr(-494265, 100000) - 2733 > 0
          > Fr(-494264, 100000) ** 2 - 548 * Fr(-494264, 100000) - 2733)
    # exchanging p22 and p33 in the column box: e2' + e3' - e2 - e3 = (x33 - x22)(x12 x32 - x13 x23)
    lhs = badd(badd(bmul(bmul(L12, L33), L32), bmul(bmul(L13, L22), L23)),
               badd(bmul(bmul(L12, L22), L32), bmul(bmul(L13, L23), L33)), -1)
    rhs = bmul(badd(L33, L22, -1), badd(bmul(L12, L32), bmul(L13, L23), -1))
    ok = badd(lhs, rhs, -1) == {}
    # exchanging p13 and p21 in the row box: d1' + d2' - d1 - d2 = (x21 - x13)(x11 x12 - x22 x23)
    lhs = badd(badd(bmul(bmul(L11, L12), L21), bmul(bmul(L13, L22), L23)),
               badd(bmul(bmul(L11, L12), L13), bmul(bmul(L21, L22), L23)), -1)
    rhs = bmul(badd(L21, L13, -1), badd(bmul(L11, L12), bmul(L22, L23), -1))
    ok &= badd(lhs, rhs, -1) == {}
    check("[10] the two exchange identities of Remark 4.4", ok)
    lhs = badd(bmul(L11, L13), bmul(L22, L32), -1)
    rhs = bmul({(0, 0): 2}, bmul({(1, 0): 8, (0, 1): 3}, L12))
    check("[10] L11*L13 - L22*L32 = 2*(3u + 8s)*L12   (row box = column box as real multisets "
          "exactly on the ray 3u = -8s)", badd(lhs, rhs, -1) == {} and LO < Fr(-8, 3) < HI)
    # the two critical partitions at the ends of the cone and the 7e-3 bound for all others
    prod = subset_products([[m, b] for m, b in FORMS])
    fR = [0] * 7
    for r in ROWS:
        fR = padd(fR, prod[FULL ^ mask(r)])
    crit = {frozenset((mask((0, 3, 6)), mask((1, 7, 8)), mask((2, 4, 5)))),      # columns, 22 <-> 33
            frozenset((mask((0, 1, 3)), mask((2, 4, 5)), mask((6, 7, 8))))}      # rows, 13 <-> 21
    least = {}
    others = None
    rest0 = list(range(1, 9))
    for pair0 in itertools.combinations(rest0, 2):
        b0 = (0,) + pair0
        rest1 = [j for j in rest0 if j not in pair0]
        for pair1 in itertools.combinations(rest1[1:], 2):
            b1 = (rest1[0],) + pair1
            b2 = tuple(j for j in rest1 if j not in b1)
            parts = frozenset((mask(b0), mask(b1), mask(b2)))
            if parts == ROWMASKS or parts == COLMASKS:
                continue
            f = [0] * 7
            for mk in parts:
                f = padd(f, prod[FULL ^ mk])
            g = psub(f, fR)
            if parts in crit:
                least[parts] = min(peval(g, LO) / peval(fR, LO), peval(g, HI) / peval(fR, HI))
            else:
                # g - 0.007*fR > 0 on the whole interval (Sturm), i.e. relative gap > 7e-3
                h = psub([1000 * c for c in g], [7 * c for c in fR])
                good = peval(h, LO) > 0 and peval(h, HI) > 0 and sturm_no_root(h, LO, HI)
                others = good if others is None else (others and good)
    vals = sorted(float(v) for v in least.values())
    check("[10] relative gaps at the ends of the cone: about 1.5e-6 and 2.0e-6 for the two "
          "critical partitions; > 7e-3 on the whole cone for the other 276 (Sturm)",
          len(vals) == 2 and 1.5e-6 < vals[0] < 1.52e-6 and 1.97e-6 < vals[1] < 1.99e-6 and others,
          "gaps %.3e, %.3e" % (vals[0], vals[1]))
    # Second question of Section 8: on the boundary ray u/s = 53/55 a third partition ties, but it
    # is the column box again.  All 3^9 distributions of the nine values at (s,u) = (55,53).
    v = values(55, 53)
    best, boxes, parts = None, set(), set()
    for assign in itertools.product(range(3), repeat=9):
        sides = [1, 1, 1]
        for j, k in enumerate(assign):
            sides[k] *= v[j]
        f = sides[0] * sides[1] + sides[0] * sides[2] + sides[1] * sides[2]
        part = frozenset(frozenset(j for j in range(9) if assign[j] == k) for k in range(3))
        if best is None or f < best:
            best, boxes, parts = f, {tuple(sorted(sides))}, {part}
        elif f == best:
            boxes.add(tuple(sorted(sides)))
            parts.add(part)
    rows55 = tuple(sorted(v[a] * v[b] * v[c] for a, b, c in ROWS))
    cols55 = tuple(sorted(v[a] * v[b] * v[c] for a, b, c in COLS))
    check("[10] at (s,u) = (55,53), on the ray u/s = 53/55: L12*L32 = L13*L23, three partitions of "
          "the nine values attain the least half-surface, and they form only two different boxes, "
          "the row box and the column box (second question of Section 8)",
          min(v) > 0 and v[1] * v[7] == v[2] * v[5] and len(parts) == 3
          and boxes == {rows55, cols55} and rows55 != cols55,
          "%d partitions, %d boxes" % (len(parts), len(boxes)))


# --------------------------------------------------------------------------------------------
# [11] constants of Sections 5 and 6; the Lean statement printed in the note
# --------------------------------------------------------------------------------------------
def section11():
    # Section 5: the triangle K_N = {0 <= s <= N/5, -4.94 s <= u <= 0.96 s}
    width = Fr(96, 100) + Fr(494, 100)              # length of the u-interval at s = 1
    check("[11] Section 5: area of K_N is 2.95 (N/5)^2 = 0.118 N^2, K_N lies in [-N,N]^2, "
          "and 2342/5 < 469",
          width / 2 == Fr(295, 100) and width / 2 / 25 == Fr(118, 1000)
          and Fr(494, 100) / 5 < 1 and Fr(2342, 5) < 469)
    # Section 6: thresholds for n0 = 3232819590 (k = 3, least prime factor 2)
    n0 = 3232819590

    def least_prime_with_cube_above(x):             # least prime T with T^3 > x
        T = 2
        while T ** 3 <= x or not is_prime(T):
            T += 1
        return T

    check("[11] Section 6: for n0 the condition T^3 > n0/2 holds exactly for the primes T >= 1181 "
          "(and T^3 > n0 for the primes T >= 1481); no such prime divides n0",
          n0 % 2 == 0 and least_prime_with_cube_above(Fr(n0, 2)) == 1181
          and least_prime_with_cube_above(n0) == 1481 and max(prime_factors(n0)) == 13)
    # the Lean statement as printed in the note
    here = os.path.dirname(os.path.abspath(__file__))
    tex = os.path.join(here, "..", "note.tex")
    lean = os.path.join(here, "..", "lean", "BoxFamily", "Main.lean")
    if os.path.exists(tex) and os.path.exists(lean):
        with open(tex, encoding="utf-8") as f:
            t = f.read()
        with open(lean, encoding="utf-8") as f:
            src = f.read()
        printed = t[t.index("\\begin{verbatim}") + len("\\begin{verbatim}"):t.index("\\end{verbatim}")]
        i = src.index("theorem main_theorem")
        stated = src[i:src.index(":= by", i)]
        check("[11] the Lean statement printed in Section 7 of the note equals the statement of "
              "`main_theorem` in BoxFamily/Main.lean (white space removed)",
              "".join(printed.split()) == "".join(stated.split()),
              "%d non-blank characters" % len("".join(stated.split())))
        import hashlib
        sums = []
        for name in ("Core.lean", "Main.lean"):
            with open(os.path.join(here, "..", "lean", "BoxFamily", name), "rb") as f:
                sums.append(hashlib.sha256(f.read()).hexdigest())
        check("[11] the SHA-256 checksums of BoxFamily/Core.lean and BoxFamily/Main.lean printed in "
              "Section 7 of the note are those of the files of the package",
              all(h in t for h in sums), "%s..., %s..." % (sums[0][:12], sums[1][:12]))
    else:
        print("INFO  [11] note.tex or Lean source not found next to this script; statement comparison skipped")


def main():
    extra = None
    if "--members" in sys.argv:
        extra = sys.argv[sys.argv.index("--members") + 1]
    section1()
    section2()
    section3()
    lo = section4()
    section5()
    section6()
    section7(lo, extra)
    section8()
    section9()
    section10()
    section11()
    failed = [lab for lab, ok in RESULTS if not ok]
    print()
    print("%d checks, %d failed" % (len(RESULTS), len(failed)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
