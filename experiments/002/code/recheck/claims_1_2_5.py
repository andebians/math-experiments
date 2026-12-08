#!/usr/bin/env python3
"""
claims_1_2_5.py -- exact checks of
  Claim 1 (tie identity as a polynomial identity in s,u),
  Claim 2 (positivity and pairwise distinctness on the closed cone),
  Claim 5 (non-proportionality, primitivity, local conditions for EVERY prime).
Python 3 standard library only, exact integer/rational arithmetic only.
"""
from fractions import Fraction
from math import gcd
from itertools import combinations
from common import FORMS, NAMES, ROWS, COLS, T_LO, T_HI


# ---------------------------------------------------------------------------
# bivariate integer polynomials: dict {(i, j): c}  <->  c * s^i * u^j
# ---------------------------------------------------------------------------
def bmul(p, q):
    r = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, 0) + c1 * c2
    return {k: v for k, v in r.items() if v != 0}


def badd(p, q, sgn=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + sgn * v
    return {k: v for k, v in r.items() if v != 0}


def bform(idx):
    a, b = FORMS[idx]
    return {(1, 0): a, (0, 1): b}


def bprod(idxs):
    r = {(0, 0): 1}
    for i in idxs:
        r = bmul(r, bform(i))
    return r


def e1(sides):
    r = {}
    for x in sides:
        r = badd(r, x)
    return r


def e2(sides):
    r = {}
    for x, y in combinations(sides, 2):
        r = badd(r, bmul(x, y))
    return r


def e3(sides):
    r = {(0, 0): 1}
    for x in sides:
        r = bmul(r, x)
    return r


def show(p):
    return " + ".join("(%d)*s^%d*u^%d" % (p[k], k[0], k[1]) for k in sorted(p, reverse=True)) or "0"


def main():
    print("=" * 78)
    print("CLAIM 1: half-surface(R) == half-surface(K) as polynomials in s,u")
    print("=" * 78)
    R = [bprod(r) for r in ROWS]
    K = [bprod(c) for c in COLS]
    e2R, e2K = e2(R), e2(K)
    print("half-surface(R) =", show(e2R))
    print("half-surface(K) =", show(e2K))
    diff = badd(e2R, e2K, -1)
    print("difference      =", show(diff))
    print("CLAIM 1 identity holds:", diff == {})
    assert diff == {}
    # extra: volumes agree trivially; sums of sides differ (so R != K generically)
    d3 = badd(e3(R), e3(K), -1)
    d1 = badd(e1(R), e1(K), -1)
    print("volume(R) - volume(K)           =", show(d3))
    print("sum of sides(R) - sum of sides(K) =", show(d1))
    assert d3 == {}
    # R = K as multisets  <=>  e1 equal (given e2,e3 equal)  <=>  d1(s,u) = 0.
    # d1 is homogeneous of degree 3; dehomogenise u = t s.
    coeffs = {}
    for (i, j), c in d1.items():
        assert i + j == 3
        coeffs[j] = c
    print("  => (e1(R)-e1(K))/s^3 as polynomial in t=u/s, coefficients by power of t:", coeffs)
    g = 0
    for c in coeffs.values():
        g = gcd(g, abs(c))
    red = {j: c // g for j, c in coeffs.items()}
    print("     content", g, " reduced:", red)
    # real roots of the reduced polynomial (degree <= 2): discriminant test
    a2, a1, a0 = red.get(2, 0), red.get(1, 0), red.get(0, 0)
    assert red.get(3, 0) == 0
    disc = a1 * a1 - 4 * a2 * a0
    print("     quadratic a2,a1,a0 =", a2, a1, a0, " discriminant =", disc)
    vals = [a2 * t * t + a1 * t + a0 for t in (T_LO, T_HI)]
    print("     values at t=-494/100 and t=96/100:", vals)
    # vertex
    if a2 != 0:
        tv = Fraction(-a1, 2 * a2)
        print("     vertex t =", tv, "~", float(tv), " value there =", a2 * tv * tv + a1 * tv + a0,
              " vertex inside cone interval:", T_LO <= tv <= T_HI)
    if disc < 0:
        print("     discriminant < 0: e1(R) != e1(K) for ALL real (s,u) with s != 0, so R != K everywhere.")
    else:
        # roots (irrational or rational): locate them exactly relative to the interval
        from math import isqrt
        sq = isqrt(disc)
        print("     discriminant >= 0; isqrt =", sq, " perfect square:", sq * sq == disc)
        # sign pattern at endpoints + vertex decides whether a root lies in the interval
        s_lo, s_hi = vals
        inside = (s_lo == 0 or s_hi == 0 or (s_lo > 0) != (s_hi > 0))
        if a2 != 0 and T_LO <= tv <= T_HI:
            sv = a2 * tv * tv + a1 * tv + a0
            inside = inside or sv == 0 or ((sv > 0) != (s_lo > 0))
        print("     a root of e1(R)-e1(K) lies in the cone interval:", inside)
        # floating illustration only (not used in any proof)
        r1 = (-a1 - disc ** 0.5) / (2 * a2)
        r2 = (-a1 + disc ** 0.5) / (2 * a2)
        print("     [float, illustration only] roots t ~", r1, r2)

    print()
    print("=" * 78)
    print("CLAIM 2: positivity and pairwise distinctness on the closed cone")
    print("=" * 78)
    # L_i(s, t s) = s * (a_i + b_i t), s >= 1 > 0; a linear function of t is positive
    # on [T_LO, T_HI] iff it is positive at both endpoints.
    ok_pos = True
    for name, (a, b) in zip(NAMES, FORMS):
        lo, hi = a + b * T_LO, a + b * T_HI
        zero = Fraction(-a, b)
        ok = lo > 0 and hi > 0
        ok_pos &= ok
        print("  %s/s = %5d %+3d t : value at t=-4.94: %-10s at t=0.96: %-10s  zero at t=%s (~%.4f)  positive on cone: %s"
              % (name, a, b, lo, hi, zero, float(zero), ok))
    print("all nine forms positive on the closed cone:", ok_pos)
    assert ok_pos
    ok_dist = True
    nearest = None
    for i, j in combinations(range(9), 2):
        da, db = FORMS[i][0] - FORMS[j][0], FORMS[i][1] - FORMS[j][1]
        lo, hi = da + db * T_LO, da + db * T_HI
        ok = (lo > 0 and hi > 0) or (lo < 0 and hi < 0)
        ok_dist &= ok
        if db != 0:
            cross = Fraction(-da, db)
            dist = min(abs(cross - T_LO), abs(cross - T_HI))
            if nearest is None or dist < nearest[0]:
                nearest = (dist, NAMES[i], NAMES[j], cross)
        if not ok:
            print("  COINCIDENCE possible:", NAMES[i], NAMES[j], lo, hi)
    print("all 36 pairs distinct on the closed cone:", ok_dist)
    print("  nearest coincidence ratio outside the cone: %s = %s at t = %s (~%.4f)"
          % (nearest[1], nearest[2], nearest[3], float(nearest[3])))
    assert ok_dist
    # constant order of the nine values on the cone
    order_lo = sorted(range(9), key=lambda i: FORMS[i][0] + FORMS[i][1] * T_LO)
    order_hi = sorted(range(9), key=lambda i: FORMS[i][0] + FORMS[i][1] * T_HI)
    print("  increasing order at t=-4.94:", [NAMES[i] for i in order_lo])
    print("  increasing order at t= 0.96:", [NAMES[i] for i in order_hi])
    assert order_lo == order_hi
    print("CLAIM 2 holds:", ok_pos and ok_dist)

    print()
    print("=" * 78)
    print("CLAIM 5: local conditions")
    print("=" * 78)
    dets = {}
    ok_np = True
    for i, j in combinations(range(9), 2):
        d = FORMS[i][0] * FORMS[j][1] - FORMS[j][0] * FORMS[i][1]
        dets[(i, j)] = d
        ok_np &= d != 0
    print("pairwise determinants a_i b_j - a_j b_i (36 of them):")
    print("  ", sorted(dets.values()))
    print("pairwise non-proportional:", ok_np)
    assert ok_np
    ok_cop = all(gcd(abs(a), abs(b)) == 1 for a, b in FORMS)
    print("each form has coprime coefficients:", ok_cop, [gcd(abs(a), abs(b)) for a, b in FORMS])
    assert ok_cop

    def good_pairs(p):
        """number of residue pairs (s,u) mod p at which no form vanishes (brute force over all p^2 pairs)"""
        cnt = 0
        ex = None
        for s in range(p):
            for u in range(p):
                if all((a * s + b * u) % p != 0 for a, b in FORMS):
                    cnt += 1
                    if ex is None:
                        ex = (s, u)
        return cnt, ex

    def primes_upto(n):
        sv = bytearray([1]) * (n + 1)
        sv[0:2] = b"\x00\x00"
        for i in range(2, int(n ** 0.5) + 1):
            if sv[i]:
                sv[i * i::i] = bytearray(len(sv[i * i::i]))
        return [i for i in range(n + 1) if sv[i]]

    print("Small primes, brute force over all p^2 residue pairs:")
    ok_local_small = True
    for p in [2, 3, 5, 7]:
        cnt, ex = good_pairs(p)
        zl = set()
        for a, b in FORMS:
            # zero line of a s + b u = 0 mod p as a projective point
            if b % p == 0:
                zl.add("s=0")
            else:
                zl.add("u=%d*s" % ((-a * pow(b, -1, p)) % p))
        print("  p=%d: admissible pairs = %d of %d, e.g. (s,u)=%s mod %d; zero lines mod p: %s"
              % (p, cnt, p * p, ex, p, sorted(zl)))
        ok_local_small &= cnt > 0
    assert ok_local_small
    print("General argument for p >= 11: each form has coprime coefficients, hence is a NONZERO linear")
    print("  form mod p; its zero set in F_p^2 is a line through 0 (p points).  Nine such lines cover at")
    print("  most 9(p-1)+1 points, and p^2 - (9(p-1)+1) = (p-1)(p-8) > 0 for p > 8.")
    for p in [11, 13]:
        print("    check p=%d: (p-1)(p-8) = %d > 0" % (p, (p - 1) * (p - 8)))
    print("Sanity check of the general argument by brute force for all primes 11 <= p < 400:")
    bad = []
    mincnt = None
    for p in primes_upto(400):
        if p < 11:
            continue
        cnt, ex = good_pairs(p)
        if cnt < (p - 1) * (p - 8):
            bad.append(("bound violated", p))
        if cnt == 0:
            bad.append(("no admissible pair", p))
        if mincnt is None or Fraction(cnt, p * p) < mincnt[0]:
            mincnt = (Fraction(cnt, p * p), p, cnt)
    print("  failures:", bad, "  smallest admissible fraction among them: p=%d (%d of %d)"
          % (mincnt[1], mincnt[2], mincnt[1] ** 2))
    assert not bad
    # primes dividing some determinant (where two zero lines coincide mod p) -- information only
    special = set()
    for d in dets.values():
        n = abs(d)
        q = 2
        while q * q <= n:
            while n % q == 0:
                special.add(q)
                n //= q
            q += 1
        if n > 1:
            special.add(n)
    print("  primes dividing at least one pairwise determinant:", sorted(special))
    print("Necessary congruences for a member of the family (from p=2,3):")
    print("  p=2 forces (s,u) = (0,1) mod 2; p=3 forces s = 0 mod 3, u != 0 mod 3.")
    print("CLAIM 5 holds: True")


if __name__ == "__main__":
    main()
