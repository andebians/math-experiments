#!/usr/bin/env python3
"""
claim3_attacks.py -- attempts to break Claim 3 / to find its exact range of validity.

 (A) exact crossing ratios just outside the cone (balanced maps): the largest
     t-interval around [-4.94, 0.96] on which every non-special balanced map is
     strictly worse than R, and which map ties first at each end;
 (B) integer points on the two boundary rays of the cone;
 (C) random / adversarial exact rational sampling of the cone, all 3281 partitions
     (= all 19683 maps up to relabelling) evaluated exactly at each point;
 (D) exhaustive check at ALL integer points of the cone with s <= SMAX_INT;
 (E) what happens for 0 < s < 1 (is the hypothesis s >= 1 really needed?);
 (F) the ray 3u = -8s on which R = K as multisets.

Exact arithmetic everywhere, except in (E) where a floating-point scan is used
ONLY to locate candidates that are then verified exactly.
"""
import random
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool
from common import (FORMS, NAMES, ROWS, COLS, T_LO, T_HI, ROW_KEY, COL_KEY, all_partitions,
                    classes, prod_poly, e2_poly, padd, psub, pmul, peval, pprim, ptrim,
                    sturm_chain, variations, sturm_positive_on, bernstein_positive_on,
                    isolate_real_roots, refine_root, label_block, form_values)

PARTS = all_partitions()
IDX_R = PARTS.index(ROW_KEY)
IDX_K = PARTS.index(COL_KEY)
PART_MASKS = []
for _key in PARTS:
    _cl = classes(_key)
    _m = [sum(1 << i for i in c) for c in _cl]
    _n = [len(c) for c in _cl]
    # (mask of forms NOT in class 0, NOT in class 1, NOT in class 2, n0, n1, n2)
    PART_MASKS.append((_m[1] | _m[2], _m[0] | _m[2], _m[0] | _m[1], _n[0], _n[1], _n[2]))


def subset_products(w):
    pm = [1] * 512
    for mask in range(1, 512):
        low = mask & (-mask)
        pm[mask] = pm[mask ^ low] * w[low.bit_length() - 1]
    return pm


def all_F_scaled(S, D, N, M):
    """Exact values Q^9 * F_pi(s,u) for all partitions at s = S/D, u = t*s, t = N/M
    (D, M > 0), where Q = D*M and L_i(s,u) = w_i / Q with w_i = S*(a_i M + b_i N)."""
    Q = D * M
    w = [S * (a * M + b * N) for (a, b) in FORMS]
    pm = subset_products(w)
    Qp = [Q ** k for k in range(10)]
    return [Qp[n0] * pm[m0] + Qp[n1] * pm[m1] + Qp[n2] * pm[m2]
            for (m0, m1, m2, n0, n1, n2) in PART_MASKS], w, Q


def check_point(S, D, N, M):
    """Returns (ok, relgap) : ok iff min over all partitions is attained exactly by R and K."""
    vals, w, Q = all_F_scaled(S, D, N, M)
    assert all(x > 0 for x in w)
    vmin = min(vals)
    argmin = [i for i, v in enumerate(vals) if v == vmin]
    second = min(v for v in vals if v != vmin)
    ok = sorted(argmin) == sorted([IDX_R, IDX_K])
    return ok, Fr(second - vmin, vmin), argmin


def int_points_for_s(s):
    """Worker: all integer points (s,u) of the cone for this s; exhaustive partition check."""
    res_bad = []
    mingap = None
    cnt = 0
    umin = -((494 * s) // 100)          # ceil(-494 s / 100)
    umax = (96 * s) // 100              # floor(96 s / 100)
    for u in range(umin, umax + 1):
        assert -494 * s <= 100 * u <= 96 * s
        w = [a * s + b * u for (a, b) in FORMS]
        pm = subset_products(w)
        vals = [pm[m0] + pm[m1] + pm[m2] for (m0, m1, m2, _, _, _) in PART_MASKS]
        vmin = min(vals)
        argmin = [i for i, v in enumerate(vals) if v == vmin]
        cnt += 1
        if sorted(argmin) != sorted([IDX_R, IDX_K]):
            res_bad.append((s, u, argmin))
        second = min(v for v in vals if v != vmin)
        g = Fr(second - vmin, vmin)
        if mingap is None or g < mingap[0]:
            mingap = (g, s, u)
    return cnt, res_bad, mingap


def dec_bracket(chain, lo, hi, digits=12):
    """Decimal bracket (a, b] with denominators 10^digits containing exactly the one root of (lo,hi]."""
    lo, hi = refine_root(chain, lo, hi, Fr(1, 10 ** (digits + 3)))
    sc = 10 ** digits
    a = Fr((lo.numerator * sc) // lo.denominator, sc)                  # floor
    b = Fr(-((-hi.numerator * sc) // hi.denominator), sc)              # ceil
    assert variations(chain, a) - variations(chain, b) == 1
    return a, b


def section_A():
    print("=" * 78)
    print("(A) crossing ratios outside the cone, balanced maps")
    print("=" * 78)
    fR = e2_poly(ROWS)
    left = []   # (root bracket hi, ...) roots below T_LO
    right = []
    inside = 0
    total_real_roots = 0
    for key in PARTS:
        cl = classes(key)
        if [len(c) for c in cl] != [3, 3, 3] or key in (ROW_KEY, COL_KEY):
            continue
        d = psub(e2_poly(cl), fR)
        assert d
        iv, chain = isolate_real_roots(d)
        total_real_roots += len(iv)
        for (lo, hi) in iv:
            # classify the root relative to the closed interval I (exact):
            # number of roots in (lo, T_LO] etc. via the chain
            if hi <= T_LO or (lo < T_LO and variations(chain, lo) - variations(chain, T_LO) == 1):
                # root in (lo, min(hi, T_LO)]
                hi2 = min(hi, T_LO)
                left.append((key, d, chain, lo, hi2))
            elif lo >= T_HI or (hi > T_HI and variations(chain, T_HI) - variations(chain, hi) == 1):
                lo2 = max(lo, T_HI)
                right.append((key, d, chain, lo2, hi))
            else:
                inside += 1
    print("non-special balanced partitions: 278; total number of distinct real roots of all d_pi: %d" % total_real_roots)
    print("roots inside the closed cone interval [-4.94, 0.96]: %d (must be 0)" % inside)
    assert inside == 0

    def nearest(lst, side):
        out = []
        for key, d, chain, lo, hi in lst:
            a, b = dec_bracket(chain, lo, hi)
            out.append((a, b, key, d, chain))
        out.sort(key=lambda r: r[0], reverse=(side == "left"))
        return out

    L = nearest(left, "left")
    Rr = nearest(right, "right")
    for side, lst, end in (("LEFT (below -4.94)", L, T_LO), ("RIGHT (above 0.96)", Rr, T_HI)):
        print()
        print("Nearest crossings on the %s:" % side)
        for a, b, key, d, chain in lst[:5]:
            sa, sb = peval(d, a), peval(d, b)
            print("   root in (%s, %s]  i.e. (%.12f, %.12f]   map %s" % (a, b, float(a), float(b), label_block(key)))
            print("        sign d_pi at bracket ends: %+d , %+d" % ((sa > 0) - (sa < 0), (sb > 0) - (sb < 0)))
        a, b, key, d, chain = lst[0]
        print("   FIRST tie on this side: map %s" % label_block(key))
        print("        d_pi(t) = F_pi - F_R over s^6, integer coefficients low->high: %s" % d)
        dd = pprim(d)
        print("        primitive part: %s" % dd)
        # sharper bracket
        lo, hi = refine_root(chain, a, b, Fr(1, 10 ** 40))
        mid = (lo + hi) / 2
        print("        crossing ratio t* in (%s/10^30, %s/10^30]" %
              ((lo.numerator * 10 ** 30) // lo.denominator, -((-hi.numerator * 10 ** 30) // hi.denominator)))
        # is t* rational?  (a rational root p/q of the primitive integer polynomial has q | lead)
        cand = mid.limit_denominator(abs(dd[-1]))
        print("        rational-root test: best approximation with denominator <= |lead| is %s; d_pi there == 0: %s"
              % (cand, peval(d, cand) == 0))
        print("        distance of the cone bound %s to the crossing: about %.6f" % (end, float(abs(mid - end))))
    tm_a, tm_b = L[0][0], L[0][1]
    tp_a, tp_b = Rr[0][0], Rr[0][1]
    # ---- closed forms of the two critical crossings (exact polynomial identities) ----
    # left map = R with L13 <-> L21 swapped; third row untouched:
    #   F_pi - F_R = r3 * (L21 - L13) * (L11 L12 - L22 L23) = r3 * 20 s * (-6)(u^2 - 548 s u - 2733 s^2)
    from math import isqrt
    from common import pscale, ELL
    d_left = L[0][3]
    r3 = prod_poly(ROWS[2])
    assert psub(ELL[3], ELL[2]) == [20]
    assert psub(pmul(ELL[0], ELL[1]), pmul(ELL[4], ELL[5])) == pscale([-2733, -548, 1], -6)
    assert d_left == pscale(pmul(r3, [-2733, -548, 1]), -120)
    assert label_block(L[0][2]) == "{L11,L12,L21 | L13,L22,L23 | L31,L32,L33}"
    # roots of t^2 - 548 t - 2733: t = 274 +- sqrt(77809); 77809 is not a perfect square
    assert 274 * 274 + 2733 == 77809 and isqrt(77809) ** 2 != 77809
    assert (274 - tm_a) ** 2 > 77809 >= (274 - tm_b) ** 2 and 274 - tm_b > 0
    print()
    print("CLOSED FORMS (verified as exact polynomial identities):")
    print("   left : d_pi = -120 * l31*l32*l33 * (t^2 - 548 t - 2733)   [F_pi - F_R = r3*(L21-L13)*(L11*L12 - L22*L23)]")
    print("          t_- = 274 - sqrt(77809) (irrational: 77809 is not a square; isqrt = %d) -> no integer point on the tie ray" % isqrt(77809))
    # right map = K with L22 <-> L33 swapped; first column untouched:
    #   F_pi - F_K = c1 * (L33 - L22) * (L12 L32 - L13 L23) = c1 * (396 s + 6 u) * (106 s - 110 u)
    d_right = Rr[0][3]
    c1 = prod_poly(COLS[0])
    assert psub(ELL[8], ELL[4]) == [396, 6]
    assert psub(pmul(ELL[1], ELL[7]), pmul(ELL[2], ELL[5])) == [106, -110]
    assert d_right == pmul(pmul(c1, [396, 6]), [106, -110])
    assert label_block(Rr[0][2]) == "{L11,L21,L31 | L12,L32,L33 | L13,L22,L23}"
    assert tp_a < Fr(53, 55) <= tp_b and peval(d_right, Fr(53, 55)) == 0
    print("   right: d_pi = l11*l21*l31 * (396 + 6 t) * (106 - 110 t)      [F_pi - F_K = c1*(L33-L22)*(L12*L32 - L13*L23)]")
    print("          t_+ = 53/55 exactly (RATIONAL): on the ray (s,u) = (55j, 53j) a third box ties R and K;")
    v = form_values(55, 53)
    print("          e.g. (55,53): L12*L32 = %d, L13*L23 = %d (equal: %s) -> these four values cannot be distinct primes"
          % (v[1] * v[7], v[2] * v[5], v[1] * v[7] == v[2] * v[5]))
    ok55, gap55, arg55 = check_point(55, 1, 53, 55)
    print("          at (55,53) the minimum over all partitions is attained by %d partitions: %s"
          % (len(arg55), [label_block(PARTS[i]) for i in arg55]))
    print()
    print("=> all non-special balanced maps are strictly worse than R exactly for t in the open interval")
    print("   (t_-, t_+) with  t_- in (%s, %s]  and  t_+ in (%s, %s]." % (tm_a, tm_b, tp_a, tp_b))
    # independent confirmation with the positivity provers on a slightly smaller closed interval,
    # and failure on a slightly larger one
    small_lo, small_hi = tm_b + Fr(1, 10 ** 12), tp_a
    big_lo, big_hi = tm_a, tp_b + Fr(1, 10 ** 12)
    fails_small = 0
    fails_big = []
    for key in PARTS:
        cl = classes(key)
        if [len(c) for c in cl] != [3, 3, 3] or key in (ROW_KEY, COL_KEY):
            continue
        d = psub(e2_poly(cl), fR)
        if not (sturm_positive_on(d, small_lo, small_hi)[0] and bernstein_positive_on(d, small_lo, small_hi)[0]):
            fails_small += 1
        if not sturm_positive_on(d, big_lo, T_HI)[0]:
            fails_big.append(("left", key))
        if not sturm_positive_on(d, T_LO, big_hi)[0]:
            fails_big.append(("right", key))
    print("   re-proof (Sturm+Bernstein) that all 278 d_pi > 0 on [%s, %s]: failures = %d" % (small_lo, small_hi, fails_small))
    print("   maps failing positivity when the interval is enlarged to the outer bracket ends: %s"
          % [(sd, label_block(k)) for sd, k in fails_big])
    assert fails_small == 0
    # the unbalanced maps on the enlarged interval [-5, 1] (universal bound), forms still positive/ordered there
    M7 = prod_poly([i for i in range(9) if i not in (4, 8)])
    lo5, hi1 = Fr(-5), Fr(1)
    for (a, b) in FORMS:
        assert a + b * lo5 > 1 and a + b * hi1 > 1
    for i in range(9):
        if i in (4, 8):
            continue
        for j in (4, 8):
            da, db = FORMS[j][0] - FORMS[i][0], FORMS[j][1] - FORMS[i][1]
            assert da + db * lo5 > 0 and da + db * hi1 > 0
    okS = sturm_positive_on(psub(M7, fR), lo5, hi1)[0]
    okB = bernstein_positive_on(psub(M7, fR), lo5, hi1)[0]
    print("   unbalanced maps on the larger interval [-5, 1] (universal bound M7 > f_R, s >= 1): Sturm %s, Bernstein %s" % (okS, okB))
    print("   => for s >= 1 the FULL Claim 3 holds exactly for t in (t_-, t_+); the closed cone [-4.94, 0.96] is inside.")
    return (tm_a, tm_b, tp_a, tp_b)


def section_B():
    print()
    print("=" * 78)
    print("(B) integer points on the boundary rays of the cone")
    print("=" * 78)
    print("left ray 100u = -494s  <=> (s,u) = (50j, -247j);  right ray 100u = 96s <=> (s,u) = (25j, 24j)")
    for name, (s0, u0) in (("left", (50, -247)), ("right", (25, 24))):
        for j in (1, 2, 3, 7, 1000):
            s, u = s0 * j, u0 * j
            assert (100 * u == -494 * s) or (100 * u == 96 * s)
            ok, gap, argmin = check_point(s, 1, u, s)
            print("   %-5s (s,u)=(%d,%d): minimum attained exactly by R and K: %s ; (second-min)/min = %.6e"
                  % (name, s, u, ok, float(gap)))
            assert ok
    # can a boundary point be a member (nine primes)?  all values are multiples of j, so only j = 1:
    for (s, u) in ((50, -247), (25, 24)):
        vals = form_values(s, u)
        print("   values at (%d,%d): %s ; even values: %d ; multiples of 5: %d"
              % (s, u, vals, sum(v % 2 == 0 for v in vals), sum(v % 5 == 0 for v in vals)))
    print("   (for j > 1 all nine values are divisible by j; for j = 1 some value is composite: no family member on the boundary)")


def section_C():
    print()
    print("=" * 78)
    print("(C) exact rational sampling of the real cone (all 3281 partitions per point)")
    print("=" * 78)
    random.seed(987654321)
    pts = []
    lo_n, lo_d = T_LO.numerator, T_LO.denominator
    hi_n, hi_d = T_HI.numerator, T_HI.denominator
    # corners and edges with s = 1 exactly and t on a grid including both ends
    G = 240
    for i in range(G + 1):
        t = T_LO + (T_HI - T_LO) * Fr(i, G)
        pts.append((1, 1, t.numerator, t.denominator))
    # adversarial: t within 10^-k of the two ends (where the closest balanced competitors are), s = 1 and s huge
    for k in range(1, 41):
        for t in (T_HI - Fr(1, 10 ** k), T_LO + Fr(1, 10 ** k)):
            pts.append((1, 1, t.numerator, t.denominator))
            pts.append((10 ** k, 1, t.numerator, t.denominator))
    # s slightly above 1 (unbalanced maps are most competitive at small s)
    for k in range(1, 21):
        for t in (T_LO, T_HI, Fr(-8, 3), Fr(0)):
            pts.append((10 ** k + 1, 10 ** k, t.numerator, t.denominator))
    # random points, log-uniform s in [1, 1e9], random rational t in I
    for _ in range(1500):
        e = random.uniform(0, 9)
        D = random.randint(1, 10 ** 6)
        S = max(D, int(D * 10 ** e))
        den = random.randint(1, 10 ** 9)
        t = T_LO + (T_HI - T_LO) * Fr(random.randint(0, den), den)
        assert S >= D and T_LO <= t <= T_HI
        pts.append((S, D, t.numerator, t.denominator))
    bad = []
    mingap = None
    t0 = time.time()
    for (S, D, N, M) in pts:
        ok, gap, argmin = check_point(S, D, N, M)
        if not ok:
            bad.append((S, D, N, M, argmin))
        if mingap is None or gap < mingap[0]:
            mingap = (gap, S, D, N, M)
    print("points tested: %d (each: all 3281 partitions, exact integers) in %.1f s" % (len(pts), time.time() - t0))
    print("points where the minimum is NOT attained exactly by {R, K}: %d %s" % (len(bad), bad[:3]))
    print("smallest relative gap (second-min - min)/min seen: %.3e at s=%s, t=%s"
          % (float(mingap[0]), Fr(mingap[1], mingap[2]), Fr(mingap[3], mingap[4])))
    assert not bad


def section_D(smax):
    print()
    print("=" * 78)
    print("(D) exhaustive check at all integer points of the cone with s <= %d" % smax)
    print("=" * 78)
    t0 = time.time()
    with Pool() as pool:
        res = pool.map(int_points_for_s, range(1, smax + 1), chunksize=4)
    cnt = sum(r[0] for r in res)
    bad = [b for r in res for b in r[1]]
    mingap = min((r[2] for r in res if r[2] is not None), key=lambda x: x[0])
    print("integer points checked: %d ; violations: %d ; time %.1f s" % (cnt, len(bad), time.time() - t0))
    print("smallest relative gap (second-min - min)/min: %.3e at (s,u) = (%d,%d)" % (float(mingap[0]), mingap[1], mingap[2]))
    if bad:
        print("VIOLATIONS:", bad[:10])
    assert not bad


def section_E():
    print()
    print("=" * 78)
    print("(E) is s >= 1 needed?  behaviour for 0 < s < 1")
    print("=" * 78)
    fR = e2_poly(ROWS)
    # [FLOAT exploration] for each unbalanced partition and a few t, scan s in (0,1) for D(s,t) <= 0
    ts = [T_LO, Fr(-3), Fr(-1), Fr(0), T_HI]
    fRv = [float(peval(fR, t)) for t in ts]
    best = None
    grid = [i / 400.0 for i in range(1, 400)]
    for key in PARTS:
        cl = classes(key)
        sizes = [len(c) for c in cl]
        if sizes == [3, 3, 3]:
            continue
        P = [prod_poly(c) for c in cl]
        G = [pmul(P[(k + 1) % 3], P[(k + 2) % 3]) for k in range(3)]
        for ti, t in enumerate(ts):
            g = [float(peval(Gk, t)) for Gk in G]
            for s in reversed(grid):
                val = sum(g[k] * s ** (3 - sizes[k]) for k in range(3)) - fRv[ti]   # D / s^6
                if val < 0:
                    if best is None or s > best[0]:
                        best = (s, key, t)
                    break
    print("[float exploration] largest grid value s < 1 at which some unbalanced map beats R: s ~ %.4f, t = %s, map %s"
          % (best[0], best[2], label_block(best[1])))
    # exact verification at a rational point
    s_cand = Fr(round(best[0] * 400), 400)
    t = best[2]
    vals, w, Q = all_F_scaled(s_cand.numerator, s_cand.denominator, t.numerator, t.denominator)
    i_bad = PARTS.index(best[1])
    print("   EXACT check at s = %s, t = %s: F_pi - F_R = %s * (1/Q^9)  -> F_pi < F_R: %s"
          % (s_cand, t, vals[i_bad] - vals[IDX_R], vals[i_bad] < vals[IDX_R]))
    vmin = min(vals)
    print("   at that point the overall minimum is attained by: %s"
          % [label_block(PARTS[i]) for i, v in enumerate(vals) if v == vmin])
    # how many partitions beat R at s = 1/8, t = 0 ?
    for s_try in (Fr(1, 2), Fr(2, 5), Fr(1, 3), Fr(1, 4), Fr(1, 8), Fr(1, 100)):
        worst = 0
        for t in ts:
            vals, w, Q = all_F_scaled(s_try.numerator, s_try.denominator, t.numerator, t.denominator)
            worst = max(worst, sum(1 for v in vals if v < vals[IDX_R]))
        print("   exact: s = %-5s : max over 5 test ratios t of #partitions strictly better than R = %d" % (s_try, worst))
    print("   => the real-variable Claim 3 genuinely needs a lower bound on s; s >= 1 is (more than) enough,")
    print("      cf. the proof that s >= 2/5 suffices for all unbalanced maps in claim3_real_minimality.py.")


def section_F():
    print()
    print("=" * 78)
    print("(F) does R = K (as multisets) ever happen in the cone?")
    print("=" * 78)
    print("e1(R) - e1(K) = -12 s (3u + 8s)(2u - 115s)  [see claims_1_2_5.py]; with e2, e3 equal this means")
    print("R = K as multisets exactly on the rays 3u = -8s (t = -8/3, INSIDE the cone) and 2u = 115s (outside).")
    for (s, u) in ((3, -8), (6, -16), (3000, -8000)):
        v = form_values(s, u)
        rows = sorted(v[i] * v[j] * v[k] for (i, j, k) in ROWS)
        cols = sorted(v[i] * v[j] * v[k] for (i, j, k) in COLS)
        ok, gap, argmin = check_point(s, 1, u, s)
        print("   (s,u)=(%d,%d): values %s" % (s, u, v))
        print("        sorted row products    %s" % rows)
        print("        sorted column products %s   equal multisets: %s" % (cols, rows == cols))
        print("        L11*L13 == L22*L32: %s ; minimum over all partitions attained exactly by the maps R,K: %s"
              % (v[0] * v[2] == v[4] * v[7], ok))
    print("   On this ray the two minimal MAPS give one and the same box, so a real-variable statement")
    print("   'exactly two minimal boxes' would be false there; for the integer theorem this is harmless:")
    print("   integer points on the ray are (3j, -8j): all values divisible by j, and for j = 1 the point")
    print("   (3,-8) has s odd, so L31 = 238 s + u is even (= 706).  No family member lies on the ray.")
    print("   (Also forced by unique factorisation: L11*L13 = L22*L32 is impossible for 4 distinct primes.)")


if __name__ == "__main__":
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    t0 = time.time()
    section_A()
    section_B()
    section_C()
    section_D(smax)
    section_E()
    section_F()
    print()
    print("total runtime: %.1f s" % (time.time() - t0))
