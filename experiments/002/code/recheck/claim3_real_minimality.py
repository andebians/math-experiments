#!/usr/bin/env python3
"""
claim3_real_minimality.py -- rigorous check of Claim 3 on the WHOLE closed real cone.

Setting.  Put u = t*s.  Then (s,u) in C  <=>  s >= 1 and t in I = [-494/100, 96/100],
and L_i(s, t s) = s * l_i(t) with l_i(t) = a_i + b_i t.  By Claim 2 (re-verified
here) l_i(t) > 0 on I, in fact l_i(t) > 1.

For a map pi with classes A_0, A_1, A_2 of sizes n_0, n_1, n_2:
      F_pi(s, t s) = sum_k  s^(9-n_k) * G_k(t),   G_k(t) = prod_{i not in A_k} l_i(t) > 0 on I.
F_R(s, t s) = s^6 f_R(t).

(a) balanced maps (3,3,3): F_pi - F_R = s^6 * d_pi(t), d_pi = G_0+G_1+G_2 - f_R, a
    polynomial of degree <= 6 with integer coefficients.  Need d_pi > 0 on I (or
    d_pi == 0 identically for the special maps).

(b) unbalanced maps: for s >= 1 we have s^(9-n_k) >= s^6 when n_k <= 3 and
    s^(9-n_k) G_k > 0 always, hence
        F_pi - F_R >= s^6 * h_pi(t),   h_pi(t) = sum_{k: n_k <= 3} G_k(t) - f_R(t).
    Need h_pi > 0 on I.  (Sufficient condition; it turns out to hold for every
    unbalanced map.)

Positivity of a polynomial on the closed interval I is proved TWICE, by two
independent exact methods:
   * Sturm: p(lo) > 0, p(hi) > 0 and V(lo) - V(hi) = 0 (no real root in I);
   * Bernstein: a subdivision of I on each piece of which all Bernstein
     coefficients are > 0.
A third, map-independent argument for all unbalanced maps at once is given at
the end ("universal bound").

Exact arithmetic only (int / Fraction).
"""
import time
from fractions import Fraction
from fractions import Fraction as Fr
from collections import Counter
from common import (FORMS, NAMES, ROWS, COLS, T_LO, T_HI, ELL, ROW_KEY, COL_KEY,
                    all_maps, all_partitions, canon, classes, prod_poly, e2_poly,
                    padd, psub, pmul, pscale, peval, pderiv, ptrim, sturm_chain,
                    sturm_positive_on, bernstein_positive_on, label_block)


def main():
    t_start = time.time()
    print("Interval I = [%s, %s]" % (T_LO, T_HI))

    # --- re-verify the facts about the l_i used below (exact) --------------------
    for (a, b) in FORMS:
        assert a + b * T_LO > 1 and a + b * T_HI > 1      # linear => > 1 on all of I
    print("all nine l_i(t) > 1 on I: True")

    fR = e2_poly(ROWS)
    fK = e2_poly(COLS)
    print("f_R(t) coefficients (low->high):", fR)
    assert fR == fK
    print("f_R == f_K (dehomogenised tie identity): True")
    ok, _ = sturm_positive_on(fR, T_LO, T_HI)
    assert ok
    print("f_R > 0 on I: True")

    parts = all_partitions()
    print("number of unordered partitions into <= 3 classes:", len(parts))

    # test points for tying the polynomial bookkeeping to the DEFINITION of F_pi (exact)
    import random
    random.seed(424242)
    test_pts = [(Fr(1), T_LO), (Fr(1), T_HI)]
    for _ in range(3):
        sden = random.randint(1, 1000)
        s_ = 1 + Fr(random.randint(0, 5000), sden)
        tden = random.randint(1, 10 ** 6)
        t_ = T_LO + (T_HI - T_LO) * Fr(random.randint(0, tden), tden)
        test_pts.append((s_, t_))
    consistency_checks = 0

    verdict = {}
    polys = {}
    size_counter = Counter()
    bern_pieces = Counter()
    bern_depth = Counter()
    deg_counter = Counter()
    nonsquarefree = 0
    for key in parts:
        cl = classes(key)
        sizes = [len(c) for c in cl]
        size_counter[tuple(sorted(sizes, reverse=True))] += 1
        P = [prod_poly(c) for c in cl]
        # G[k] = product of the forms NOT in class k
        G = [pmul(P[(k + 1) % 3], P[(k + 2) % 3]) for k in range(3)]
        for k in range(3):
            assert len(G[k]) - 1 == 9 - sizes[k]           # exact degree (all b_i != 0)
        if sizes == [3, 3, 3]:
            d = psub(padd(padd(G[0], G[1]), G[2]), fR)
            kind = "balanced"
        else:
            d = []
            for k in range(3):
                if sizes[k] <= 3:
                    d = padd(d, G[k])
            d = psub(d, fR)
            kind = "unbalanced"
        polys[key] = (kind, d)
        # consistency of the polynomial model with the definition, at exact rational points:
        #   F_pi(s,u) := half-surface of the box whose sides are the products of the form VALUES
        for (s_, t_) in test_pts:
            u_ = t_ * s_
            vals = [a * s_ + b * u_ for (a, b) in FORMS]
            sides = [1, 1, 1]
            for k in range(3):
                for i in cl[k]:
                    sides[k] *= vals[i]
            F_direct = sides[0] * sides[1] + sides[1] * sides[2] + sides[0] * sides[2]
            rsides = [vals[i] * vals[j] * vals[m] for (i, j, m) in ROWS]
            FR_direct = rsides[0] * rsides[1] + rsides[1] * rsides[2] + rsides[0] * rsides[2]
            assert F_direct == sum(s_ ** (9 - sizes[k]) * peval(G[k], t_) for k in range(3))
            assert FR_direct == s_ ** 6 * peval(fR, t_)
            if kind == "balanced":
                assert F_direct - FR_direct == s_ ** 6 * peval(d, t_)
            else:
                assert F_direct - FR_direct >= s_ ** 6 * peval(d, t_)      # the bound used in (b), s >= 1
            consistency_checks += 1
        if not d:
            verdict[key] = (kind, "IDENTICALLY_ZERO")
            continue
        okS, info = sturm_positive_on(d, T_LO, T_HI)
        okB, pieces, depth = bernstein_positive_on(d, T_LO, T_HI)
        deg_counter[(kind, len(d) - 1)] += 1
        bern_pieces[pieces] += 1
        bern_depth[depth] += 1
        if len(sturm_chain(d)[-1]) > 1:
            nonsquarefree += 1
        if okS and okB:
            verdict[key] = (kind, "STRICT")
        else:
            verdict[key] = (kind, "FAIL sturm=%s (%s) bernstein=%s" % (okS, info, okB))

    print("polynomial model vs. direct definition of F_pi at exact rational points: %d checks passed" % consistency_checks)
    print("partitions by class sizes:", dict(size_counter))
    print("degrees of the tested polynomials (kind, degree) -> count:", dict(sorted(deg_counter.items())))
    print("polynomials with a repeated factor (non-squarefree):", nonsquarefree)
    print("Bernstein certificates: #pieces -> #polynomials:", dict(sorted(bern_pieces.items())))
    print("Bernstein certificates: max subdivision depth -> #polynomials:", dict(sorted(bern_depth.items())))

    # --- tally over all 3^9 labelled maps ---------------------------------------
    # For EVERY labelled map the test polynomial is recomputed directly from the map
    # (no canonicalisation) and compared with the polynomial that was certified for its
    # partition; this guards against a bookkeeping error in canon()/classes().
    tally = Counter()
    maps_by_sizes = Counter()
    zero_maps = []
    for pi in all_maps():
        key = canon(pi)
        kind, v = verdict[key]
        cl = [[i for i in range(9) if pi[i] == k] for k in range(3)]
        sizes = [len(c) for c in cl]
        maps_by_sizes[tuple(sorted(sizes, reverse=True))] += 1
        G = [prod_poly([i for i in range(9) if pi[i] != k]) for k in range(3)]
        if sizes == [3, 3, 3]:
            d = psub(padd(padd(G[0], G[1]), G[2]), fR)
            assert kind == "balanced"
        else:
            d = []
            for k in range(3):
                if sizes[k] <= 3:
                    d = padd(d, G[k])
            d = psub(d, fR)
            assert kind == "unbalanced"
        assert d == polys[key][1], "label-symmetry bookkeeping error"
        tally[(kind, v)] += 1
        if v == "IDENTICALLY_ZERO":
            zero_maps.append(pi)
    print("labelled maps by class sizes:", dict(maps_by_sizes))
    print("every labelled map's polynomial recomputed directly and matched to its certified partition polynomial: True")
    print()
    print("TALLY over all 3^9 = %d maps:" % sum(tally.values()))
    for k in sorted(tally):
        print("   %-12s %-20s %6d" % (k[0], k[1], tally[k]))
    zero_keys = sorted({canon(pi) for pi in zero_maps})
    print("maps with F_pi == F_R identically: %d ; their partitions: %s"
          % (len(zero_maps), [label_block(k) for k in zero_keys]))
    special = set()
    import itertools
    for perm in itertools.permutations(range(3)):
        special.add(tuple(perm[i // 3] for i in range(9)))     # row labellings
        special.add(tuple(perm[i % 3] for i in range(9)))      # column labellings
    print("the identically-zero maps are exactly the 12 row/column labellings:",
          set(zero_maps) == special and len(special) == 12)
    all_ok = (set(zero_maps) == special
              and tally[("balanced", "IDENTICALLY_ZERO")] == 12
              and tally[("balanced", "STRICT")] == 1680 - 12
              and tally[("unbalanced", "STRICT")] == 3 ** 9 - 1680
              and sum(tally.values()) == 3 ** 9)
    print("CLAIM 3 (all real points of the closed cone): %s" % ("PROVED" if all_ok else "NOT PROVED"))
    print("   12 ties, %d strict balanced, %d strict unbalanced, total strict = %d (claimed 19671)"
          % (tally[("balanced", "STRICT")], tally[("unbalanced", "STRICT")],
             tally[("balanced", "STRICT")] + tally[("unbalanced", "STRICT")]))

    # --- tightness: the closest balanced competitors (exact values, shown as floats)
    print()
    print("Closest balanced competitors: relative gap d_pi(t)/f_R(t) at the two ends and at 3 interior points")
    rows = []
    pts = [T_LO, Fraction(-3), Fraction(-1), Fraction(0), T_HI]
    for key, (kind, d) in polys.items():
        if kind != "balanced" or not d:
            continue
        rel = [peval(d, t) / peval(fR, t) for t in pts]
        rows.append((min(rel), key, rel))
    rows.sort()
    for m, key, rel in rows[:8]:
        print("   min rel gap %.3e  %s  rel gaps at t=%s: %s"
              % (float(m), label_block(key), [str(p) for p in pts], ["%.3e" % float(x) for x in rel]))
    # smallest unbalanced margin
    rows = []
    for key, (kind, d) in polys.items():
        if kind != "unbalanced":
            continue
        rel = [peval(d, t) / peval(fR, t) for t in pts]
        rows.append((min(rel), key, rel))
    rows.sort()
    print("Closest unbalanced maps (sufficient-condition margin h_pi/f_R at the same points):")
    for m, key, rel in rows[:3]:
        print("   min margin %.3f  %s  sizes %s" % (float(m), label_block(key), [len(c) for c in classes(key)]))

    # --- universal bound for unbalanced maps (third, map-independent argument) ----
    print()
    print("Universal bound for ALL unbalanced maps at once:")
    # the two largest forms on I are L22 and L33 (order is constant on I, Claim 2)
    big = [4, 8]
    for i in range(9):
        if i in big:
            continue
        for j in big:
            da, db = FORMS[j][0] - FORMS[i][0], FORMS[j][1] - FORMS[i][1]
            assert da + db * T_LO > 0 and da + db * T_HI > 0
    M7 = prod_poly([i for i in range(9) if i not in big])
    # every VALUE L_i = s*l_i(t) exceeds 1 as soon as s >= 2/5 (l_i > 5/2 on I):
    for (a, b) in FORMS:
        assert Fraction(2, 5) * (a + b * T_LO) > 1 and Fraction(2, 5) * (a + b * T_HI) > 1
    print("   M7(t) = product of the seven smallest l_i (all but L22, L33; the order of the nine values is")
    print("   constant on the cone).  For s >= 2/5 every VALUE L_i = s*l_i(t) is > 1.  An unbalanced map has a")
    print("   class k with n_k <= 2; its term prod_{i not in A_k} L_i is a product of >= 7 values, each > 1,")
    print("   hence >= the product of the seven smallest values = s^7 M7(t).  So F_pi >= s^7 M7(t), and for")
    print("   s >= 1 this is >= s^6 M7(t).")
    okS, info = sturm_positive_on(psub(M7, fR), T_LO, T_HI)
    okB, pieces, depth = bernstein_positive_on(psub(M7, fR), T_LO, T_HI)
    print("   M7(t) - f_R(t) > 0 on I:  Sturm %s, Bernstein %s (%d piece(s))  => F_pi > s^6 f_R = F_R for s >= 1"
          % (okS, okB, pieces))
    assert okS and okB
    # slack: c*M7 - f_R > 0 for c = 2/5  => unbalanced part of Claim 3 even holds for all s >= 2/5
    c = Fraction(2, 5)
    okS2, _ = sturm_positive_on(psub(pscale(M7, c), fR), T_LO, T_HI)
    okB2, _, _ = bernstein_positive_on(psub(pscale(M7, c), fR), T_LO, T_HI)
    print("   slack: (2/5)*M7(t) - f_R(t) > 0 on I: Sturm %s, Bernstein %s  (so for unbalanced maps s >= 1 could"
          % (okS2, okB2))
    print("          be weakened to s >= 2/5: F_pi >= s^7 M7 = s^6 * s*M7 >= s^6 * (2/5) M7 > s^6 f_R)")
    assert okS2 and okB2
    c = Fraction(1, 3)
    okS3, info3 = sturm_positive_on(psub(pscale(M7, c), fR), T_LO, T_HI)
    print("   (1/3)*M7(t) - f_R(t) > 0 on I: %s (%s)" % (okS3, info3))
    print()
    print("runtime: %.1f s" % (time.time() - t_start))


if __name__ == "__main__":
    main()
