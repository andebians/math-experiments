#!/usr/bin/env python3
"""
claim6_member.py -- Claim 6: the member (s,u) = (282,-275), full enumeration of all
3-boxes of its volume n, search for all members with s <= 320, and the question
whether that search decides "smallest volume in the whole family".

Exact integer / rational arithmetic only.
usage: python3 claim6_member.py [SMAX_EXTENDED]     (default 3000)
"""
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool
from common import (FORMS, NAMES, ROWS, COLS, T_LO, T_HI, form_values, prod_poly, pderiv,
                    peval, sturm_positive_on, bernstein_positive_on, all_partitions, classes,
                    ROW_KEY, COL_KEY, label_block)
from boxes import (is_prime, divisors_from_factorization, k_boxes, half_surface,
                   surface_table, sieve_flags)

CLAIMED_N = 436562491500608696898589560250102453026438043
CLAIMED_R = (713098228104019, 725978408549377, 843283023716761)
CLAIMED_K = (695757627910117, 751551633713821, 834890692964299)
CLAIMED_SMIN = 1731242814295558728543286416519
CLAIMED_NEXT = 1732645193080598213458106555247


def in_cone(s, u):
    return s >= 1 and -494 * s <= 100 * u <= 96 * s


def miller_rabin(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (bases 2..37); used only as a cross-check."""
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def brute_force_two_boxes(s, u):
    """For a member (nine distinct primes): enumerate ALL 3-boxes of n through its 512
    divisors; return (number of minimal boxes, minimal boxes == {R,K}, R != K, Smin, next)."""
    v = form_values(s, u)
    n = 1
    for x in v:
        n *= x
    divs = divisors_from_factorization({p: 1 for p in v})
    tab = surface_table(n, 3, divs)
    keys = sorted(tab)
    mins = sorted(tab[keys[0]])
    R = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in ROWS))
    K = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in COLS))
    return len(mins), sorted(mins) == sorted([R, K]), R != K, keys[0], keys[1], sum(len(x) for x in tab.values())


_SIEVE = None


def _init(limit):
    global _SIEVE
    _SIEVE = sieve_flags(limit)


def _scan_s(s):
    """all integer u with (s,u) in the cone and nine prime values (plain scan, no congruence shortcuts)"""
    out = []
    sv = _SIEVE
    umin = -((494 * s) // 100)
    umax = (96 * s) // 100
    A = [a * s for (a, b) in FORMS]
    B = [b for (a, b) in FORMS]
    cnt = 0
    for u in range(umin, umax + 1):
        cnt += 1
        ok = True
        for i in (6, 7, 2, 3, 1, 5, 0, 4, 8):       # order irrelevant for correctness
            if not sv[A[i] + B[i] * u]:
                ok = False
                break
        if ok:
            out.append((s, u))
    return cnt, out


def search(smax):
    limit = max(a * smax + abs(b) * 5 * smax for (a, b) in FORMS) + 10
    with Pool(initializer=_init, initargs=(limit,)) as pool:
        res = pool.map(_scan_s, range(1, smax + 1), chunksize=8)
    pts = sum(r[0] for r in res)
    members = [m for r in res for m in r[1]]
    return pts, members


def volume(s, u):
    n = 1
    for x in form_values(s, u):
        n *= x
    return n


def main():
    smax_ext = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    t_start = time.time()
    # self-test of the primality routines against each other (sieve vs trial division vs Miller-Rabin)
    sv = sieve_flags(300000)
    assert all(bool(sv[x]) == is_prime(x) == miller_rabin(x) for x in range(300001))
    print("self-test: sieve == trial division == Miller-Rabin for all integers <= 300000: True")
    s0, u0 = 282, -275
    print("=" * 78)
    print("CLAIM 6: the member (s,u) = (282,-275)")
    print("=" * 78)
    print("in cone: %s   (-494*282 = %d <= 100*u = %d <= 96*282 = %d)" % (in_cone(s0, u0), -494 * s0, 100 * u0, 96 * s0))
    v = form_values(s0, u0)
    for name, x in zip(NAMES, v):
        print("   %s = %7d   prime (trial division): %s   prime (Miller-Rabin cross-check): %s"
              % (name, x, is_prime(x), miller_rabin(x)))
    assert all(is_prime(x) for x in v) and all(miller_rabin(x) for x in v)
    print("all nine prime: True ; pairwise distinct: %s" % (len(set(v)) == 9))
    n = volume(s0, u0)
    print("n = %d" % n)
    print("claimed n matches: %s   (number of digits: %d)" % (n == CLAIMED_N, len(str(n))))
    R = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in ROWS))
    K = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in COLS))
    print("row box    R = %s   matches claim: %s" % (R, R == CLAIMED_R))
    print("column box K = %s   matches claim: %s" % (K, K == CLAIMED_K))
    print("half-surface(R) = %d" % half_surface(R))
    print("half-surface(K) = %d" % half_surface(K))
    print("both equal the claimed minimum %d: %s" % (CLAIMED_SMIN, half_surface(R) == half_surface(K) == CLAIMED_SMIN))

    print()
    print("Full enumeration of all factorisations n = a*b*c (a <= b <= c) through the 512 divisors of n:")
    divs = divisors_from_factorization({p: 1 for p in v})
    assert len(divs) == 512 and divs[-1] == n
    tab = surface_table(n, 3, divs)
    keys = sorted(tab)
    total = sum(len(x) for x in tab.values())
    print("   number of 3-boxes of volume n: %d (expected (3^9+3)/6 = %d)" % (total, (3 ** 9 + 3) // 6))
    print("   number of distinct half-surface values: %d" % len(keys))
    print("   minimum half-surface: %d   == claimed: %s" % (keys[0], keys[0] == CLAIMED_SMIN))
    print("   boxes attaining it (%d): %s" % (len(tab[keys[0]]), sorted(tab[keys[0]])))
    print("   == {R, K} exactly: %s ;  R != K: %s" % (sorted(tab[keys[0]]) == sorted([R, K]), R != K))
    print("   next smallest half-surface: %d   == claimed: %s" % (keys[1], keys[1] == CLAIMED_NEXT))
    print("   boxes attaining the next value: %s" % sorted(tab[keys[1]]))
    print("   relative gap (next - min)/min = %.6e" % (Fr(keys[1] - keys[0], keys[0])))
    # second, independent enumeration: all 3^9 labelled maps of the nine primes
    from itertools import product
    best = {}
    for pi in product(range(3), repeat=9):
        side = [1, 1, 1]
        for x, lab in zip(v, pi):
            side[lab] *= x
        S = side[0] * side[1] + side[1] * side[2] + side[0] * side[2]
        best.setdefault(S, set()).add(tuple(sorted(side)))
    k2 = sorted(best)
    print("   cross-check via all 3^9 = 19683 labelled maps: min %s, minimal boxes %s, next %s, #boxes %d"
          % (k2[0] == keys[0], sorted(best[k2[0]]) == sorted(tab[keys[0]]), k2[1] == keys[1],
             sum(len(x) for x in best.values())))
    # which maps give the next value
    for key in all_partitions():
        cl = classes(key)
        side = [1, 1, 1]
        for lab, c in enumerate(cl):
            for i in c:
                side[lab] *= v[i]
        if side[0] * side[1] + side[1] * side[2] + side[0] * side[2] == keys[1]:
            print("   the runner-up box is the partition %s" % label_block(key))

    print()
    print("=" * 78)
    print("Search: all integer points of the cone with s <= 320 and nine prime values")
    print("=" * 78)
    t0 = time.time()
    pts, members = search(320)
    print("integer points of the cone with 1 <= s <= 320 scanned: %d  (%.1f s)" % (pts, time.time() - t0))
    print("members found: %d" % len(members))
    rows = sorted((volume(s, u), s, u) for (s, u) in members)
    for nn, s, u in rows:
        print("   (s,u) = (%4d,%6d)  t = u/s = %+.5f  n = %d" % (s, u, u / s, nn))
    if rows:
        print("smallest volume among them: (s,u) = (%d,%d), n = %d" % (rows[0][1], rows[0][2], rows[0][0]))
        print("   is (282,-275): %s" % ((rows[0][1], rows[0][2]) == (282, -275)))
    for (s, u) in members:
        assert all(is_prime(x) for x in form_values(s, u))           # independent of the sieve
    # independent rescan: single process, no sieve, trial division, cone test by the defining inequalities
    t0 = time.time()
    members2 = []
    pts2 = 0
    for s in range(1, 321):
        for u in range(-5 * s - 2, s + 3):
            if not in_cone(s, u):
                continue
            pts2 += 1
            if all(is_prime(x) for x in form_values(s, u)):
                members2.append((s, u))
    print("independent rescan (no sieve, no multiprocessing, trial division): %d points, members %s  (%.1f s)"
          % (pts2, members2, time.time() - t0))
    assert pts2 == pts and sorted(members2) == sorted(members)

    print()
    print("Is s <= 320 enough to decide 'smallest volume in the whole family'?")
    P = prod_poly(range(9))                     # n(s, t s) = s^9 * P(t)
    dP = pderiv(P)
    okS = sturm_positive_on(dP, T_LO, T_HI)[0]
    okB = bernstein_positive_on(dP, T_LO, T_HI)[0]
    print("   n(s, t s) = s^9 P(t), P = product of the nine l_i (degree 9).  P'(t) > 0 on [-4.94, 0.96]:")
    print("      Sturm %s, Bernstein %s  => min over the cone interval is P(-494/100)" % (okS, okB))
    assert okS and okB
    Pmin = peval(P, T_LO)
    print("   P(-494/100) = %s  (~%.6e)" % (Pmin, float(Pmin)))
    n0 = CLAIMED_N
    S1 = 1
    while S1 ** 9 * Pmin <= n0:
        S1 += 1
    print("   smallest integer S1 with S1^9 * P(-494/100) > n(282,-275): S1 = %d" % S1)
    print("      check: %d^9*Pmin > n0: %s ; %d^9*Pmin > n0: %s" % (S1, S1 ** 9 * Pmin > n0, S1 - 1, (S1 - 1) ** 9 * Pmin > n0))
    print("   => every point of the cone with s >= %d has volume > n(282,-275); a complete search of" % S1)
    print("      s <= %d already decides minimality, so s <= 320 is (more than) enough." % (S1 - 1))
    smaller = [(s, u) for (nn, s, u) in rows if nn < n0]
    print("   members with s <= 320 and volume < n(282,-275): %s" % smaller)
    print("   => (282,-275) has the smallest volume in the whole family: %s" % (not smaller and (n0, 282, -275) in rows))

    print()
    print("=" * 78)
    print("Extended search s <= %d (information; plain scan, no congruence shortcuts)" % smax_ext)
    print("=" * 78)
    t0 = time.time()
    pts, members = search(smax_ext)
    print("integer points scanned: %d ; members found: %d  (%.1f s)" % (pts, len(members), time.time() - t0))
    rows = sorted((volume(s, u), s, u) for (s, u) in members)
    print("the 12 members of smallest volume:")
    for nn, s, u in rows[:12]:
        print("   (s,u) = (%5d,%7d)  n = %d" % (s, u, nn))
    print("congruences predicted by Claim 5 analysis: all members have s = 0 mod 6 and u odd, 3 !| u: %s"
          % all(s % 6 == 0 and u % 2 == 1 and u % 3 != 0 for (s, u) in members))
    print("members with |t - (-8/3)| = 0 (on the R=K ray): %d ; on the cone boundary: %d"
          % (sum(1 for (s, u) in members if 3 * u == -8 * s),
             sum(1 for (s, u) in members if 100 * u in (-494 * s, 96 * s))))
    # brute-force the THEOREM (Claim 4) on every member found: exactly two minimal boxes, R and K
    t0 = time.time()
    bad = []
    mingap = None
    for (s, u) in members:
        vv = form_values(s, u)
        assert all(is_prime(x) for x in vv) and len(set(vv)) == 9
        cnt, isRK, distinct, smin, snext, total = brute_force_two_boxes(s, u)
        if not (cnt == 2 and isRK and distinct and total == 3281):
            bad.append((s, u, cnt, isRK, distinct))
        g = Fr(snext - smin, smin)
        if mingap is None or g < mingap[0]:
            mingap = (g, s, u)
    print("brute-force check of the theorem on all %d members (full enumeration of the 3281 boxes each): violations = %d  (%.1f s)"
          % (len(members), len(bad), time.time() - t0))
    if mingap:
        print("smallest relative gap between minimum and runner-up among members: %.3e at (s,u) = (%d,%d)"
              % (float(mingap[0]), mingap[1], mingap[2]))
    if bad:
        print("VIOLATIONS:", bad[:10])
    print()
    print("total runtime: %.1f s" % (time.time() - t_start))


if __name__ == "__main__":
    main()
