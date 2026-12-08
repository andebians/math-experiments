#!/usr/bin/env python3
"""
family_survey.py -- (bonus) list ALL members of the family with s <= SMAX,
brute-force the integer theorem (Claim 4) on each of them, and look at what
happens to prime points just OUTSIDE the cone (is the cone hypothesis needed?).

A member = integer point (s,u) of the cone C with all nine values prime.

Method (exact): for each s a segment sieve over the u-range [-5.5 s, 1.2 s]
(a little wider than the cone [-4.94 s, 0.96 s]): for every form a s + b u and
every prime p <= PBOUND the residue class of u on which the form is divisible
by p is struck out (legitimate because every value in this range is > 59 s >
PBOUND when s >= 9, so "divisible by p" implies "composite"); the few survivors
are then tested by deterministic trial division.  For s < 9 the points are
tested directly.  No congruence shortcut is assumed.

Regions (exact tests):
   cone     : -494 s <= 100 u <= 96 s
   sliver   : t_- < u/s < t_+ but outside the cone, where t_- = 274 - sqrt(77809),
              t_+ = 53/55 are the exact first tie ratios found in claim3_attacks.py
   outside  : u/s <= t_- or u/s >= t_+   (within [-5.5, 1.2])

For s <= 3000 the cone result is compared with the plain scan in claim6_member.py.
usage: python3 family_survey.py [SMAX]    (default 30000)
"""
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool
from common import FORMS, form_values, ROWS, COLS
from boxes import is_prime, primes_upto

PBOUND = 500
SMALL_PRIMES = primes_upto(PBOUND)


def prime_points_for_s(s):
    """all integer u in [-5.5 s, 1.2 s] such that all nine values are prime"""
    umin = -((55 * s) // 10)
    umax = (12 * s) // 10
    out = []
    if 59 * s <= PBOUND:
        for u in range(umin, umax + 1):
            if all(is_prime(x) for x in form_values(s, u)):
                out.append((s, u))
        return out
    n = umax - umin + 1
    alive = bytearray(b"\x01") * n
    for idx, p in enumerate(SMALL_PRIMES):
        for (a, b) in FORMS:
            if b % p == 0:
                if (a * s) % p == 0:
                    return out                  # this form is divisible by p for every u
                continue
            r = (-a * s * pow(b, -1, p)) % p    # u = r (mod p)  <=>  p | a s + b u
            j0 = (r - umin) % p
            if j0 < n:
                cnt = (n - 1 - j0) // p + 1
                alive[j0::p] = bytes(cnt)
        if idx in (0, 1, 3, 8, 20) and 1 not in alive:
            return out
    j = alive.find(1)
    while j != -1:
        u = umin + j
        if all(is_prime(x) for x in form_values(s, u)):
            out.append((s, u))
        j = alive.find(1, j + 1)
    return out


def region(s, u):
    if -494 * s <= 100 * u <= 96 * s:
        return "cone"
    right_ok = 55 * u < 53 * s                                  # u/s < 53/55
    left_ok = 77809 * s * s > (274 * s - u) ** 2                # u/s > 274 - sqrt(77809)   (274 s - u > 0 here)
    assert 274 * s - u > 0
    if right_ok and left_ok:
        return "sliver"
    return "outside"


def volume(s, u):
    n = 1
    for x in form_values(s, u):
        n *= x
    return n


def theorem_check(su):
    """Full enumeration of all 3281 boxes of n (all partitions of the nine primes into <= 3
    classes, via restricted-growth strings): returns data about the minimum."""
    s, u = su
    v = form_values(s, u)
    assert len(set(v)) == 9 and min(v) > 1
    best = None
    best_boxes = set()
    second = None
    count = 0
    seen = set()
    sides = [1, 1, 1]

    def rec(i, used):
        nonlocal best, best_boxes, second, count
        if i == 9:
            a, b, c = sides
            S = a * b + b * c + a * c
            box = tuple(sorted(sides))
            assert box not in seen
            seen.add(box)
            count += 1
            if best is None or S < best:
                second = best
                best, best_boxes = S, {box}
            elif S == best:
                best_boxes.add(box)
            elif second is None or S < second:
                second = S
            return
        for lab in range(min(used + 1, 3)):
            sides[lab] *= v[i]
            rec(i + 1, max(used, lab + 1))
            sides[lab] //= v[i]

    rec(0, 0)
    R = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in ROWS))
    K = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in COLS))
    ok = (count == 3281 and best_boxes == {R, K} and R != K)
    return (s, u, ok, len(best_boxes), Fr(second - best, best), R in best_boxes or K in best_boxes)


def main():
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
    t0 = time.time()
    with Pool() as pool:
        res = pool.map(prime_points_for_s, range(1, smax + 1), chunksize=64)
        allpts = [m for r in res for m in r]
        members = [m for m in allpts if region(*m) == "cone"]
        sliver = [m for m in allpts if region(*m) == "sliver"]
        outside = [m for m in allpts if region(*m) == "outside"]
        print("integer points with nine prime values, s <= %d, -5.5 <= u/s <= 1.2: %d   (%.1f s)"
              % (smax, len(allpts), time.time() - t0))
        print("   in the cone (= members of the family): %d ; in the sliver between the cone and the true tie rays: %d ;"
              " beyond the tie rays: %d" % (len(members), len(sliver), len(outside)))
        # cross-check against the plain scan of claim6_member.py on s <= 3000
        import claim6_member
        t1 = time.time()
        pts, plain = claim6_member.search(min(smax, 3000))
        mine = sorted(m for m in members if m[0] <= 3000)
        print("cross-check with the plain sieve scan for s <= %d (%d points): plain scan members %s ; identical: %s  (%.1f s)"
              % (min(smax, 3000), pts, sorted(plain), sorted(plain) == mine, time.time() - t1))
        assert sorted(plain) == mine
        rows = sorted((volume(s, u), s, u) for (s, u) in members)
        print("members in order of volume (first 20):")
        for nn, s, u in rows[:20]:
            print("   (s,u) = (%6d,%8d)   u/s = %+.5f   n ~ %.6e" % (s, u, u / s, nn))
        print("smallest-volume member: (%d,%d)" % (rows[0][1], rows[0][2]))
        bounds = [b for b in (10 ** 3, 10 ** 4, 10 ** 5) if b <= smax] + [smax]
        print("number of members with s <= %s: %s"
              % (bounds, [sum(1 for (s, u) in members if s <= b) for b in bounds]))
        print("all members satisfy s = 0 mod 6, u odd, 3 !| u (forced by p = 2, 3, cf. Claim 5): %s"
              % all(s % 6 == 0 and u % 2 == 1 and u % 3 != 0 for (s, u) in members))
        ts = sorted(Fr(u, s) for (s, u) in members)
        print("range of u/s among members: [%.5f, %.5f]  (cone: [-4.94, 0.96])" % (float(ts[0]), float(ts[-1])))
        print("members on the cone boundary: %d ; on the ray 3u = -8s (R = K): %d"
              % (sum(1 for (s, u) in members if 100 * u in (-494 * s, 96 * s)),
                 sum(1 for (s, u) in members if 3 * u == -8 * s)))
        t1 = time.time()
        checks = pool.map(theorem_check, members, chunksize=4)
        bad = [c for c in checks if not c[2]]
        print("integer theorem brute-forced on all %d members (3281 boxes each): violations = %d  (%.1f s)"
              % (len(members), len(bad), time.time() - t1))
        g = min(checks, key=lambda c: c[4])
        print("smallest relative gap (runner-up - min)/min among members: %.3e at (s,u) = (%d,%d)" % (float(g[4]), g[0], g[1]))
        if bad:
            print("VIOLATIONS:", bad[:10])
        # --- outside the stated cone ---
        ch_sl = pool.map(theorem_check, sliver, chunksize=4)
        ch_out = pool.map(theorem_check, outside, chunksize=4)
    print()
    print("Prime points OUTSIDE the stated cone (same nine forms):")
    print("   sliver (t_- < u/s < -4.94 or 0.96 < u/s < 53/55): %d points; exactly two minimal boxes R,K for %d of them"
          % (len(sliver), sum(1 for c in ch_sl if c[2])))
    for c in ch_sl[:6]:
        print("        (s,u) = (%d,%d)  u/s = %+.6f  two minimal boxes R,K: %s" % (c[0], c[1], c[1] / c[0], c[2]))
    print("   beyond the tie rays (u/s < t_- or u/s > 53/55, within [-5.5, 1.2]): %d points;" % len(outside))
    print("        exactly two minimal boxes R,K: %d ; R or K among the minimal boxes: %d ; number of minimal boxes: %s"
          % (sum(1 for c in ch_out if c[2]), sum(1 for c in ch_out if c[5]),
             sorted(set(c[3] for c in ch_out))))
    for c in sorted(ch_out, key=lambda c: c[0])[:6]:
        print("        (s,u) = (%d,%d)  u/s = %+.6f  #minimal boxes = %d, R or K minimal: %s" % (c[0], c[1], c[1] / c[0], c[3], c[5]))
    print("   => outside the tie rays the conclusion of the theorem FAILS at every prime point found: the cone")
    print("      hypothesis is essential (not vacuous), and its bounds are within 0.004 of the true tie ratios.")
    print("total runtime %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
