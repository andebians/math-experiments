#!/usr/bin/env python3
"""
claim7_published.py -- Claim 7: cross-check of my box-enumeration code on the three
published examples, by exact full enumeration over ALL divisor triples (no
squarefreeness assumed).  Also a self-test of the enumerator against a naive
nested-loop enumeration for small n.
"""
import time
from fractions import Fraction as Fr
from boxes import (factorize, divisors_from_factorization, k_boxes, half_surface,
                   surface_table, is_prime)


def naive_boxes(n, k, lo=1):
    """All nondecreasing k-tuples of positive integers with product n: plain loops over
    ALL integers (no divisor machinery) -- only for small n, as a reference."""
    if k == 1:
        if n >= lo:
            yield (n,)
        return
    a = lo
    while a ** k <= n:
        if n % a == 0:
            for rest in naive_boxes(n // a, k - 1, a):
                yield (a,) + rest
        a += 1


def report(name, n, claimed_boxes=None, claimed_min=None, claimed_next=None):
    t0 = time.time()
    fac = factorize(n)
    divs = divisors_from_factorization(fac)
    chk = 1
    for p, e in fac.items():
        assert is_prime(p)
        chk *= p ** e
    assert chk == n
    tab = surface_table(n, 3, divs)
    keys = sorted(tab)
    total = sum(len(v) for v in tab.values())
    mins = sorted(tab[keys[0]])
    print("%s = %d" % (name, n))
    print("   factorisation: %s ; number of divisors: %d ; number of 3-boxes: %d"
          % (" * ".join("%d^%d" % (p, e) if e > 1 else str(p) for p, e in sorted(fac.items())), len(divs), total))
    print("   minimum half-surface: %d ; attained by %d box(es): %s" % (keys[0], len(mins), mins))
    print("   next smallest half-surface: %d  attained by %s ; relative gap %.3e"
          % (keys[1], sorted(tab[keys[1]]), float(Fr(keys[1] - keys[0], keys[0]))))
    ok = True
    if claimed_boxes is not None:
        cb = sorted(tuple(sorted(b)) for b in claimed_boxes)
        for b in cb:
            p = 1
            for a in b:
                p *= a
            assert p == n, "claimed box does not have volume n"
        good = (mins == cb)
        ok &= good
        print("   claimed minimal boxes %s : EXACTLY these are minimal: %s" % (cb, good))
    if claimed_min is not None:
        ok &= keys[0] == claimed_min
        print("   claimed minimum %d matches: %s" % (claimed_min, keys[0] == claimed_min))
    if claimed_next is not None:
        ok &= keys[1] == claimed_next
        print("   claimed next value %d matches: %s" % (claimed_next, keys[1] == claimed_next))
    print("   (%.2f s)" % (time.time() - t0))
    return ok, mins, keys


def main():
    print("=" * 78)
    print("Self-test of the enumerator against naive loops (all n <= 3000, k = 2, 3, 4)")
    print("=" * 78)
    t0 = time.time()
    cnt = 0
    for k in (2, 3, 4):
        for n in range(1, 3001):
            a = sorted(k_boxes(n, k))
            b = sorted(naive_boxes(n, k))
            assert a == b, (n, k)
            assert len(set(a)) == len(a)
            for box in a:
                p = 1
                for x in box:
                    p *= x
                assert p == n and list(box) == sorted(box)
            cnt += len(a)
    print("enumerators agree on all cases; total boxes compared: %d  (%.1f s)" % (cnt, time.time() - t0))
    # half-surface definition check: S = sum n/a_i ; for k = 3 equals ab+bc+ca
    for (a, b, c) in ((1183, 1617, 1690), (2, 3, 5), (7, 7, 7)):
        assert half_surface((a, b, c)) == a * b + b * c + c * a
    print("half_surface((a,b,c)) == ab+bc+ca: ok")

    print()
    print("=" * 78)
    print("CLAIM 7: published examples")
    print("=" * 78)
    ok0, _, _ = report("n0", 3232819590, [(1183, 1617, 1690), (1274, 1365, 1859)], 6644911)
    print()
    ok1, _, _ = report("n1", 31675202790, [(2645, 3381, 3542), (2695, 3174, 3703)], 30286837, 30323867)
    print()
    primes9 = [443, 631, 1103, 1601, 2309, 2707, 3499, 5171, 6299]
    N = 1
    for p in primes9:
        N *= p
    print("N = 443*631*1103*1601*2309*2707*3499*5171*6299 ; all nine factors prime: %s"
          % all(is_prime(p) for p in primes9))
    okN, mins, keys = report("N", N)
    print("   N has more than one minimal 3-box: %s (number of minimal boxes = %d)" % (len(mins) > 1, len(mins)))
    for box in mins:
        print("      box %s = %s" % (box, " x ".join("*".join(str(p) for p in primes9 if a % p == 0) for a in box)))
    print()
    print("CLAIM 7 summary: n0 %s, n1 %s, N more than one minimal box: %s" % (ok0, ok1, len(mins) > 1))


if __name__ == "__main__":
    main()
