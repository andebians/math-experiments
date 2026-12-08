#!/usr/bin/env python3
"""
claim8_lifting.py -- Claim 8 (lifting lemma): exhaustive exact test, and a
step-by-step numerical audit of every line of the offered proof.

Statement.  k >= 2, n >= 1, T prime, T does not divide n, T^k > n.  Then the
minimal (k+1)-boxes of volume T*n are exactly the boxes B u {T}, B a minimal
k-box of volume n.

For every tested triple (k, n, T) (T prime, T !| n, T on BOTH sides of the
threshold n^(1/k)) the script enumerates ALL (k+1)-boxes of T*n and ALL k-boxes
of n and
  * audits the proof steps on every single (k+1)-box:
      (P1) exactly one side is divisible by T; write it T*m, m | n;
      (P2) half-surface = n/m + T*m*S(a), a = the other k sides (volume n/m);
      (P3) for m >= 2, with a_1 = smallest side of a and b = (m a_1, a_2..a_k):
           b is a k-box of n and  m*S(a) = S(b) + (m-1)*a_2*...*a_k ;
      (P4) a_1^k <= n/m, hence (a_2...a_k)^k >= (n/m)^(k-1);
      (P5) if T^k > n/m (i.e. T^k * m > n) then half-surface > n + T*Smin(n);
  * compares the set of minimal (k+1)-boxes of T*n with the lifted set.
usage: python3 claim8_lifting.py [N2 N3 N4]   (upper limits of n for k = 2,3,4)
"""
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool
from boxes import divisors, k_boxes, half_surface, primes_upto

PRIMES = primes_upto(2000)


def iroot(n, k):
    """floor(n^(1/k)) exactly."""
    r = int(round(n ** (1.0 / k)))
    while r ** k > n:
        r -= 1
    while (r + 1) ** k <= n:
        r += 1
    return r


def work(args):
    k, n = args
    divs_n = divisors(n)
    # all k-boxes of n
    tab = {}
    for box in k_boxes(n, k, divs_n):
        tab.setdefault(half_surface(box, n), []).append(box)
    smin = min(tab)
    Mk = sorted(tab[smin])
    allk = set()
    for v in tab.values():
        allk.update(v)
    pmin = divs_n[1] if n > 1 else None          # smallest prime factor of n
    tmax = 2 * iroot(n, k) + 12
    res = {"above": 0, "below": 0, "fail_above": [], "fail_below": [], "boxes": 0,
           "proof_viol": [], "fail_refined": [], "below_ok": 0}
    for T in PRIMES:
        if T > tmax:
            break
        if n % T == 0:
            continue
        TN = T * n
        divs_TN = sorted(set(divs_n) | {T * d for d in divs_n})
        best = None
        best_boxes = []
        for box in k_boxes(TN, k + 1, divs_TN):
            res["boxes"] += 1
            S = half_surface(box, TN)
            # ---- proof audit ----
            withT = [x for x in box if x % T == 0]
            if len(withT) != 1:
                res["proof_viol"].append(("P1", k, n, T, box))
                continue
            m = withT[0] // T
            a = list(box)
            a.remove(withT[0])                     # the other k sides, still sorted
            vol_a = n // m
            if n % m != 0:
                res["proof_viol"].append(("P1b", k, n, T, box))
            Sa = half_surface(a, vol_a)
            if S != vol_a + T * m * Sa:
                res["proof_viol"].append(("P2", k, n, T, box))
            if m == 1:
                if tuple(a) not in allk or S != n + T * Sa or S < n + T * smin:
                    res["proof_viol"].append(("m=1", k, n, T, box))
            else:
                b = tuple(sorted([m * a[0]] + a[1:]))
                rest = 1
                for x in a[1:]:
                    rest *= x
                if b not in allk:
                    res["proof_viol"].append(("P3a", k, n, T, box))
                Sb = half_surface(b, n)
                if m * Sa != Sb + (m - 1) * rest or Sb < smin:
                    res["proof_viol"].append(("P3", k, n, T, box))
                if a[0] ** k > vol_a or rest ** k < vol_a ** (k - 1):
                    res["proof_viol"].append(("P4", k, n, T, box))
                if T ** k * m > n and not (S > n + T * smin):
                    res["proof_viol"].append(("P5", k, n, T, box))
            # ---- minimum bookkeeping ----
            if best is None or S < best:
                best, best_boxes = S, [box]
            elif S == best:
                best_boxes.append(box)
        lifted = sorted(tuple(sorted(B + (T,))) for B in Mk)
        holds = (sorted(best_boxes) == lifted) and best == n + T * smin
        above = T ** k > n
        assert T ** k != n
        if above:
            res["above"] += 1
            if not holds:
                res["fail_above"].append((k, n, T, sorted(best_boxes), lifted))
        else:
            res["below"] += 1
            if holds:
                res["below_ok"] += 1
            else:
                res["fail_below"].append((k, n, T, Fr(T ** k, n), sorted(best_boxes), lifted, best, n + T * smin))
        if pmin is not None and T ** k * pmin > n and not holds:
            res["fail_refined"].append((k, n, T))
    return res


def run(k, nmax, pool):
    t0 = time.time()
    results = pool.map(work, [(k, n) for n in range(1, nmax + 1)], chunksize=16)
    above = sum(r["above"] for r in results)
    below = sum(r["below"] for r in results)
    below_ok = sum(r["below_ok"] for r in results)
    boxes = sum(r["boxes"] for r in results)
    fail_above = [x for r in results for x in r["fail_above"]]
    fail_below = [x for r in results for x in r["fail_below"]]
    proof_viol = [x for r in results for x in r["proof_viol"]]
    fail_refined = [x for r in results for x in r["fail_refined"]]
    print("k = %d, 1 <= n <= %d, all primes T !| n with T <= 2*floor(n^(1/k)) + 12:" % (k, nmax))
    print("   (n,T) pairs with T^k > n: %d ; with T^k < n: %d ; (k+1)-boxes enumerated: %d  (%.1f s)"
          % (above, below, boxes, time.time() - t0))
    print("   violations of a proof step (P1..P5) on any box: %d %s" % (len(proof_viol), proof_viol[:3]))
    print("   (i)  COUNTEREXAMPLES with T^k > n: %d %s" % (len(fail_above), fail_above[:3]))
    print("   (ii) below the threshold: conclusion FAILS for %d pairs, still holds for %d pairs" % (len(fail_below), below_ok))
    fail_below.sort(key=lambda x: (x[1], x[2]))
    for (kk, n, T, ratio, mins, lifted, best, liftS) in fail_below[:4]:
        print("        e.g. n = %d, T = %d (T^k = %d < n): minimal %d-boxes of T*n = %s (half-surface %d),"
              % (n, T, T ** kk, kk + 1, mins, best))
        print("             but lifted boxes = %s (half-surface %d)" % (lifted, liftS))
    if fail_below:
        worst = max(fail_below, key=lambda x: x[3])
        print("        largest ratio T^k/n among failures: %s ~ %.4f at n = %d, T = %d"
              % (worst[3], float(worst[3]), worst[1], worst[2]))
        # kinds of failure
        strictly_better = sum(1 for x in fail_below if x[6] < x[7])
        extra_tie = sum(1 for x in fail_below if x[6] == x[7])
        print("        failures where a non-lifted box is strictly better: %d ; where it only ties: %d"
              % (strictly_better, extra_tie))
    print("   refined hypothesis T^k > n/p_min(n) (what the proof really uses): failures = %d" % len(fail_refined))
    return len(fail_above), len(proof_viol), len(fail_below)


def squarefree_box_table(primes, k):
    """All k-boxes of the squarefree number prod(primes) (distinct primes!), enumerated as
    set partitions into <= k blocks (restricted-growth strings).  Returns
    (minimum half-surface, set of minimal boxes, number of boxes, second smallest value)."""
    m = len(primes)
    assert len(set(primes)) == m
    best = None
    best_boxes = set()
    second = None
    count = 0
    sides = [1] * k
    N = 1
    for p in primes:
        N *= p

    def rec(i, used):
        nonlocal best, best_boxes, second, count
        if i == m:
            S = sum(N // a for a in sides)
            count += 1
            if best is None or S < best:
                second = best
                best, best_boxes = S, {tuple(sorted(sides))}
            elif S == best:
                best_boxes.add(tuple(sorted(sides)))
            elif second is None or S < second:
                second = S
            return
        for lab in range(min(used + 1, k)):
            sides[lab] *= primes[i]
            rec(i + 1, max(used, lab + 1))
            sides[lab] //= primes[i]

    rec(0, 0)
    return best, best_boxes, count, second


def iroot_big(n, k):
    """floor(n^(1/k)) for big integers (Newton, exact)."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def mr(n):
    """deterministic Miller-Rabin for n < 3.3e24 (bases = first 12 primes)"""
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


def next_prime(x):
    x += 1
    while not mr(x):
        x += 1
    return x


def application():
    """End-to-end check of Claim 4 + Claim 8 on the member (282,-275)."""
    from common import form_values, ROWS, COLS
    from boxes import is_prime
    print("=" * 78)
    print("Application of the lemma to the member n = n(282,-275) (9 primes), k = 3 -> 4 -> 5")
    print("=" * 78)
    v = form_values(282, -275)
    n = 1
    for x in v:
        n *= x
    R = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in ROWS))
    K = tuple(sorted(v[i] * v[j] * v[k] for (i, j, k) in COLS))
    s3, m3, c3, _ = squarefree_box_table(v, 3)
    print("3-boxes of n: %d, minimal: %s  (== {R,K}: %s)" % (c3, sorted(m3), m3 == {R, K}))
    c = iroot_big(n, 3)
    assert c ** 3 <= n < (c + 1) ** 3
    print("floor(n^(1/3)) = %d ; smallest prime factor of n = %d ; floor((n/p_min)^(1/3)) = %d"
          % (c, min(v), iroot_big(n // min(v), 3)))
    T1 = next_prime(c)
    tests = [10007, 10 ** 9 + 7, next_prime(10 ** 12), next_prime(10 ** 13), next_prime(2 * 10 ** 13),
             next_prime(iroot_big(n // min(v), 3)), next_prime(10 ** 14), T1]
    for T in tests:
        assert T not in v
        t0 = time.time()
        prime_td = is_prime(T)                 # exact trial division
        assert prime_td and mr(T)
        s4, m4, c4, sec4 = squarefree_box_table(v + [T], 4)
        lifted = {tuple(sorted(R + (T,))), tuple(sorted(K + (T,)))}
        print("   T = %d (prime by trial division: %s), T^3 > n: %-5s T^3 > n/p_min: %-5s -> minimal 4-boxes of T*n: %d, "
              "equal to the two lifted boxes: %s   [%d boxes, %.1f s]"
              % (T, prime_td, T ** 3 > n, T ** 3 * min(v) > n, len(m4), m4 == lifted, c4, time.time() - t0))
        if m4 != lifted:
            print("        minimal 4-box(es) instead: %s" % sorted(m4))
        if T ** 3 > n:
            assert m4 == lifted and s4 == n + T * s3
    # second lift: T2 prime, T2 !| T1*n, T2^4 > T1*n
    T2 = next_prime(T1)
    assert is_prime(T2) and T2 ** 4 > T1 * n
    t0 = time.time()
    s5, m5, c5, sec5 = squarefree_box_table(v + [T1, T2], 5)
    lifted2 = {tuple(sorted(R + (T1, T2))), tuple(sorted(K + (T1, T2)))}
    print("   second lift with T2 = %d (T2^4 > T1*n: %s): minimal 5-boxes of T2*T1*n: %d, equal to lifted: %s   [%d boxes, %.1f s]"
          % (T2, T2 ** 4 > T1 * n, len(m5), m5 == lifted2, c5, time.time() - t0))
    assert m5 == lifted2


def main():
    lims = [int(x) for x in sys.argv[1:4]] if len(sys.argv) >= 4 else [6000, 4000, 2500]
    print("=" * 78)
    print("CLAIM 8: lifting lemma -- exhaustive test and audit of the proof steps")
    print("=" * 78)
    tot_fail = tot_viol = 0
    t0 = time.time()
    with Pool() as pool:
        for k, nmax in zip((2, 3, 4), lims):
            fa, pv, fb = run(k, nmax, pool)
            tot_fail += fa
            tot_viol += pv
            print()
    print("TOTAL counterexamples with T^k > n: %d ; proof-step violations: %d ; runtime %.1f s"
          % (tot_fail, tot_viol, time.time() - t0))
    print()
    application()


if __name__ == "__main__":
    main()
