#!/usr/bin/env python3
"""Rectangles (r = 2): compare the formula of the note with the closed forms of Yuan and Jiang.

Added in version 2 of the note (9 December 2026). Python 3 standard library only.

  python3 check_r2_formulas.py [L]      (default L = 200; all a x b with 2 <= a, b <= L)

Checks
  1. Theorem 1.1 of J. Yuan, arXiv:2611.19908v1 (four lines, all m, n >= 2) against M = S - c.
  2. Theorem 3.1 of T.-S. A. Jiang, arXiv:1401.6583 (three cases, stated for a, b > 2) against
     M = S - c on its range.
  3. Jiang's formula read for the ladders 2 x n, outside its hypotheses: by the closed forms it
     equals n^2 + 2n - 3 = M(2 x n) for even n and n^2 + 2n - 2 = M(2 x n) + 1 for odd n; the
     program confirms this for 2 <= n <= L.
  4. Yuan's planar gap: kappa_2 = U_2 - M with U_2 = S - k is 0 exactly for {odd >= 3, even >= 4}
     and 1 otherwise (Section 6.2 of arXiv:2611.19908v1; Corollary 2 of the note for r = 2).
"""
import sys


def note_M(sides):
    N = 1
    for s in sides:
        N *= s
    S = sum((N // s) * (s * s // 2) for s in sides)
    k = sum(1 for s in sides if s % 2 == 0)
    if k == 0:
        c = 1
    elif len(sides) == 2 and min(sides) == 2 and max(sides) % 2 == 1:
        c = 2
    else:
        c = k + 2 ** (k - 1) - 1
    return S - c


def yuan(m, n):
    if min(m, n) == 2:
        return (max(m, n) + 1) ** 2 - 4
    if m % 2 == 0 and n % 2 == 0:
        return m * n * (m + n) // 2 - 3
    if m % 2 == 1 and n % 2 == 1:
        return m * n * (m + n) // 2 - (m + n) // 2 - 1
    even = n if n % 2 == 0 else m
    return m * n * (m + n) // 2 - even // 2 - 1


def jiang(a, b):
    if a % 2 == 0 and b % 2 == 0:
        return (a * a * b + b * b * a) // 2 - 3
    if a % 2 == 0 and b % 2 == 1:
        return (a * a * b + b * b * a - a) // 2 - 1
    if a % 2 == 1 and b % 2 == 0:
        return (a * a * b + b * b * a - b) // 2 - 1
    return (a * a * b + b * b * a - a - b) // 2 - 1


def main():
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    pairs = [(a, b) for a in range(2, L + 1) for b in range(2, L + 1)]
    bad_yuan = [(a, b) for a, b in pairs if yuan(a, b) != note_M([a, b])]
    print(f"1. Yuan, Theorem 1.1, against the note, 2 <= a, b <= {L}: {len(pairs)} pairs, "
          f"{len(bad_yuan)} mismatches")
    inside = [(a, b) for a, b in pairs if a > 2 and b > 2]
    bad_jiang = [(a, b) for a, b in inside if jiang(a, b) != note_M([a, b])]
    print(f"2. Jiang, Theorem 3.1, against the note, 3 <= a, b <= {L}: {len(inside)} pairs, "
          f"{len(bad_jiang)} mismatches")
    diffs = {"2 x even": set(), "2 x odd": set()}
    for n in range(2, L + 1):
        for a, b in ((2, n), (n, 2)):
            diffs["2 x odd" if n % 2 else "2 x even"].add(jiang(a, b) - note_M([a, b]))
        expected = n * n + 2 * n - 3 if n % 2 == 0 else n * n + 2 * n - 2
        assert jiang(2, n) == expected, n
    print(f"3. Jiang's formula minus M on the ladders 2 x n, 2 <= n <= {L} (both orders of the sides): "
          + ", ".join(f"{k}: {sorted(v)}" for k, v in diffs.items()))
    print("   examples: 2 x 3: formula", jiang(2, 3), "M", note_M([2, 3]),
          "| 2 x 5: formula", jiang(2, 5), "M", note_M([2, 5]),
          "| 2 x 4: formula", jiang(2, 4), "M", note_M([2, 4]))

    def kappa2(a, b):
        N = a * b
        S = sum((N // s) * (s * s // 2) for s in (a, b))
        k = (a % 2 == 0) + (b % 2 == 0)
        return S - k - note_M([a, b])

    bad_k = [(a, b) for a, b in pairs
             if kappa2(a, b) != (0 if (a % 2 != b % 2 and min(a, b) >= 3) else 1)]
    print(f"4. kappa_2 = 0 exactly for {{odd >= 3, even >= 4}} and 1 otherwise: {len(bad_k)} exceptions")
    ok = not bad_yuan and not bad_jiang and diffs == {"2 x even": {0}, "2 x odd": {1}} and not bad_k
    print("ALL OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
