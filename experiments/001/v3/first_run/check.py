"""Independent checker for the orderings produced by construct.py.

For every box in the test family it verifies, using only |x - y| on raw coordinates, that
  (1) the ordering lists every vertex of the box exactly once, and
  (2) its total Manhattan length equals the closed formula of the Theorem (formula.predicted).

Usage:  python3 check.py MAXN [MAXSIDE] [MAXDIM]      (all sorted boxes with 2 <= sides <= MAXSIDE,
                                                      at most MAXDIM sides, at most MAXN vertices)
        python3 check.py --box 4 6 9 10               (a single box)
"""
import sys
import time
from math import prod

from construct import build
from formula import predicted


def length(order):
    tot = 0
    for u, v in zip(order, order[1:]):
        tot += sum(abs(x - y) for x, y in zip(u, v))
    return tot


def check(dims):
    order = build(dims)
    N = prod(dims)
    if len(order) != N or len(set(order)) != N:
        return False, "not a permutation"
    if any(not (1 <= x <= n) for v in order for x, n in zip(v, dims)):
        return False, "vertex outside the box"
    L = length(order)
    P = predicted(dims)
    return L == P, f"length={L} formula={P}"


def boxes(maxN, maxside, maxdim, lo=2, prefix=()):
    if prefix:
        yield prefix
    if len(prefix) == maxdim:
        return
    for n in range(lo, maxside + 1):
        if prod(prefix) * n > maxN:
            break
        yield from boxes(maxN, maxside, maxdim, n, prefix + (n,))


def main():
    if sys.argv[1] == "--box":
        dims = tuple(int(x) for x in sys.argv[2:])
        ok, msg = check(dims)
        print("x".join(map(str, dims)), "OK" if ok else "FAIL", msg)
        sys.exit(0 if ok else 1)
    maxN = int(sys.argv[1])
    maxside = int(sys.argv[2]) if len(sys.argv) > 2 else maxN
    maxdim = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    t0 = time.time()
    cnt = bad = 0
    stats = {}
    for dims in boxes(maxN, maxside, maxdim):
        ok, msg = check(dims)
        cnt += 1
        k = sum(1 for n in dims if n % 2 == 0)
        key = (len(dims), k)
        stats[key] = stats.get(key, 0) + 1
        if not ok:
            bad += 1
            print("FAIL", "x".join(map(str, dims)), msg)
    print(f"boxes checked: {cnt}   failures: {bad}   ({time.time() - t0:.1f}s)")
    print("count by (dimension r, number k of even sides):")
    for key in sorted(stats):
        print(f"  r={key[0]} k={key[1]}: {stats[key]}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
