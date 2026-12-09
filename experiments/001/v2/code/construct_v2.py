#!/usr/bin/env python3
"""Construction of optimal orderings: the one of Section 5 of the note, as formalised in Lean.

It mirrors the Lean definitions one to one (module in brackets):
  pos, fib, zeros   [Reps]        stepR, reps, reps'      [RepChain]
  fibE, ones        [EFib]        pairsA, pairsB          [Pairs]
  GP                [ClassPath]   negExc, dbl             [Doubling]
  build_sorted      [Exists: exists_path]

Vertices are tuples of doubled centred coordinates X_i = 2 v_i - (n_i + 1), even sides first.
build(dims) translates back to coordinates 1..n_i in the original order of the sides.

Usage:  construct_v2.py LIMIT [LIMIT_ALL_ORDERS]   check all sorted boxes with N <= LIMIT and all
                                                   side orders with N <= LIMIT_ALL_ORDERS
        construct_v2.py --box n1 n2 ...            print the ordering for one box
The check uses nothing but |x - y| on the original coordinates.
"""
import sys
from math import prod


def neg(v):
    return tuple(-x for x in v)


def pos(n):
    """positive doubled centred coordinates of a side, decreasing, innermost last"""
    lo = n + 1 - 2 * (n // 2)
    return [n - 1 - 2 * j for j in range(n // 2 - 1)] + [lo]


def fib(xs, zs):
    return [(x,) + z for z in zs for x in xs]


def fibE(es, zs):
    for n in reversed(es):
        zs = fib(pos(n), zs)
    return zs


def stepR(n, c, R, Q):
    return fib(pos(n), [neg(r) for r in R] + [c] + Q[::-1]) + [(0,) + v for v in Q]


def reps(os):
    """one representative of every antipodal pair {v, -v}, v != 0, of the odd box"""
    if not os:
        return []
    R = reps(os[1:])
    return stepR(os[0], (0,) * (len(os) - 1), R, R)


def reps1(n, os):
    """reps' of the Lean file: same set as reps([n] + os), other order"""
    R = reps(os)
    return stepR(n, (0,) * len(os), R, R[::-1])


def pairsA(zs):
    return [w for z in zs for w in (z, neg(z))]


def pairsB(zs):
    return pairsA([neg(z) for z in zs])


def GP(es, c, L1, L2, Rc):
    cA = (1,) * len(es) + c
    return ([cA] + pairsB(fibE(es, L1) + fibE(es, [c])[:-1] + fibE(es, L2))
            + [neg(cA)] + pairsA(fibE(es, Rc)))


def negExc(j, v):
    return tuple(x if i == j else -x for i, x in enumerate(v))


def dbl(j, T):
    return T + [negExc(j, v) for v in reversed(T)]


def build_sorted(es, os):
    k = len(es)
    c = (0,) * len(os)
    if k == 0:
        return [c] + pairsA(reps(os))
    if k == 1:
        if not os:
            return GP(es, c, [], [], [])
        if es == [2] and len(os) == 1:
            R = reps(os)
            return GP(es, c, [neg(r) for r in R], [], R)
        R = reps1(os[0], os[1:])
        return GP(es, c, R, [neg(r) for r in R], [])
    R = reps(os)
    T = GP(es, c, [neg(r) for r in R], [], R)
    for j in range(k - 1):
        T = dbl(j, T)
    return T


def build(dims):
    r = len(dims)
    idx = [i for i in range(r) if dims[i] % 2 == 0] + [i for i in range(r) if dims[i] % 2 == 1]
    es = [dims[i] for i in idx if dims[i] % 2 == 0]
    os = [dims[i] for i in idx if dims[i] % 2 == 1]
    out = []
    for w in build_sorted(es, os):
        v = [0] * r
        for p, i in enumerate(idx):
            v[i] = (w[p] + dims[i] + 1) // 2
        out.append(tuple(v))
    return out


def formula(dims):
    N = prod(dims)
    k = sum(1 for n in dims if n % 2 == 0)
    S = sum(N // n * (n * n // 2) for n in dims)
    if k == 0:
        c = 1
    elif len(dims) == 2 and k == 1 and 2 in dims:
        c = 2
    else:
        c = k + 2 ** (k - 1) - 1
    return S - c


def check(dims):
    path = build(dims)
    N = prod(dims)
    ok = (len(path) == N and len(set(path)) == N
          and all(1 <= x <= n for v in path for x, n in zip(v, dims)))
    length = sum(sum(abs(a - b) for a, b in zip(u, v)) for u, v in zip(path, path[1:]))
    return ok and length == formula(dims), length


def boxes(limit, sorted_only, lo=2, prefix=()):
    if prefix:
        yield prefix
    n = lo if sorted_only else 2
    while prod(prefix) * n <= limit:
        yield from boxes(limit, sorted_only, n, prefix + (n,))
        n += 1


def main():
    if sys.argv[1] == "--box":
        dims = tuple(int(x) for x in sys.argv[2:])
        ok, length = check(dims)
        print(" ".join("".join(map(str, v)) if max(dims) < 10 else str(v) for v in build(dims)))
        print(f"box {dims}: length {length}, formula {formula(dims)}, ok={ok}")
        return
    limit = int(sys.argv[1])
    limit_all = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    for lim, sorted_only, label in ((limit, True, "sorted boxes"), (limit_all, False, "all side orders")):
        runs = fails = 0
        for dims in boxes(lim, sorted_only):
            runs += 1
            if not check(dims)[0]:
                fails += 1
                print("FAIL", dims)
        print(f"{label}, N <= {lim}: {runs} boxes, {fails} failures")


if __name__ == "__main__":
    main()
