#!/usr/bin/env python3
"""Audit: compare what the Lean definitions evaluate to (Scratch4.out) with the definitions of the
note, implemented here independently from the text of the note (1-based coordinates).

  usage: python check_tables.py Scratch4.out [--bruteforce MAXN]
"""
import json
import sys
from itertools import product
from math import prod


# ---------------------------------------------------------------- definitions of the note
def note_S(sides):
    N = prod(sides)
    return sum((N // n) * (n * n // 2) for n in sides)


def note_c(sides):
    k = sum(1 for n in sides if n % 2 == 0)
    if k == 0:
        return 1
    if len(sides) == 2 and 2 in sides and any(n % 2 == 1 for n in sides):
        # {n1, n2} = {2, n} with n odd
        return 2
    return k + 2 ** (k - 1) - 1


def note_x(sides, v):  # v 1-based
    return [2 * vi - n - 1 for vi, n in zip(v, sides)]


def note_w(sides, v):
    return sum(abs(x) for x in note_x(sides, v))


def note_d(u, v):
    return sum(abs(a - b) for a, b in zip(u, v))


def note_lambda(sides, u, v):
    xu, xv = note_x(sides, u), note_x(sides, v)
    return sum(min(abs(a), abs(b)) for a, b in zip(xu, xv) if a * b > 0)


def note_class(sides, v):
    x = note_x(sides, v)
    sigma = tuple((1 if xi > 0 else -1) for xi, n in zip(x, sides) if n % 2 == 0)
    return frozenset({sigma, tuple(-s for s in sigma)})


# ---------------------------------------------------------------- comparison of the tables
def check_dump(d):
    sides = d["sides"]
    coords0 = d["coords"]
    # the vertex list is the full box
    assert sorted(map(tuple, coords0)) == sorted(product(*[range(n) for n in sides])), "vertex set"
    V = [[c + 1 for c in v] for v in coords0]  # 1-based, as in the note
    assert d["S"] == note_S(sides), ("S", sides, d["S"], note_S(sides))
    assert d["excess"] == note_c(sides), ("excess", sides, d["excess"], note_c(sides))
    assert d["k"] == sum(1 for n in sides if n % 2 == 0)
    for i, v in enumerate(V):
        assert d["X"][i] == note_x(sides, v), ("X", sides, v)
        assert d["W"][i] == note_w(sides, v), ("W", sides, v)
    npairs = 0
    for i, u in enumerate(V):
        for j, v in enumerate(V):
            assert d["dist"][i][j] == note_d(u, v), ("dist", sides, u, v)
            assert d["loss2"][i][j] == 2 * note_lambda(sides, u, v), ("loss2", sides, u, v)
            # Lemma 3
            assert 2 * note_d(u, v) == note_w(sides, u) + note_w(sides, v) - 2 * note_lambda(sides, u, v)
            npairs += 1
    ncls = None
    if d["cls"]:
        # same Lean cls  <=>  same class {sigma, -sigma} of the note
        for i, u in enumerate(V):
            for j, v in enumerate(V):
                same_lean = d["cls"][i] == d["cls"][j]
                same_note = note_class(sides, u) == note_class(sides, v)
                assert same_lean == same_note, ("cls", sides, u, v)
        ncls = len({tuple(c) for c in d["cls"]})
        assert ncls == 2 ** (d["k"] - 1), ("number of classes", sides, ncls)
    assert sum(d["W"]) == d["S"], "sum of weights"
    return len(V), npairs, ncls


# ---------------------------------------------------------------- brute force (Held-Karp)
def held_karp_max(sides):
    import numpy as np
    V = list(product(*[range(n) for n in sides]))
    N = len(V)
    D = np.array([[note_d(u, v) for v in V] for u in V], dtype=np.int32)
    NEG = -10 ** 6
    dp = np.full((1 << N, N), NEG, dtype=np.int32)
    bits = np.array([1 << j for j in range(N)], dtype=np.int64)
    for j in range(N):
        dp[1 << j, j] = 0
    allj = np.arange(N)
    for mask in range(1, (1 << N) - 1):
        cur = dp[mask]
        cand = (cur[:, None] + D).max(axis=0)
        js = allj[(mask & bits) == 0]
        dp[mask + bits[js], js] = cand[js]
    return int(dp[(1 << N) - 1].max())


def main():
    path = sys.argv[1]
    maxn = 0
    if "--bruteforce" in sys.argv:
        maxn = int(sys.argv[sys.argv.index("--bruteforce") + 1])
    dumps, se = [], None
    for line in open(path, encoding="utf-8"):
        if line.startswith("DUMP "):
            dumps.append(json.loads(line[5:]))
        elif line.startswith("SE "):
            se = json.loads(line[3:])
    print(f"{len(dumps)} box tables")
    for d in dumps:
        nv, npairs, ncls = check_dump(d)
        print(f"  box {d['sides']}: {nv} vertices, {npairs} pairs: X, W, dist1, loss2 = 2*lambda, "
              f"S = {d['S']}, excess = {d['excess']}"
              + (f", cls <-> class of the note ({ncls} classes)" if ncls else ", (no even side)")
              + "  OK")
    print(f"{len(se)} boxes with S and excess evaluated by Lean")
    bad = 0
    kinds = {}
    for sides, S, c in se:
        if S != note_S(sides) or c != note_c(sides):
            bad += 1
            print("  MISMATCH", sides, S, note_S(sides), c, note_c(sides))
        k = sum(1 for n in sides if n % 2 == 0)
        key = "k=0" if k == 0 else ("2xodd" if c == 2 and len(sides) == 2 and k == 1 else f"k={k}")
        kinds[key] = kinds.get(key, 0) + 1
    print(f"  mismatches with S(D), c(D) of Theorem 1: {bad};  boxes by regime: {dict(sorted(kinds.items()))}")
    print(f"  dimensions: {sorted({len(s) for s, _, _ in se})}, max side {max(max(s) for s, _, _ in se)}")
    if maxn:
        lean = {tuple(s): S - c for s, S, c in se}
        todo = sorted({tuple(sorted(s)) for s in lean if prod(s) <= maxn}, key=lambda s: (prod(s), s))
        print(f"brute force (Held-Karp over all orderings, |x-y| on original coordinates) for {len(todo)} "
              f"boxes with N <= {maxn}:")
        nbad = 0
        for s in todo:
            M = held_karp_max(s)
            ok = (M == lean[s])
            nbad += (not ok)
            print(f"  {'x'.join(map(str, s)):10s} N={prod(s):2d}  M(D)={M:4d}  Lean S-excess={lean[s]:4d}  "
                  f"{'OK' if ok else 'MISMATCH'}", flush=True)
        print(f"  brute-force mismatches: {nbad}")


if __name__ == "__main__":
    main()
