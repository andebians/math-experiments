#!/usr/bin/env python3
"""Check a certificate file of explicit orderings, using nothing but |x - y|.

Every line of the file is a JSON object {"dims": [n_1, ..., n_r], "ordering": [[...], ...]}.
For each line the program checks that the ordering lists every point of the box
[1..n_1] x ... x [1..n_r] exactly once, computes its total Manhattan length L, and compares L with
  (1) the closed formula S(D) - c(D) of Theorem 1 of the note, and
  (2) if Held-Karp logs are given, the exact maximum M(D) recorded there.
L = M(D) shows that the ordering is optimal; together with (1) it confirms the formula for the box
without any reference to the proofs.  This file imports nothing from the other programs.

Usage:  python3 verify_certificates.py CERTFILE [HELDKARP_LOG ...]
"""
import json
import re
import sys
from itertools import product
from math import prod


def formula(dims):
    n_points = prod(dims)
    k = sum(1 for n in dims if n % 2 == 0)
    s = sum(n_points // n * (n * n // 2) for n in dims)
    if k == 0:
        c = 1
    elif len(dims) == 2 and k == 1 and 2 in dims:
        c = 2
    else:
        c = k + 2 ** (k - 1) - 1
    return s - c


def main():
    exact = {}
    for log in sys.argv[2:]:
        for line in open(log):
            m = re.match(r"\s*(\d+(?:x\d+)*)\s+N=\s*\d+.*?\bM=\s*(\d+)", line)
            if m:
                exact[tuple(int(x) for x in m.group(1).split("x"))] = int(m.group(2))
    boxes = bad = compared = 0
    for line in open(sys.argv[1]):
        rec = json.loads(line)
        dims = tuple(rec["dims"])
        order = [tuple(v) for v in rec["ordering"]]
        is_perm = sorted(order) == sorted(product(*[range(1, n + 1) for n in dims]))
        length = sum(sum(abs(a - b) for a, b in zip(u, v)) for u, v in zip(order, order[1:]))
        ok = is_perm and length == formula(dims)
        note = ""
        if dims in exact:
            compared += 1
            ok = ok and length == exact[dims]
            note = f" exact optimum {exact[dims]}"
        boxes += 1
        bad += not ok
        print(f"{'x'.join(map(str, dims)):>10}  permutation={is_perm}  length={length}"
              f"  formula={formula(dims)}{note}  {'ok' if ok else 'FAIL'}")
    print(f"{boxes} boxes, {compared} compared with an exact optimum, {bad} failures")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
