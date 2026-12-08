#!/usr/bin/env python3
"""Check that the orderings constructed in Section 5 of the note satisfy the conditions of
Theorem 10, and the claim made in the proof of Proposition 8 for k >= 2: exactly 2^(k-1) - 1 steps
have loss 1 and all other steps are loss-free.

The orderings come from construct_v2.build, the conditions from char_check.conds; both files are
expected in the directory of this script (or in ../gridhp).

Usage: python3 ext_of_construction.py LIMIT [LIMIT_ALL_ORDERS]
       checks all boxes with sorted sides and N <= LIMIT, and all boxes with N <= LIMIT_ALL_ORDERS
       in every order of the sides.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "gridhp")]

import char_check  # noqa: E402
import construct_v2  # noqa: E402


def check(dims):
    E, k, verts, S, two_odd, c = char_check.setup(dims)
    path = [tuple(2 * x - n - 1 for x, n in zip(v, dims)) for v in construct_v2.build(dims)]
    if sorted(path) != sorted(verts):
        return False
    steps = list(zip(path, path[1:]))
    length = sum(char_check.dist(u, v) for u, v in steps)
    losses = [char_check.lam(u, v) for u, v in steps]
    want_ones = 2 ** (k - 1) - 1 if k >= 1 else 0
    return (length == S - c
            and all(char_check.conds(path, E, k, two_odd))
            and losses.count(1) == want_ones
            and losses.count(0) == len(losses) - want_ones)


def main():
    limit = int(sys.argv[1])
    limit_all = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    good = True
    for lim, sorted_only, label in ((limit, True, "sorted boxes"), (limit_all, False, "all side orders")):
        runs = fails = 0
        for dims in construct_v2.boxes(lim, sorted_only):
            runs += 1
            if not check(dims):
                fails += 1
                print("FAIL", dims)
        good &= fails == 0
        print(f"{label}, N <= {lim}: {runs} boxes, {fails} failures")
    print("ALL OK" if good else "FAILURES")


if __name__ == "__main__":
    main()
