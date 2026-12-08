#!/usr/bin/env python3
"""Exhaustive check of the characterisation of optimal orderings (Theorem 10 of the note).

For every box with at most LIMIT points (default 9; all side orders) every ordering of the
vertices is enumerated; "length == S - c" is compared with the conditions of the theorem.
Also checks the orderings of the box 2 x 4 quoted in Remark 11 of the note.

Usage: python3 char_check.py [LIMIT]
"""
import sys
from itertools import permutations, product
from math import prod


def sgn(x):
    return (x > 0) - (x < 0)


def setup(dims):
    r = len(dims)
    E = [i for i in range(r) if dims[i] % 2 == 0]
    k = len(E)
    verts = [tuple(2 * x - n - 1 for x, n in zip(v, dims))
             for v in product(*[range(1, n + 1) for n in dims])]
    N = len(verts)
    S = sum(N // n * (n * n // 2) for n in dims)
    two_odd = (r == 2 and k == 1 and 2 in dims)
    c = 1 if k == 0 else 2 if two_odd else k + 2 ** (k - 1) - 1
    return E, k, verts, S, two_odd, c


def w(v):
    return sum(abs(x) for x in v)


def lam(u, v):
    return sum(min(abs(a), abs(b)) for a, b in zip(u, v) if a * b > 0)


def dist(u, v):          # true Manhattan distance (coordinates are doubled)
    return sum(abs(a - b) for a, b in zip(u, v)) // 2


def conds(path, E, k, two_odd):
    """the conditions of Theorem 10, as a tuple of booleans"""
    steps = list(zip(path, path[1:]))
    ends = sorted((w(path[0]), w(path[-1])))
    if k == 0:
        return (ends == [0, 2], all(lam(u, v) == 0 for u, v in steps))
    if two_odd:
        return (ends == [1, 3], all(lam(u, v) == 0 for u, v in steps))

    def cls(v):
        s = tuple(sgn(v[i]) for i in E)
        return frozenset((s, tuple(-x for x in s)))
    change = [cls(u) != cls(v) for u, v in steps]
    return (ends == [k, k],
            sum(change) == 2 ** (k - 1) - 1,
            all(lam(u, v) == 0 for (u, v), ch in zip(steps, change) if not ch),
            all(lam(u, v) == 1 for (u, v), ch in zip(steps, change) if ch))


def check_box(dims):
    E, k, verts, S, two_odd, c = setup(dims)
    n_opt = n_cond = 0
    best = 0
    for path in permutations(verts):
        length = sum(dist(u, v) for u, v in zip(path, path[1:]))
        best = max(best, length)
        opt = (length == S - c)
        ok = all(conds(path, E, k, two_odd)) if (opt or w(path[0]) + w(path[-1]) <= 2 * max(k, 2)) \
            else False
        if opt != ok:
            return False, f"MISMATCH at {path}"
        n_opt += opt
        n_cond += ok
    return best == S - c, f"max={best} S-c={S - c} optimal orderings={n_opt}"


def boxes(limit, prefix=()):
    if prefix:
        yield prefix
    n = 2
    while prod(prefix) * n <= limit:
        yield from boxes(limit, prefix + (n,))
        n += 1


def independence():
    """The orderings of the box 2 x 4 quoted in Remark 11 of the note, in the original coordinates
    (each vertex is written as two digits): four orderings that violate exactly one of (E1)-(E4),
    with their lengths, and an optimal ordering whose step between the classes joins two corners."""
    dims = (2, 4)
    E, k, verts, S, two_odd, c = setup(dims)

    def parse(text):
        return [tuple(2 * int(ch) - n - 1 for ch, n in zip(word, dims)) for word in text.split()]

    def cls(v):
        s = tuple(sgn(v[i]) for i in E)
        return frozenset((s, tuple(-x for x in s)))

    ex = [("11 23 12 24 13 21 14 22", 0, 20),
          ("12 13 11 14 21 24 22 23", 1, 16),
          ("12 11 23 24 13 14 21 22", 2, 13),
          ("23 12 24 11 21 14 22 13", 3, 19)]
    good = S - c == 21
    for text, bad, claimed in ex:
        path = parse(text)
        assert sorted(path) == sorted(verts)
        cs = conds(path, E, k, two_odd)
        length = sum(dist(u, v) for u, v in zip(path, path[1:]))
        ok = [i for i, b in enumerate(cs) if not b] == [bad] and length == claimed < S - c
        good &= ok
        print(f"independence E{bad + 1}: box 2x4, ordering {text}: conditions {cs}, "
              f"length {length} < {S - c}: {'ok' if ok else 'FAIL'}")
    text = "23 12 24 11 14 21 13 22"
    path = parse(text)
    assert sorted(path) == sorted(verts)
    cs = conds(path, E, k, two_odd)
    length = sum(dist(u, v) for u, v in zip(path, path[1:]))
    cross = [(u, v) for u, v in zip(path, path[1:]) if cls(u) != cls(v)]
    corners = [v for v in verts if all(abs(x) == n - 1 for x, n in zip(v, dims))]
    ok = (all(cs) and length == S - c and len(cross) == 1
          and cross[0][0] in corners and cross[0][1] in corners)
    good &= ok
    print(f"optimal ordering of Remark 11: box 2x4, ordering {text}: conditions {cs}, "
          f"length {length} = {S - c}, its step between the classes joins two corners: "
          f"{'ok' if ok else 'FAIL'}")
    return good


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    good = independence()
    for dims in boxes(limit):
        ok, msg = check_box(dims)
        good &= ok
        print(f"{'x'.join(map(str, dims)):>8}: {msg}  {'ok' if ok else 'FAIL'}")
    print("ALL OK" if good else "FAILURES")


if __name__ == "__main__":
    main()
