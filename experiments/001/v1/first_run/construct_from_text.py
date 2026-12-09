#!/usr/bin/env python3
"""Referee's re-implementation of the constructions of RESULT.md section 6, written from the TEXT
(Lemma 6.1, Prop. 6.2, Lemmas 6.3/6.4, Prop. 6.5), not from experiments/gridhp/construct.py.

Purpose: test that the recipe as written produces, for every box, a permutation of the vertices whose
raw Manhattan length is S(D) - c(D).  Wherever the text leaves a choice free ("vertices with the same
sign vectors are interchangeable") the choice is made at random, so the test also covers the claim that
the choice does not matter.  Token rule of Lemma 6.3 is implemented literally: "start in A and let
every token begin on the side opposite to the last vertex before it"; a Z-token takes an unused vertex
of type 0 on that side and the program fails if none is left.

Standard library only.   Usage: python3 construct_from_text.py [MAXN] [seeds]
"""
import random
import sys
import time
from collections import defaultdict
from itertools import permutations, product
from math import prod


def sgn(x):
    return (x > 0) - (x < 0)


def neg(t):
    return tuple(-x for x in t)


def weak(a, b):                       # alpha ~ beta
    return all(x * y != -1 for x, y in zip(a, b))


def perp(a, b):                       # alpha _|_ beta
    return all(x * y != 1 for x, y in zip(a, b))


# ---- Lemma 6.1 -------------------------------------------------------------------------------

def G(m, c):
    """reflected ternary Gray sequence for the digit order (-c, 0, c)"""
    if m == 0:
        return [()]
    g = G(m - 1, c)
    return [(-c,) + x for x in g] + [(0,) + x for x in reversed(g)] + [(c,) + x for x in g]


def rho_seq(q):                       # Lemma 6.1(i)
    out = []
    eps, c = 1, 1
    for j in range(q):
        out += [(0,) * j + (eps,) + rho for rho in G(q - j - 1, c)]
        eps, c = c, -c                # eps_{j+1} = c_j, c_{j+1} = -c_j
    return out


def eta_seq(q):                       # Lemma 6.1(ii)
    if q == 2:
        return [(1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]
    H = eta_seq(q - 1)
    z = (0,) * (q - 1)
    return ([h + (1,) for h in H] + [z + (1,)] + [h + (0,) for h in H]
            + [z + (-1,)] + [h + (-1,) for h in H])


def check_lemma_61(maxq):
    for q in range(1, maxq + 1):
        R = rho_seq(q)
        allnz = [v for v in product((-1, 0, 1), repeat=q) if any(v)]
        assert len(R) == (3 ** q - 1) // 2
        assert all(any(v) for v in R)
        assert len(set(R) | {neg(v) for v in R}) == 3 ** q - 1 and not (set(R) & {neg(v) for v in R})
        assert all(weak(a, b) for a, b in zip(R, R[1:]))
        assert sum(map(abs, R[-1])) == 1
        if q >= 2:
            H = eta_seq(q)
            assert sorted(H) == sorted(allnz)
            assert all(weak(a, b) for a, b in zip(H, H[1:]))
    # the three identities displayed at the start of section 6
    for q in range(1, 4):
        for a in product((-1, 0, 1), repeat=q):
            assert perp(a, neg(a))
            for b in product((-1, 0, 1), repeat=q):
                assert perp(a, b) == weak(neg(a), b)


def gray2(m):
    if m == 0:
        return [()]
    g = gray2(m - 1)
    return [(1,) + x for x in g] + [(-1,) + x for x in reversed(g)]


# ---- the construction ----------------------------------------------------------------------

def build(dims, rng):
    r = len(dims)
    E = [i for i in range(r) if dims[i] % 2 == 0]
    O = [i for i in range(r) if dims[i] % 2 == 1]
    k, q = len(E), len(O)
    h = [n // 2 for n in dims]
    a = prod(h[i] for i in E)

    def x2(v, i):
        return 2 * v[i] - (dims[i] + 1)

    def sigma(v):
        return tuple(sgn(x2(v, i)) for i in E)

    def tau(v):
        return tuple(sgn(x2(v, i)) for i in O)

    def mu(rho):
        return prod(h[O[j]] for j in range(q) if rho[j] != 0)

    def is_central(v):
        return all(abs(x2(v, i)) == 1 for i in E) and all(x2(v, i) == 0 for i in O)

    by_type = defaultdict(list)
    for v in product(*[range(1, n + 1) for n in dims]):
        by_type[(sigma(v), tau(v))].append(v)
    for key in by_type:
        rng.shuffle(by_type[key])
    zero = (0,) * q

    if k == 0:                                             # Proposition 6.2
        z = by_type[((), zero)][0]
        order = [z]
        seq = rho_seq(q)
        for j, rho in enumerate(seq):
            Pp, Mm = by_type[((), rho)], by_type[((), neg(rho))]
            assert len(Pp) == len(Mm) == mu(rho)
            if j == len(seq) - 1:                          # very last vertex: the neighbour of z of type -rho^P
                assert sum(map(abs, rho)) == 1
                nb = tuple(z[O[t]] - rho[t] for t in range(q))
                Mm.remove(nb)
                Mm.append(nb)
            for x, y in zip(Pp, Mm):
                order += [x, y]
        return order

    def traverse(e, tokens):
        """Lemma 6.3.  Z-pools are arranged so that the first Z-token taken in A is the central vertex of
        A and the last Z-token taken in B is the central vertex of B (Lemma 6.4 asks for exactly that)."""
        A, B = e, neg(e)
        zA = [v for v in by_type[(A, zero)] if not is_central(v)] + [v for v in by_type[(A, zero)] if is_central(v)]
        zB = [v for v in by_type[(B, zero)] if is_central(v)] + [v for v in by_type[(B, zero)] if not is_central(v)]
        assert len(zA) == len(zB) == a
        used_u = set()
        out = []
        side = "A"                                         # "Start in A"
        prev_u = None                                      # rho of the directly preceding U-token, if any
        for tok in tokens:
            if tok == "Z":
                out.append(zA.pop() if side == "A" else zB.pop())      # IndexError = wrong Z count
                side = "B" if side == "A" else "A"
                prev_u = None
            else:
                rho = tok
                assert any(rho) and rho not in used_u
                if prev_u is not None:
                    assert weak(prev_u, rho), "hypothesis of Lemma 6.3 violated by the token sequence"
                used_u.add(rho)
                UA, UB = by_type[(A, rho)], by_type[(B, neg(rho))]
                assert len(UA) == len(UB) == a * mu(rho)
                for x, y in zip(UA, UB):
                    out += [x, y] if side == "A" else [y, x]
                prev_u = rho                               # even length: next token starts on `side` again
        assert not zA and not zB, "Z-tokens do not exhaust A_0 and B_0"
        assert len(used_u) == 3 ** q - 1, "not every U_rho used"
        return out

    orth = [(1,) + g for g in gray2(k - 1)]                # first even coordinate +, Gray code on the rest
    C = len(orth)
    assert C == 2 ** (k - 1)
    plus, minus = (1,), (-1,)
    order = []

    if q == 0 or q >= 2 or a >= 2:                         # generic case, Lemma 6.4
        if q == 0:
            tokens = ["Z"] * (2 * a)
        elif q >= 2:
            tokens = ["Z"] + eta_seq(q) + ["Z"] * (2 * a - 1)
        else:
            tokens = ["Z", plus, "Z", minus] + ["Z"] * (2 * a - 2)
        for e in orth:
            part = traverse(e, tokens)
            assert is_central(part[0]) and sigma(part[0]) == e
            assert is_central(part[-1]) and sigma(part[-1]) == neg(e)
            order += part
        return order

    # remaining case q = 1, a = 1
    assert q == 1 and a == 1
    if k == 1:                                             # 2 x odd
        part = traverse(orth[0], ["Z", plus, "Z", minus])
        assert tau(part[-1]) == plus and sigma(part[-1]) == neg(orth[0])       # "ends in B_+"
        o = O[0]
        want = [v for v in part if sigma(v) == neg(orth[0]) and x2(v, o) == 2][0]   # next to the middle layer
        i, j = part.index(want), len(part) - 1
        part[i], part[j] = part[j], part[i]                # same sign vectors: interchangeable
        return part
    for j, e in enumerate(orth):
        if j == 0:
            tokens = ["Z", plus, "Z", minus]
        else:
            ended = tau(order[-1])
            assert ended in (plus, minus)
            if j < C - 1:
                tokens = [minus, "Z", "Z", plus] if ended == plus else [plus, "Z", "Z", minus]
            else:
                tokens = [minus, "Z", plus, "Z"] if ended == plus else [plus, "Z", minus, "Z"]
        order += traverse(e, tokens)
    return order


# ---- checking --------------------------------------------------------------------------------

def S_of(dims):
    N = prod(dims)
    return sum((N // n) * (n * n // 2) for n in dims)


def c_claimed(dims):
    k = sum(1 for n in dims if n % 2 == 0)
    if k == 0:
        return 1
    if len(dims) == 2 and min(dims) == 2 and max(dims) % 2 == 1:
        return 2
    return k + 2 ** (k - 1) - 1


def check(dims, rng):
    order = build(dims, rng)
    N = prod(dims)
    if len(order) != N or len(set(order)) != N:
        return "not a permutation"
    if any(not (1 <= x <= n) for v in order for x, n in zip(v, dims)):
        return "vertex outside the box"
    L = sum(sum(abs(x - y) for x, y in zip(u, v)) for u, v in zip(order, order[1:]))
    want = S_of(dims) - c_claimed(dims)
    return None if L == want else f"length {L}, claimed optimum {want}"


def sorted_boxes(maxN, lo=2, prefix=()):
    if prefix:
        yield prefix
    n = lo
    while prod(prefix) * n <= maxN:
        yield from sorted_boxes(maxN, n, prefix + (n,))
        n += 1


def main():
    maxN = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    t0 = time.time()
    check_lemma_61(7)
    print("Lemma 6.1 (i), (ii) and the identities at the start of section 6: OK for q <= 7 (identities q <= 3)")
    bad = 0
    cnt = 0
    families = defaultdict(int)
    for dims in sorted_boxes(maxN):
        variants = {dims}
        if prod(dims) <= 120 and len(dims) <= 5:           # unsorted side orders as well
            variants = set(permutations(dims))
        for d in sorted(variants):
            for s in range(seeds):
                try:
                    err = check(d, random.Random(1000 * s + 17))
                except (AssertionError, IndexError, ValueError) as ex:
                    err = f"construction broke: {type(ex).__name__} {ex}"
                cnt += 1
                if err:
                    bad += 1
                    print("FAIL", "x".join(map(str, d)), err)
            k = sum(1 for n in d if n % 2 == 0)
            q = len(d) - k
            a = prod(n // 2 for n in d if n % 2 == 0)
            fam = ("k=0" if k == 0 else "2 x odd" if (k == 1 and q == 1 and a == 1)
                   else "q=1,a=1,k>=2" if (q == 1 and a == 1) else
                   "generic q=0" if q == 0 else "generic q>=2" if q >= 2 else "generic q=1,a>=2")
            families[fam] += 1
    print(f"runs: {cnt}   failures: {bad}   ({time.time() - t0:.1f}s)   boxes (incl. side orders) per case of the proof:")
    for fam in sorted(families):
        print(f"   {fam}: {families[fam]}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
