"""Independent randomized and exhaustive checks of the arithmetic steps,
in the rational (2-adic valuation) formulation used in the manuscript.

Standard library only.  Run: python3 -B arith_checks.py [seed] [trials]

Checked statements (numbers refer to the manuscript draft):
  * splitting lemma: nondegeneracy and distinct tail subset sums survive
    the dyadic splitting when the head has minimal 2-adic valuation;
  * placement lemma: a zero sum whose tail has distinct subset sums gives an
    injective realization of G_k whose edge differences are the tail entries
    (up to sign) and the head;
  * balancing lemmas: the case analysis of the two induction proofs always
    terminates in the base situation used in the proof (a collision-free or
    a nondegenerate zero sum that is not monochromatic), with the stated
    bookkeeping of signs and doublings;
  * potentials: a function on edges whose sum along every route cycle
    vanishes is a coboundary on G_k.
"""
import itertools
import random
import sys
from fractions import Fraction

PRIMES = (2, 3, 5)


def v2(x):
    x = Fraction(x)
    n, d, v = x.numerator, x.denominator, 0
    while n % 2 == 0:
        n //= 2
        v += 1
    while d % 2 == 0:
        d //= 2
        v -= 1
    return v


def is_unit(x, S=PRIMES):
    x = Fraction(x)
    if x == 0:
        return False
    for part in (abs(x.numerator), x.denominator):
        for p in S:
            while part % p == 0:
                part //= p
        if part != 1:
            return False
    return True


def height(x):
    x = Fraction(x)
    return max(abs(x.numerator), x.denominator)


def subset_sums(xs):
    return [sum((x for x, b in zip(xs, bits) if b), Fraction(0))
            for bits in itertools.product((0, 1), repeat=len(xs))]


def distinct_subset_sums(xs):
    s = subset_sums(xs)
    return len(set(s)) == len(s)


def nondegenerate(xs):
    """Zero sum, and no nonempty proper subset of positions sums to zero."""
    if sum(xs, Fraction(0)) != 0:
        return False
    n = len(xs)
    for bits in itertools.product((0, 1), repeat=n):
        if 0 < sum(bits) < n and sum((x for x, b in zip(xs, bits) if b), Fraction(0)) == 0:
            return False
    return True


def random_unit(rng, S=PRIMES, e=4):
    x = Fraction(rng.choice((-1, 1)))
    for p in S:
        x *= Fraction(p) ** rng.randint(-e, e)
    return x


def random_zero_sum(rng, n, S=PRIMES):
    """Random zero sums of S-units of length n: choose n-1 units and test
    whether minus their sum is a unit; small exponents keep this feasible."""
    while True:
        xs = [random_unit(rng, S, 2) for _ in range(n - 1)]
        s = -sum(xs, Fraction(0))
        if s != 0 and is_unit(s, S):
            xs.append(s)
            rng.shuffle(xs)
            return xs


def split(u, tail, d):
    """Dyadic splitting: head u/2^d, tail (u/2, ..., u/2^d, tail)."""
    return [u / 2 ** d] + [u / 2 ** i for i in range(1, d + 1)] + list(tail)


# ---------------------------------------------------------------- graph G_k
def corner_edges(d):
    if d == 0:
        return []
    if d == 1:
        return [((0,), (1,))]
    inner = corner_edges(d - 1)
    zero, one = (0,) * (d - 1), (1,) * (d - 1)
    edges = [((0,) + zero, (1,) + zero), ((0,) + one, (1,) + one)]
    for b in (0, 1):
        edges += [((b,) + s, (b,) + t) for s, t in inner]
    return edges


def gk(k):
    a, b = k // 2, (k - 1) // 2

    def va(s):
        return ('o',) if not any(s) else ('A',) + s

    def vb(t):
        return ('o',) if not any(t) else ('B',) + t
    verts = sorted({va(s) for s in itertools.product((0, 1), repeat=a)} |
                   {vb(t) for t in itertools.product((0, 1), repeat=b)})
    edges = [(va(s), va(t)) for s, t in corner_edges(a)]
    edges += [(vb(s), vb(t)) for s, t in corner_edges(b)]
    edges.append((va((1,) * a), vb((1,) * b)))
    return verts, edges, a, b


def placement(k, w, ys):
    """Realization of G_k from a zero sum (w; y_1..y_{k-1})."""
    verts, edges, a, b = gk(k)
    assert len(ys) == a + b
    f = {}
    for v in verts:
        if v[0] == 'o':
            f[v] = Fraction(0)
        elif v[0] == 'A':
            f[v] = sum((y for y, s in zip(ys[:a], v[1:]) if s), Fraction(0))
        else:
            f[v] = -sum((y for y, t in zip(ys[a:], v[1:]) if t), Fraction(0))
    return f, edges


def check_split_and_placement(rng, trials):
    count = 0
    for _ in range(trials):
        n = rng.randint(3, 7)
        xs = random_zero_sum(rng, n)
        if not nondegenerate(xs):
            continue
        i0 = min(range(n), key=lambda i: v2(xs[i]))
        u, tail = xs[i0], xs[:i0] + xs[i0 + 1:]
        for k in range(max(n, 3), 10):
            d = k - n
            ys = split(u, tail, d)
            assert len(ys) == k and sum(ys, Fraction(0)) == 0
            assert all(is_unit(y) for y in ys)
            if len(ys) <= 11:
                assert nondegenerate(ys), (xs, k)
            if distinct_subset_sums(tail):
                assert distinct_subset_sums(ys[1:]), (xs, k)
                f, edges = placement(k, ys[0], ys[1:])
                vals = list(f.values())
                assert len(set(vals)) == len(vals)          # injective
                diffs = [f[q] - f[p] for p, q in edges]
                assert all(is_unit(x) for x in diffs)
                assert diffs[-1] == ys[0]                   # closing edge
                allowed = set(ys[1:]) | {-y for y in ys[1:]} | {ys[0]}
                assert set(diffs) <= allowed
                for x in xs:                                # recovery of terms
                    assert x in diffs or -x in diffs or x / 2 in diffs or -x / 2 in diffs
                count += 1
    return count


# --------------------------------------------- balancing, graph -> equation
def witness_A(items, depth=0):
    """items: list of (value, colour, parent, factor) with zero sum and
    nonzero red sum.  Follows the proof of the first balancing lemma and
    returns (items', depth) where items' is a collision-free zero sum
    (head of minimal 2-adic valuation, tail with distinct subset sums)
    that is not monochromatic.  Each item records the original position and
    the factor value/original value, a signed power of two."""
    vals = [it[0] for it in items]
    assert sum(vals, Fraction(0)) == 0
    assert sum((it[0] for it in items if it[1]), Fraction(0)) != 0
    i0 = min(range(len(items)), key=lambda i: v2(vals[i]))
    head, tail = items[i0], items[:i0] + items[i0 + 1:]
    tv = [it[0] for it in tail]
    sums = {}
    collision = None
    for bits in itertools.product((0, 1), repeat=len(tail)):
        s = sum((x for x, b in zip(tv, bits) if b), Fraction(0))
        if s in sums:
            collision = (sums[s], bits)
            break
        sums[s] = bits
    if collision is None:
        cols = {it[1] for it in items}
        assert len(cols) == 2       # otherwise red sum would be 0 or total
        return [head] + tail, depth
    s_bits, t_bits = collision
    P = [it for it, x, y in zip(tail, s_bits, t_bits) if x and not y]
    Q = [it for it, x, y in zip(tail, s_bits, t_bits) if y and not x]
    R = [head] + [it for it, x, y in zip(tail, s_bits, t_bits) if x == y]
    if not Q:
        P, Q = Q, P
    assert Q and sum((p[0] for p in P), Fraction(0)) == sum((q[0] for q in Q), Fraction(0))
    L1 = P + [(-q[0], q[1], q[2], -q[3]) for q in Q]
    L2 = [(2 * p[0], p[1], p[2], 2 * p[3]) for p in P] + R
    assert len(L1) < len(items) and len(L2) < len(items)
    r1 = sum((it[0] for it in L1 if it[1]), Fraction(0))
    r2 = sum((it[0] for it in L2 if it[1]), Fraction(0))
    # red(original) = red(P)+red(Q)+red(R) = (2 red(P) + red(R)) - (red(P) - red(Q))
    assert sum((it[0] for it in items if it[1]), Fraction(0)) == r2 - r1
    if r1 != 0:
        return witness_A(L1, depth + 1)
    assert r2 != 0
    return witness_A(L2, depth + 1)


def check_balance_A(rng, trials):
    done = 0
    maxdepth = 0
    for _ in range(trials):
        n = rng.randint(3, 8)
        xs = random_zero_sum(rng, n)
        cols = [rng.random() < 0.5 for _ in xs]
        if sum((x for x, c in zip(xs, cols) if c), Fraction(0)) == 0:
            continue
        items = [(x, c, i, Fraction(1)) for i, (x, c) in enumerate(zip(xs, cols))]
        res, depth = witness_A(items)
        maxdepth = max(maxdepth, depth)
        assert depth <= n
        vals = [it[0] for it in res]
        assert sum(vals, Fraction(0)) == 0 and distinct_subset_sums(vals[1:])
        assert nondegenerate(vals)
        assert all(is_unit(x) for x in vals)
        for val, col, parent, factor in res:
            assert val == factor * xs[parent] and col == cols[parent]
            f = abs(factor)
            assert f.denominator == 1 and f.numerator & (f.numerator - 1) == 0
            assert f <= 2 ** depth
        done += 1
    return done, maxdepth


# --------------------------------------------- balancing, equation -> graph
def witness_B(items):
    """Follows the proof of the second balancing lemma: returns a sublist of
    positions forming a nondegenerate zero sum that is not monochromatic."""
    vals = [it[0] for it in items]
    assert sum(vals, Fraction(0)) == 0
    assert sum((it[0] for it in items if it[1]), Fraction(0)) != 0
    i0 = min(range(len(items)), key=lambda i: v2(vals[i]))
    head, tail = items[i0], items[:i0] + items[i0 + 1:]
    for bits in itertools.product((0, 1), repeat=len(tail)):
        if any(bits) and sum((it[0] for it, b in zip(tail, bits) if b), Fraction(0)) == 0:
            P = [it for it, b in zip(tail, bits) if b]
            rest = [head] + [it for it, b in zip(tail, bits) if not b]
            if sum((it[0] for it in P if it[1]), Fraction(0)) != 0:
                return witness_B(P)
            return witness_B(rest)
    assert len({it[1] for it in items}) == 2
    return items


def check_balance_B(rng, trials):
    done = 0
    for _ in range(trials):
        n = rng.randint(3, 9)
        xs = random_zero_sum(rng, n)
        cols = [rng.random() < 0.5 for _ in xs]
        if sum((x for x, c in zip(xs, cols) if c), Fraction(0)) == 0:
            continue
        res = witness_B([(x, c, i) for i, (x, c) in enumerate(zip(xs, cols))])
        vals = [it[0] for it in res]
        assert nondegenerate(vals)
        assert len({it[2] for it in res}) == len(res)
        assert all(vals[j] == xs[res[j][2]] for j in range(len(res)))
        done += 1
    return done


# ------------------------------------------------------------- potentials
def routes(d):
    if d == 0:
        return [[]]
    if d == 1:
        return [[((0,), (1,))]]
    zero, one = (0,) * (d - 1), (1,) * (d - 1)
    out = []
    for r in routes(d - 1):
        out.append([((0,) + s, (0,) + t) for s, t in r] + [((0,) + one, (1,) + one)])
        out.append([((0,) + zero, (1,) + zero)] + [((1,) + s, (1,) + t) for s, t in r])
    return out


def potential_from_routes(d, rho, z):
    """Recursive construction from the proof: rho on oriented edges of D_d
    with constant route sum z; returns g with g(0)=0, g(1^d)=z."""
    if d == 0:
        return {(): Fraction(0)}
    if d == 1:
        return {(0,): Fraction(0), (1,): rho[((0,), (1,))]}
    zero, one = (0,) * (d - 1), (1,) * (d - 1)
    lay = [{(s, t): rho[((b,) + s, (b,) + t)] for s, t in corner_edges(d - 1)} for b in (0, 1)]
    top_sw = rho[((0,) + one, (1,) + one)]
    bot_sw = rho[((0,) + zero, (1,) + zero)]
    g0 = potential_from_routes(d - 1, lay[0], z - top_sw)
    g1 = potential_from_routes(d - 1, lay[1], z - bot_sw)
    g = {(0,) + s: val for s, val in g0.items()}
    g.update({(1,) + s: val + bot_sw for s, val in g1.items()})
    return g


def check_potentials(rng, trials):
    for _ in range(trials):
        d = rng.randint(1, 6)
        # random potential, then rho = coboundary + nothing: must be recovered
        verts = list(itertools.product((0, 1), repeat=d))
        h = {v: Fraction(rng.randint(-50, 50), rng.randint(1, 9)) for v in verts}
        rho = {(s, t): h[t] - h[s] for s, t in corner_edges(d)}
        z = h[(1,) * d] - h[(0,) * d]
        for r in routes(d):
            assert sum(rho[e] for e in r) == z
        g = potential_from_routes(d, rho, z)
        for s, t in corner_edges(d):
            assert g[t] - g[s] == rho[(s, t)]
        # a non-coboundary perturbation breaks constancy of route sums (d>=2)
        if d >= 2:
            e = rng.choice(corner_edges(d))
            rho[e] += 1
            sums = {sum(rho[x] for x in r) for r in routes(d)}
            assert len(sums) > 1


def check_examples():
    # (1,1,1,1,-4): nondegenerate for S={2}; direct placement in G_5 collides
    xs = [Fraction(x) for x in (1, 1, 1, 1, -4)]
    assert nondegenerate(xs)
    for i in range(5):
        tail = xs[:i] + xs[i + 1:]
        assert not distinct_subset_sums(tail)
    # cycle obstruction: 0,1,1+t,t gives realizations of C_4 for all t=2^m
    for m in range(1, 8):
        t = Fraction(2 ** m)
        cyc = [Fraction(0), Fraction(1), 1 + t, t]
        assert len(set(cyc)) == 4
        diffs = [cyc[(i + 1) % 4] - cyc[i] for i in range(4)]
        assert all(is_unit(x, (2,)) for x in diffs) and not nondegenerate(diffs)
    # every nondegenerate 4-term zero sum gives >= 3 distinct middle values
    rng = random.Random(5)
    for _ in range(3000):
        xs = random_zero_sum(rng, 4)
        if nondegenerate(xs):
            assert len({xs[0], xs[1], -xs[2], -xs[3]}) >= 3


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 2026
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rng = random.Random(seed)
    check_examples()
    c1 = check_split_and_placement(rng, trials)
    c2, md = check_balance_A(rng, trials)
    c3 = check_balance_B(rng, trials)
    check_potentials(rng, trials)
    print('arith checks passed: placements %d, balance A %d (max depth %d), '
          'balance B %d, potentials %d' % (c1, c2, md, c3, trials))


if __name__ == '__main__':
    main()


def exhaustive(max_len=6):
    """All zero-sum multisets of {2,3}-units +-2^a 3^b (0<=a<=3, 0<=b<=2)
    of length <= max_len, every colouring with nonzero red sum."""
    units = sorted({s * Fraction(2) ** a * Fraction(3) ** b
                    for s in (1, -1) for a in range(4) for b in range(3)})
    lists = maxd = colourings = 0
    for n in range(2, max_len + 1):
        for combo in itertools.combinations_with_replacement(units, n):
            if sum(combo, Fraction(0)) != 0:
                continue
            lists += 1
            xs = list(combo)
            for cols in itertools.product((False, True), repeat=n):
                if sum((x for x, c in zip(xs, cols) if c), Fraction(0)) == 0:
                    continue
                colourings += 1
                items = [(x, c, i, Fraction(1)) for i, (x, c) in enumerate(zip(xs, cols))]
                res, depth = witness_A(items)
                maxd = max(maxd, depth)
                vals = [it[0] for it in res]
                assert nondegenerate(vals) and distinct_subset_sums(vals[1:])
                assert all(is_unit(x) for x in vals) and len({it[1] for it in res}) == 2
                for val, col, parent, factor in res:
                    assert val == factor * xs[parent] and col == cols[parent]
                resB = witness_B([(x, c, i) for i, (x, c) in enumerate(zip(xs, cols))])
                assert nondegenerate([it[0] for it in resB]) and len({it[1] for it in resB}) == 2
    print('exhaustive: %d zero-sum lists, %d colourings, max collision depth %d'
          % (lists, colourings, maxd))


if __name__ == '__main__' and len(sys.argv) > 3 and sys.argv[3] == 'exhaustive':
    exhaustive(int(sys.argv[4]) if len(sys.argv) > 4 else 6)
