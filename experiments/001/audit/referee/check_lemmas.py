"""Checks of the intermediate statements of Section 5 (Lemma 'Representatives', Lemma 'Class path',
the claims inside the proof of Proposition 'lower') and of the fact that the constructed orderings
satisfy the conditions of Theorem 'ext'.  Uses constr.py (text-only implementation)."""
import random
import sys
from itertools import product

from common import S_of, c_of, sorted_boxes, ordered_boxes
from constr import Construction, reps, P, C, neg, neg1, pm, mp

rng = random.Random(4711)


def wa(u, v):  # weakly agree
    return all(a * b >= 0 for a, b in zip(u, v))


def opp(u, v):  # opposite
    return all(a * b <= 0 for a, b in zip(u, v))


def is_chain(Z, rel):
    return all(rel(Z[i], Z[i + 1]) for i in range(len(Z) - 1))


def first_nonzero_positive(v):
    for c in v:
        if c != 0:
            return c > 0
    return False


# ---------------------------------------------------------------- Lemma 'Representatives'
def check_reps(ms):
    q = len(ms)
    R, Rs = reps(ms)
    B = list(product(*[C(m) for m in ms]))
    zero = (0,) * q
    half = (len(B) - 1) // 2
    res = {}
    for name, Z in (("R", R), ("R*", Rs)):
        assert len(Z) == half, (ms, name, "length")
        assert len(set(Z)) == half, (ms, name, "repeated")
        Bs = set(B)
        assert all(z in Bs for z in Z), (ms, name, "outside B")
        assert zero not in Z or q == 0 and not Z, (ms, name, "contains 0")
        S = set(Z)
        assert all((v in S) != (neg1(v) in S) for v in B if v != zero), (ms, name, "not one of each pair")
        assert is_chain(Z, wa), (ms, name, "not a weakly-agree chain")
        assert all(first_nonzero_positive(z) for z in Z), (ms, name, "first non-zero coordinate")
    if q >= 1:
        assert R[-1] == (0,) * (q - 1) + (2,), (ms, "last term of R")
    prop_star = (len(Rs) > 0 and wa(Rs[-1], neg1(Rs[0])))
    if q >= 2:
        assert prop_star, (ms, "R* closing property")
    res["R* closing property"] = prop_star
    res["R closing property"] = (len(R) > 0 and wa(R[-1], neg1(R[0])))
    return res


def run_reps():
    n = 0
    fails_q1 = 0
    R_closing_fail = []
    for q in range(0, 6):
        pool = [3, 5, 7, 9]
        if q >= 4:
            pool = [3, 5]
        for ms in product(pool, repeat=q):
            sz = 1
            for m in ms:
                sz *= m
            if sz > 20000:
                continue
            res = check_reps(list(ms))
            n += 1
            if q == 1 and not res["R* closing property"]:
                fails_q1 += 1
            if q >= 2 and not res["R closing property"]:
                R_closing_fail.append(ms)
    print("Lemma 'Representatives': checked %d odd boxes B (q = 0..5): all statements hold." % n)
    print("   for q = 1 the closing property of R* fails in %d of the q=1 cases (as the lemma only claims it for q >= 2)" % fails_q1)
    print("   the closing property would FAIL for R (instead of R*) e.g. for:", R_closing_fail[:5],
          "(%d cases) -> R* is really needed" % len(R_closing_fail))


# ---------------------------------------------------------------- Lemma 'Class path'
def check_G(con, L1, L2, L3, expect_ok=True):
    k, q = con.k, con.q
    T = con.G(L1, L2, L3)
    Om = set()
    for y in product(*[P(n) for n in con.evens]):
        for z in product(*[C(m) for m in con.odds]):
            Om.add(y + z)
            Om.add(neg1(y + z))
    okchain = is_chain(T, opp)
    okcover = (len(T) == len(Om) and set(T) == Om)
    okstart = (T[0] == con.cplus)
    if L3:
        okend = (T[-1] == neg1((1,) * k + L3[-1]))
    else:
        okend = (T[-1] == neg1(con.cplus))
    return okchain, okcover, okstart, okend


def run_class_path():
    nchecked = 0
    nrandom = 0
    need_assumption_violations = 0
    counter = []
    boxes = [b for b in sorted_boxes(400) if any(n % 2 == 0 for n in b)]
    for b in boxes:
        con = Construction(b, rng)
        k, q, a = con.k, con.q, con.a
        R, Rs = reps(con.odds)
        triples = []
        if q == 0:
            triples.append(([], [], []))
        else:
            triples.append((neg(R), [], R))
            triples.append((Rs, neg(Rs), []))
            triples.append(([], neg(R), R))
            triples.append((R, [], neg(R)))
            triples.append(([], [], R + [])) if False else None
            # random cuts of the chain R: pieces R[:i], R[i:], -R
            for _ in range(4):
                i = rng.randint(0, len(R))
                pieces = [R[:i], R[i:], neg(R)]
                rng.shuffle(pieces)
                triples.append(tuple(pieces))
                pieces = [neg(R)[:i], neg(R)[i:], R]
                rng.shuffle(pieces)
                triples.append(tuple(pieces))
        for tr in triples:
            if tr is None:
                continue
            L1, L2, L3 = tr
            # hypotheses of the lemma
            allv = L1 + L2 + L3
            assert all(is_chain(L, wa) for L in (L1, L2, L3))
            assert len(set(allv)) == len(allv) == (len(list(product(*[C(m) for m in con.odds]))) - 1)
            extra_needed = (a == 1 and L1 and L2)
            extra_holds = (not extra_needed) or wa(L1[-1], L2[0])
            res = check_G(con, L1, L2, L3)
            if extra_holds:
                assert all(res), (b, "Lemma class path fails", res)
                nchecked += 1
            else:
                need_assumption_violations += 1
                if not res[0]:
                    counter.append(b)
            nrandom += 1
    print("Lemma 'Class path': %d instances with the hypotheses satisfied (boxes with k >= 1, N <= 400): all statements hold." % nchecked)
    print("   instances with a = 1, L1, L2 non-empty and the additional assumption violated: %d; in %d of them G is not an opp-chain (e.g. %s)"
          % (need_assumption_violations, len(counter), counter[:4]))
    # the specific uses in the note with a = 1:
    for b in [(2, 3), (2, 5), (2, 3, 3), (2, 3, 5), (2, 3, 3, 3), (2, 5, 3, 3), (2, 3, 3, 3, 3)]:
        con = Construction(b, rng, shuffle_sides=False)
        R, Rs = reps(con.odds)
        r1 = check_G(con, Rs, neg(Rs), [])
        r2 = check_G(con, R, neg(R), [])
        print("   a=1 box %s: G(R*,-R*,0) opp-chain: %s ; G(R,-R,0) opp-chain: %s" % ("x".join(map(str, b)), r1[0], r2[0]))


# ---------------------------------------------------------------- proof of Prop 'lower', case k >= 2
def w(v):
    return sum(abs(c) for c in v)


def ell2(T):  # twice the Manhattan length in original coordinates = L1 length in doubled coordinates
    return sum(sum(abs(a - b) for a, b in zip(T[i], T[i + 1])) for i in range(len(T) - 1))


def run_doubling():
    n = 0
    for b in sorted_boxes(700):
        k = sum(1 for x in b if x % 2 == 0)
        if k < 2:
            continue
        con = Construction(b, rng)
        q = con.q
        trace = []
        T = con.build(trace)
        assert len(trace) == k
        T0 = trace[0]
        assert is_chain(T0, opp), (b, "T0 not opp-chain")
        t0 = T0[-1]
        if q == 0:
            assert t0 == neg1(con.cplus)
        else:
            assert t0 == neg1((1,) * k + (0,) * (q - 1) + (2,)), (b, "t0")
        allv = list(product(*[C(x) for x in con.evens + con.odds]))
        for j in range(0, k):
            Tj = trace[j]
            want = [v for v in allv if len(set(1 if c > 0 else -1 for c in v[j:k])) == 1]  # x_{j+1..k} common sign
            assert len(Tj) == len(want) and set(Tj) == set(want), (b, j, "vertex set of T_j")
            assert Tj[0] == con.cplus
            if j >= 1:
                assert Tj[-1] == con.nu(j, con.cplus), (b, j, "end of T_j")
            l2 = ell2(Tj)
            assert l2 % 2 == 0
            delta = sum(w(v) for v in Tj) - l2 // 2
            if j == 0:
                assert 2 * delta == k + w(t0), (b, "delta_0")
            else:
                assert delta == k + 2 ** j - 1, (b, j, "delta_j", delta)
        n += 1
    print("Proof of Prop. 'lower', case k >= 2: claims on T_j (vertex set, start, end t_j, delta_j, t_0, T_0 opp-chain) hold for all %d sorted boxes with k >= 2, N <= 700." % n)


# ---------------------------------------------------------------- constructed orderings satisfy Theorem 'ext'
def run_ext_on_constructions():
    n = 0
    for b in sorted_boxes(700) + [bb for bb in ordered_boxes(120)]:
        con = Construction(b, rng)
        T = con.build()
        k, q = con.k, con.q
        lam = lambda u, v: sum(min(abs(x), abs(y)) for x, y in zip(u, v) if x * y > 0)
        sig = lambda v: tuple(1 if c > 0 else -1 for c in v[:k])
        cls = lambda v: frozenset([sig(v), neg1(sig(v))])
        steps = list(zip(T, T[1:]))
        if k >= 1 and not con.two_odd:
            E1 = (w(T[0]) == k and w(T[-1]) == k)
            s = sum(1 for u, v in steps if cls(u) != cls(v))
            E2 = (s == 2 ** (k - 1) - 1)
            E3 = all(lam(u, v) == 0 for u, v in steps if cls(u) == cls(v))
            E4 = all(lam(u, v) == 1 for u, v in steps if cls(u) != cls(v))
            assert E1 and E2 and E3 and E4, (b, E1, E2, E3, E4)
        elif k == 0:
            assert all(lam(u, v) == 0 for u, v in steps) and sorted([w(T[0]), w(T[-1])]) == [0, 2], b
        else:
            assert all(lam(u, v) == 0 for u, v in steps) and sorted([w(T[0]), w(T[-1])]) == [1, 3], b
        n += 1
    print("Constructed orderings satisfy the conditions of Theorem 'ext' ((E1)-(E4), resp. (b), (c)) for all %d boxes tested." % n)


if __name__ == "__main__":
    run_reps()
    run_class_path()
    run_doubling()
    run_ext_on_constructions()
