#!/usr/bin/env python3
"""Referee's independent brute force for RESULT.md  (Prop. 5.1(c) and section 6.3).

Nothing is imported from experiments/gridhp.  Standard library only.

* Lengths are always computed from raw coordinates with |x - y|.
* The conditions of section 6.3 are evaluated literally, again from raw coordinates
  (class Cond below); they never go through the cost identity of Lemma 4.2.
* Two independent engines:
    - full enumeration of all N! orderings              (N <= 10)
    - subset DP (max length + number of optimal orderings) and a second DP that counts the
      orderings satisfying the 6.3 conditions together with the min / max of their raw lengths
      (N <= 18).  "set of optimal orderings == set described in 6.3"  <=>
      n_sat == n_opt  and  min length(sat) == max length(sat) == M.
  The two engines are cross-checked against each other on every box with N <= 8.

Usage:  python3 brute.py            (everything, about 1-2 minutes)
        python3 brute.py quick      (N <= 12 only)
"""
import sys
import time
from array import array
from itertools import permutations, product
from math import prod

BAD = 10 ** 6


def pts_of(dims):
    return list(product(*[range(1, n + 1) for n in dims]))


def l1(u, v):
    return sum(abs(a - b) for a, b in zip(u, v))


def S_of(dims):
    N = prod(dims)
    return sum((N // n) * (n * n // 2) for n in dims)


def is_2xodd(dims):
    return len(dims) == 2 and min(dims) == 2 and max(dims) % 2 == 1


def c_claimed(dims):
    """c(D) of the Theorem (section 2), sides in any order."""
    k = sum(1 for n in dims if n % 2 == 0)
    if k == 0:
        return 1
    if is_2xodd(dims):
        return 2
    return k + 2 ** (k - 1) - 1


class Cond:
    """Section 6.3 read literally.

    k >= 1:  (1) v_1, v_N central vertices
             (2) the class changes exactly 2^(k-1) - 1 times
             (3) a step inside a block: opposite orthants, no odd coordinate strictly on the same side
             (4) a step between blocks: exactly one clash, on an even side, where at least one of the
                 two vertices is adjacent to the centre
                 reading 'coord'  : ... has distance 1/2 from the centre IN THAT COORDINATE
                 reading 'global' : ... is a central vertex (adjacent to the centre of the box)
    k == 0:  endpoints = {centre, a neighbour of the centre}, all steps loss-free.
    """

    def __init__(self, dims, reading="coord"):
        self.dims = tuple(dims)
        self.r = len(dims)
        self.E = [i for i in range(self.r) if dims[i] % 2 == 0]
        self.O = [i for i in range(self.r) if dims[i] % 2 == 1]
        self.k = len(self.E)
        self.reading = reading
        self.target = 2 ** (self.k - 1) - 1 if self.k >= 1 else 0

    def side(self, v, i):
        d = 2 * v[i] - (self.dims[i] + 1)
        return (d > 0) - (d < 0)

    def depth2(self, v, i):
        """twice the distance of v_i to the centre of side i"""
        return abs(2 * v[i] - (self.dims[i] + 1))

    def central(self, v):
        return (all(self.depth2(v, i) == 1 for i in self.E)
                and all(self.depth2(v, i) == 0 for i in self.O))

    def cls(self, v):
        o = tuple(self.side(v, i) for i in self.E)
        return min(o, tuple(-x for x in o))

    def clashes(self, u, v):
        return [i for i in range(self.r) if self.side(u, i) * self.side(v, i) == 1]

    def step_kind(self, u, v):
        if self.cls(u) == self.cls(v):                      # step inside a block: condition (3)
            opp = all(self.side(u, i) == -self.side(v, i) for i in self.E)
            odd_ok = all(self.side(u, i) * self.side(v, i) != 1 for i in self.O)
            return "in" if (opp and odd_ok) else "bad"
        cl = self.clashes(u, v)                             # step between blocks: condition (4)
        if len(cl) == 1 and cl[0] in self.E:
            if self.reading == "coord":
                near = self.depth2(u, cl[0]) == 1 or self.depth2(v, cl[0]) == 1
            else:
                near = self.central(u) or self.central(v)
            if near:
                return "out"
        return "bad"

    def ends_ok(self, u, v):
        if self.k >= 1:
            return self.central(u) and self.central(v)
        z = tuple((n + 1) // 2 for n in self.dims)
        return (u == z and l1(v, z) == 1) or (v == z and l1(u, z) == 1)


class Cond2xOdd(Cond):
    """NOT in the note: the referee's guess for the optimal orderings of 2 x odd:
    all steps loss-free, one endpoint in the middle layer, the other next to the middle layer."""

    def ends_ok(self, u, v):
        o = self.O[0]
        return sorted((self.depth2(u, o), self.depth2(v, o))) == [0, 2]


def matrices(dims, cond):
    P = pts_of(dims)
    D = [[l1(u, v) for v in P] for u in P]
    code = {"in": 0, "out": 1, "bad": BAD}
    Q = [[BAD if u == v else code[cond.step_kind(u, v)] for v in P] for u in P]
    EO = [[cond.ends_ok(u, v) for v in P] for u in P]
    return P, D, Q, EO


# ----------------------------------------------------------------------------- engine 1

def enum_box(dims, cond, examples=3):
    """All N! orderings.  Returns M, n_opt, n_sat, n_sat_and_opt, lists of counterexamples."""
    P, D, Q, EO = matrices(dims, cond)
    N = len(P)
    target = cond.target
    lenhist = {}
    sathist = {}
    for p in permutations(range(N)):
        L = 0
        q = 0
        a = p[0]
        for b in p[1:]:
            L += D[a][b]
            q += Q[a][b]
            a = b
        lenhist[L] = lenhist.get(L, 0) + 1
        if q == target and EO[p[0]][a]:
            sathist[L] = sathist.get(L, 0) + 1
    M = max(lenhist)
    n_opt = lenhist[M]
    n_sat = sum(sathist.values())
    n_both = sathist.get(M, 0)
    opt_not_sat, sat_not_opt = [], []
    if n_both != n_opt or n_both != n_sat:                 # second pass only to print witnesses
        for p in permutations(range(N)):
            L = sum(D[a][b] for a, b in zip(p, p[1:]))
            q = sum(Q[a][b] for a, b in zip(p, p[1:]))
            sat = q == target and EO[p[0]][p[-1]]
            if L == M and not sat and len(opt_not_sat) < examples:
                opt_not_sat.append([P[i] for i in p])
            if sat and L != M and len(sat_not_opt) < examples:
                sat_not_opt.append(([P[i] for i in p], L))
            if len(opt_not_sat) >= examples and len(sat_not_opt) >= examples:
                break
    return M, n_opt, n_sat, n_both, opt_not_sat, sat_not_opt


def check_block_phrase(dims):
    """(2): 'changes class exactly 2^(k-1)-1 times, i.e. every class is one contiguous block'.
    Verified on all orderings."""
    cond = Cond(dims)
    P = pts_of(dims)
    cl = [cond.cls(v) for v in P]
    ids = {c: j for j, c in enumerate(sorted(set(cl)))}
    cl = [ids[c] for c in cl]
    ncls = len(ids)
    assert ncls == 2 ** (cond.k - 1)
    for p in permutations(range(len(P))):
        seq = [cl[i] for i in p]
        changes = sum(1 for a, b in zip(seq, seq[1:]) if a != b)
        runs = changes + 1
        contiguous = runs == ncls
        if (changes == cond.target) != contiguous:
            return False
    return True


# ----------------------------------------------------------------------------- engine 2

def dp_opt(dims):
    """Subset DP on raw L1 distances: maximum length and number of orderings attaining it."""
    P = pts_of(dims)
    N = len(P)
    D = [[l1(u, v) for v in P] for u in P]
    size = 1 << N
    best = array("h", [-1]) * (size * N)
    cnt = array("q", [0]) * (size * N)
    for i in range(N):
        best[(1 << i) * N + i] = 0
        cnt[(1 << i) * N + i] = 1
    full = size - 1
    for mask in range(1, full):
        base = mask * N
        free = full ^ mask
        fl = []
        f = free
        while f:
            low = f & -f
            fl.append((low.bit_length() - 1, (mask | low) * N))
            f ^= low
        m = mask
        while m:
            low = m & -m
            last = low.bit_length() - 1
            m ^= low
            b = best[base + last]
            c = cnt[base + last]
            Dl = D[last]
            for nxt, nb in fl:
                idx = nb + nxt
                v = b + Dl[nxt]
                o = best[idx]
                if v > o:
                    best[idx] = v
                    cnt[idx] = c
                elif v == o:
                    cnt[idx] += c
    base = full * N
    M = max(best[base + i] for i in range(N))
    n_opt = sum(cnt[base + i] for i in range(N) if best[base + i] == M)
    return M, n_opt


def dp_sat(dims, cond):
    """Number of orderings satisfying the conditions encoded in `cond`
    (endpoint condition, no 'bad' step, exactly cond.target steps of kind 'out'),
    with the minimum and maximum of their raw lengths."""
    P, D, Q, EO = matrices(dims, cond)
    N = len(P)
    target = cond.target
    full = (1 << N) - 1
    total = 0
    lo_all, hi_all = None, None
    for s in range(N):
        ends = [e for e in range(N) if EO[s][e] and e != s]
        if not ends:
            continue
        cur = {((1 << s), s, 0): (1, 0, 0)}
        for _ in range(N - 1):
            new = {}
            for (mask, last, nout), (c, lo, hi) in cur.items():
                Ql = Q[last]
                Dl = D[last]
                for nxt in range(N):
                    bit = 1 << nxt
                    if mask & bit:
                        continue
                    qq = Ql[nxt]
                    if qq >= BAD:
                        continue
                    no = nout + qq
                    if no > target:
                        continue
                    key = (mask | bit, nxt, no)
                    d = Dl[nxt]
                    old = new.get(key)
                    if old is None:
                        new[key] = (c, lo + d, hi + d)
                    else:
                        new[key] = (old[0] + c, min(old[1], lo + d), max(old[2], hi + d))
            cur = new
            if not cur:
                break
        for e in ends:
            st = cur.get((full, e, target))
            if st:
                total += st[0]
                lo_all = st[1] if lo_all is None else min(lo_all, st[1])
                hi_all = st[2] if hi_all is None else max(hi_all, st[2])
    return total, lo_all, hi_all


# ----------------------------------------------------------------------------- driver

def name(dims):
    return "x".join(map(str, dims))


def verdict_63(dims, M, n_opt, n_sat, n_both):
    S = S_of(dims)
    ok_formula = (S - M == c_claimed(dims))
    if is_2xodd(dims):
        return ok_formula, ("6.3 n/a (2 x odd); orderings with cost k+2^(k-1)-1: %d" % n_sat)
    same = (n_opt == n_sat == n_both)
    return ok_formula and same, ("6.3 sets equal" if same else "6.3 MISMATCH")


def run_enum(dims):
    t0 = time.time()
    cond = Cond(dims)
    M, n_opt, n_sat, n_both, ons, sno = enum_box(dims, cond)
    ok, msg = verdict_63(dims, M, n_opt, n_sat, n_both)
    S = S_of(dims)
    print(f"ENUM {name(dims):8s} N={prod(dims):2d} k={cond.k} S={S:3d} M={M:3d} S-M={S - M} c_claimed={c_claimed(dims)} "
          f"| optimal={n_opt} sat={n_sat} both={n_both} | {'OK ' if ok else 'FAIL'} {msg}  [{time.time() - t0:.1f}s]")
    if not is_2xodd(dims):                                 # 6.3 does not claim anything for 2 x odd
        for w in ons:
            print("     optimal but violates 6.3:", w)
    for w, L in sno:
        print("     satisfies 6.3 but length", L, ":", w)
    extra = None
    if is_2xodd(dims):
        c2 = Cond2xOdd(dims)
        M2, n_opt2, n_sat2, n_both2, _, _ = enum_box(dims, c2)
        extra = (n_opt2 == n_sat2 == n_both2)
        print(f"     referee's characterisation for 2 x odd (loss-free, endpoint depths 0 and 1): "
              f"sat={n_sat2} both={n_both2} optimal={n_opt2} -> {'sets equal' if extra else 'MISMATCH'}")
    return ok, (M, n_opt, n_sat, n_both)


def run_dp(dims, crosscheck=None):
    t0 = time.time()
    cond = Cond(dims)
    M, n_opt = dp_opt(dims)
    n_sat, lo, hi = dp_sat(dims, cond)
    n_both = n_sat if (n_sat and lo == hi == M) else (0 if not n_sat else None)
    S = S_of(dims)
    ok_formula = (S - M == c_claimed(dims))
    if is_2xodd(dims):
        ok = ok_formula and n_sat == 0
        msg = "6.3 n/a (2 x odd); orderings with cost k+2^(k-1)-1: %d" % n_sat
    else:
        same = (n_sat == n_opt and lo == hi == M)
        ok = ok_formula and same
        msg = "6.3 sets equal" if same else "6.3 MISMATCH"
    print(f"DP   {name(dims):8s} N={prod(dims):2d} k={cond.k} S={S:3d} M={M:3d} S-M={S - M} c_claimed={c_claimed(dims)} "
          f"| optimal={n_opt} sat={n_sat} len(sat) in [{lo},{hi}] | {'OK ' if ok else 'FAIL'} {msg}  [{time.time() - t0:.1f}s]")
    if is_2xodd(dims):
        c2 = Cond2xOdd(dims)
        n2, lo2, hi2 = dp_sat(dims, c2)
        same2 = (n2 == n_opt and lo2 == hi2 == M)
        print(f"     referee's characterisation for 2 x odd (loss-free, endpoint depths 0 and 1): "
              f"sat={n2} len in [{lo2},{hi2}] optimal={n_opt} -> {'sets equal' if same2 else 'MISMATCH'}")
    if crosscheck is not None:
        assert crosscheck[0] == M and crosscheck[1] == n_opt and crosscheck[2] == n_sat, \
            ("DP and enumeration disagree", dims, crosscheck, (M, n_opt, n_sat))
    return ok


def prop51c(maxn):
    """Prop. 5.1(c) directly: in 2 x n (n odd) count the orderings with cost 1, i.e. Hamiltonian paths
    of the loss-free graph between the two middle-layer vertices.  Own DFS, raw coordinates."""
    print("Prop 5.1(c): loss-free Hamiltonian paths from (1,m) to (2,m) in 2 x n")
    allzero = True
    for n in range(3, maxn + 1, 2):
        m = (n + 1) // 2
        P = [(a, b) for a in (1, 2) for b in range(1, n + 1)]
        idx = {v: i for i, v in enumerate(P)}

        def lossfree(u, v):
            if u[0] == v[0]:
                return False
            return not ((u[1] < m and v[1] < m) or (u[1] > m and v[1] > m))

        adj = [[j for j, v in enumerate(P) if j != i and lossfree(u, v)] for i, u in enumerate(P)]
        start, goal = idx[(1, m)], idx[(2, m)]
        N = len(P)
        count = 0
        nodes = 0
        stack = [(start, 1 << start, 1)]
        while stack:
            v, mask, depth = stack.pop()
            nodes += 1
            if depth == N:
                if v == goal:
                    count += 1
                continue
            for w in adj[v]:
                if not (mask >> w) & 1:
                    if w == goal and depth != N - 1:
                        continue
                    stack.append((w, mask | (1 << w), depth + 1))
        allzero &= (count == 0)
        print(f"   2x{n}: {count} such paths (search nodes {nodes})")
    return allzero


def main():
    quick = len(sys.argv) > 1 and sys.argv[1] == "quick"
    t0 = time.time()
    allok = True

    # (0) Lemma 4.1 / 4.2 on all pairs of a few boxes: d(u,v) = w(u)+w(v)-lambda(u,v), in doubled units
    for dims in [(2,), (3,), (4,), (7,), (2, 2), (2, 3), (3, 2), (2, 4), (3, 3), (4, 3), (2, 2, 2), (2, 2, 3),
                 (2, 3, 4), (2, 4, 3), (3, 4, 5), (4, 4, 4), (2, 3, 3, 2), (5, 6, 7)]:
        P = pts_of(dims)
        r = len(dims)
        X = {v: [2 * v[i] - (dims[i] + 1) for i in range(r)] for v in P}
        for u in P:
            for v in P:
                lam2 = sum(2 * min(abs(X[u][i]), abs(X[v][i])) for i in range(r) if X[u][i] * X[v][i] > 0)
                assert 2 * l1(u, v) == sum(map(abs, X[u])) + sum(map(abs, X[v])) - lam2
        assert sum(sum(map(abs, X[v])) for v in P) == S_of(dims)
    print("Lemma 4.1 (all pairs) and S = 2*sum(w): OK on 18 boxes")

    # (0b) Corollary 4 phrases 6.3 (3)/(4) as "loss-free inside a block, loses exactly 1 between blocks".
    #      loss(u,v) := dist(u,centre) + dist(v,centre) - dist(u,v), from raw coordinates (doubled units).
    for dims in [(4,), (6,), (2, 2), (2, 4), (4, 4), (4, 6), (3, 4), (2, 5), (2, 2, 2), (2, 2, 3), (2, 3, 4),
                 (4, 3, 2), (4, 4, 4), (3, 4, 5), (2, 6, 3, 2), (6, 6)]:
        cond = Cond(dims)
        P = pts_of(dims)
        W2 = {v: sum(abs(2 * v[i] - (dims[i] + 1)) for i in range(len(dims))) for v in P}
        for u in P:
            for v in P:
                if u == v:
                    continue
                loss2 = W2[u] + W2[v] - 2 * l1(u, v)
                same = cond.cls(u) == cond.cls(v)
                kind = cond.step_kind(u, v)
                assert (kind == "in") == (same and loss2 == 0), (dims, u, v)
                assert (kind == "out") == ((not same) and loss2 == 2), (dims, u, v)
    print("6.3 (3)/(4) [coordinate reading] <=> 'inside a block: loss 0; between blocks: loss exactly 1': "
          "OK on all pairs of 16 boxes")

    # (1) the phrase "i.e. one contiguous block" in condition (2)
    for dims in [(2, 2), (2, 4), (4, 2), (2, 2, 2)]:
        assert check_block_phrase(dims), dims
    print("condition (2) 'changes = 2^(k-1)-1  <=>  every class contiguous': OK on 2x2, 2x4, 4x2, 2x2x2")

    # (2) full enumeration, N <= 9 (and 2x5, N = 10)
    enum_results = {}
    enum_boxes = [(n,) for n in range(2, 10)] + [(2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (3, 3), (2, 2, 2)]
    if not quick:
        enum_boxes.append((2, 5))
    for dims in enum_boxes:
        ok, res = run_enum(dims)
        enum_results[dims] = res
        allok &= ok

    # (3) DP engine; cross-check against the enumeration for N <= 8
    for dims in [d for d in enum_boxes if prod(d) <= 8]:
        allok &= run_dp(dims, crosscheck=enum_results[dims])
    dp_boxes = [(10,), (12,), (2, 6), (6, 2), (3, 4), (4, 3), (2, 2, 3), (2, 3, 2), (3, 2, 2)]
    if not quick:
        dp_boxes += [(2, 7), (3, 5), (4, 4), (2, 8), (2, 2, 4), (2, 4, 2), (2, 2, 2, 2), (2, 3, 3), (2, 9), (3, 6),
                     (2, 2, 5), (4, 5)]          # N = 20: about 10 s and 250 MB each
    for dims in dp_boxes:
        allok &= run_dp(dims)

    # (4) the ambiguous phrase in condition (4): the 'global' reading
    for dims in [(2, 4), (4, 4)] if not quick else [(2, 4)]:
        M, n_opt = dp_opt(dims)
        n_sat, lo, hi = dp_sat(dims, Cond(dims, reading="global"))
        print(f"reading 'one of the two vertices is a central vertex' in (4), box {name(dims)}: "
              f"sat={n_sat} of optimal={n_opt}  -> {'same set' if n_sat == n_opt else 'DIFFERENT set (reading is wrong)'}")
    # an explicit optimal 4x4 ordering whose between-block step joins two non-central vertices
    w = [(3, 3), (1, 1), (4, 4), (2, 1), (3, 4), (2, 2), (4, 3), (1, 2),
         (4, 1), (1, 3), (3, 1), (1, 4), (4, 2), (2, 4), (3, 2), (2, 3)]
    assert sorted(w) == pts_of((4, 4))
    Lw = sum(l1(a, b) for a, b in zip(w, w[1:]))
    print(f"   4x4 witness: length {Lw} (S-3 = {S_of((4, 4)) - 3}), lossy step {w[7]} -> {w[8]}, "
          f"central vertices are (2,2),(2,3),(3,2),(3,3)")

    # (5) Prop 5.1(c) directly
    allok &= prop51c(9 if quick else 13)

    print(f"\nALL CHECKS {'PASSED' if allok else 'FAILED'}   total {time.time() - t0:.1f}s")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
