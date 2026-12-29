#!/usr/bin/env python3
r"""
verify_1_sperner.py: checks for Theorem 2 (Sperner compression) on examples.

Standard library only.

1. Exponent schedules S_0 for k = 1..6 and m = C(k, floor(k/2)) primes (up to 20 primes): p_i does
   not divide u_i, every other prime divides u_i, and some t_j contains p_i exactly once.
2. Construction of an all-power bijection from a given S_0-witness. The method (conjugation by
   x -> x^{w^h}, matching of coloured trees of cyclic subgroups, one prime at a time) is older and
   more explicit than the proof in the paper. H is always G or a relabelled copy of G, so these runs
   test the method, not the implication for non-isomorphic groups. The result is checked on all
   elements for all exponents 1..exp(G):
     - S_5 (order 120), from a scrambled {6, 10, 15}-witness that fails for the exponent 2;
     - D_18 x C_5 (order 90), with elements of order 9;
     - D_10 x (F_7 : C_3) (order 210), four primes and four exponents;
     - D_10 x (F_7 : C_3) x C_11 (order 2310), five primes and four exponents.
3. Negative control: the dihedral group of order 30 and C_5 x S_3 have different element orders, and
   the identity of labels is not an S_0-witness.
"""

import itertools
from collections import Counter, defaultdict
from math import comb, gcd


FIRST_20_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def build_sperner_schedule(primes: tuple[int, ...], k: int) -> tuple[list[int], list[tuple[int, ...]]]:
    """
    Construct the explicit k-element Sperner exponent set S_0 = [t_0, ..., t_{k-1}]
    for m <= C(k, floor(k/2)) distinct primes.
    """
    m = len(primes)
    limit = comb(k, k // 2)
    if m > limit:
        raise ValueError(f"m={m} exceeds Sperner capacity C({k},{k//2})={limit}")
    if k == 1:
        assert m <= 1
        return ([primes[0]] if m == 1 else [1]), [(0,)] * m
    r = (k + 1) // 2  # ceil(k/2) in {1, ..., k-1}
    assert 1 <= r <= k - 1
    subsets = list(itertools.combinations(range(k), r))[:m]
    exponents = []
    for j in range(k):
        prod = 1
        for i, A_i in enumerate(subsets):
            if j in A_i:
                prod *= primes[i]
        exponents.append(prod)
    return exponents, subsets


def verify_schedule_properties() -> None:
    for k in range(1, 7):
        m = comb(k, k // 2)
        primes = FIRST_20_PRIMES[:m]
        exps, subsets = build_sperner_schedule(primes, k)
        assert len(exps) == k and len(set(exps)) == k, f"Schedule size mismatch at k={k}"
        if k == 1:
            assert exps == [2]
            continue
        for i, p_i in enumerate(primes):
            A_i = set(subsets[i])
            # 1) Isolation word u_i = prod_{j notin A_i} t_j
            u_i = 1
            for j in range(k):
                if j not in A_i:
                    u_i *= exps[j]
            assert u_i % p_i != 0, f"p_i divides u_i at k={k}, i={i}"
            for i2, p_i2 in enumerate(primes):
                if i2 != i:
                    assert u_i % p_i2 == 0, f"p_{{i'}} fails to divide u_i at k={k}, i={i}, i'={i2}"
            # 2) Unit-shifted prime power: pick j in A_i, check v_{p_i}(t_j) == 1
            j0 = min(A_i)
            assert exps[j0] % p_i == 0 and exps[j0] % (p_i * p_i) != 0
    print("[PASS] Sperner exponent schedules verified for k = 1..6 (up to m = 20 primes with 6 exponents).")


class FiniteGroup:
    """Exact finite group represented by multiplication table on 0..N-1 with identity 0."""

    def __init__(self, name: str, mul: list[list[int]]):
        self.name = name
        self.n = len(mul)
        self.mul = mul
        self.e = 0
        # Verify identity and inverses
        for x in range(self.n):
            assert mul[0][x] == x and mul[x][0] == x
        # Precompute orders, exponent, and integer power table mod exponent
        self.orders = [1] * self.n
        exp = 1
        for x in range(self.n):
            cur = 0
            o = 0
            for step in range(1, self.n + 1):
                cur = mul[cur][x]
                if cur == 0:
                    o = step
                    break
            assert o > 0, f"No inverse for {x} in {name}"
            self.orders[x] = o
            exp = lcm(exp, o)
        self.exp = exp
        if exp <= 300:
            self.pows = [[0] * (exp + 1) for _ in range(self.n)]
            for x in range(self.n):
                self.pows[x][0] = 0
                cur = 0
                for t in range(1, exp + 1):
                    cur = mul[cur][x]
                    self.pows[x][t] = cur
                assert self.pows[x][exp] == 0
        else:
            self.pows = None

    def pow(self, x: int, t: int) -> int:
        e = t % self.exp
        if self.pows is not None:
            return self.pows[x][e]
        res = 0
        base = x
        while e > 0:
            if e & 1:
                res = self.mul[res][base]
            base = self.mul[base][base]
            e >>= 1
        return res

    def commutes(self, x: int, y: int) -> bool:
        return self.mul[x][y] == self.mul[y][x]


def make_perm_group(name: str, perms: list[tuple[int, ...]]) -> FiniteGroup:
    deg = len(perms[0])
    id_p = tuple(range(deg))
    ordered = [id_p] + [p for p in perms if p != id_p]
    idx = {p: i for i, p in enumerate(ordered)}
    mul = [[idx[tuple(p[q[i]] for i in range(deg))] for q in ordered] for p in ordered]
    return FiniteGroup(name, mul)


def make_direct_product(name: str, g1: FiniteGroup, g2: FiniteGroup) -> FiniteGroup:
    n2 = g2.n
    n = g1.n * n2
    mul = [[0] * n for _ in range(n)]
    for x1 in range(g1.n):
        for x2 in range(n2):
            x = x1 * n2 + x2
            row = mul[x]
            m1 = g1.mul[x1]
            m2 = g2.mul[x2]
            for y1 in range(g1.n):
                my1 = m1[y1] * n2
                for y2 in range(n2):
                    row[y1 * n2 + y2] = my1 + m2[y2]
    return FiniteGroup(name, mul)


def make_cyclic(m: int) -> FiniteGroup:
    return FiniteGroup(f"C_{m}", [[(i + j) % m for j in range(m)] for i in range(m)])


def make_dihedral(m: int) -> FiniteGroup:
    # D_{2m} of order 2m: elements (r, s) with r in 0.m-1, s in 0.1; (0,0) = id
    elems = [(r, s) for s in range(2) for r in range(m)]
    assert elems[0] == (0, 0)
    idx = {el: i for i, el in enumerate(elems)}
    mul = []
    for r1, s1 in elems:
        row = []
        for r2, s2 in elems:
            nr = (r1 + (r2 if s1 == 0 else -r2)) % m
            ns = (s1 + s2) % 2
            row.append(idx[(nr, ns)])
        mul.append(row)
    return FiniteGroup(f"D_{2*m}", mul)


def prime_divisors(n: int) -> tuple[int, ...]:
    ps = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            ps.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        ps.append(x)
    return tuple(ps)


def prime_power_height(order: int, p: int) -> int:
    h = 0
    cur = order
    while cur > 1:
        assert cur % p == 0
        cur //= p
        h += 1
    return h


def is_witness_for(G: FiniteGroup, H: FiniteGroup, f: list[int], exponents: list[int]) -> bool:
    if len(f) != G.n or G.n != H.n or len(set(f)) != G.n:
        return False
    for t in exponents:
        for x in range(G.n):
            if f[G.pow(x, t)] != H.pow(f[x], t):
                return False
    return True


def reconstruct_all_power_witness(
    G: FiniteGroup, H: FiniteGroup, primes: tuple[int, ...], k: int, f_S0: list[int]
) -> list[int]:
    """
    Execute the exact constructive proof of Theorem 2 + Theorem 1:
    Input: finite groups G, H with prime divisors subset `primes`, and a witness f_S0 for S_0 alone.
    Output: an all-power witness bijection g : G -> H intertwining EVERY integer power t.
    """
    m = len(primes)
    S0, subsets = build_sperner_schedule(primes, k)
    assert is_witness_for(G, H, f_S0, S0), "Input f_S0 is not a valid S_0-witness!"

    # Step 1: Build primary projectors pi_i as explicit elements of the monoid <1, S_0>.
    # Note: since G and H have the same S_0 functional digraphs, raising u_i to |G|. (or lcm_euler * |G|)
    # yields an idempotent in <1, S_0> congruent to 1 mod |G|_{p_i} and 0 mod |G|_{p_{i'}} (i' != i).
    N = G.n
    # Compute Euler totient of N to ensure u_i^{phi(N) * N} == 1 mod p_i^{a_i} and 0 mod p_{i'}^{a_{i'}}
    phi_N = N
    for p in primes:
        if N % p == 0:
            phi_N = phi_N // p * (p - 1)
    proj_power = phi_N * N

    proj_exps_G = []
    proj_exps_H = []
    if k == 1:
        proj_exps_G.append(1)
        proj_exps_H.append(1)
    else:
        for i in range(m):
            A_i = set(subsets[i])
            # Multiply words in S_0 modulo G.exp and H.exp
            u_G = 1
            u_H = 1
            for j in range(k):
                if j not in A_i:
                    u_G = (u_G * S0[j]) % G.exp
                    u_H = (u_H * S0[j]) % H.exp
            e_G = pow(u_G, proj_power, G.exp)
            e_H = pow(u_H, proj_power, H.exp)
            # Verify f_S0 intertwines the monoid word u^proj_power.
            for x in range(N):
                assert f_S0[G.pow(x, e_G)] == H.pow(f_S0[x], e_H)
            proj_exps_G.append(e_G)
            proj_exps_H.append(e_H)

    # Verify f_S0(1) == 1 (unique common fixed point / image of projectors)
    assert f_S0[0] == 0

    # Extract primary element sets G_{p_i} and H_{p_i}
    G_prim = []
    H_prim = []
    for i, p in enumerate(primes):
        gp = [x for x in range(N) if G.pow(x, proj_exps_G[i]) == x and (x == 0 or G.orders[x] % p == 0)]
        hp = [y for y in range(N) if H.pow(y, proj_exps_H[i]) == y and (y == 0 or H.orders[y] % p == 0)]
        # Exact p-power order filter:
        gp = [x for x in range(N) if all(q == p for q in prime_divisors(G.orders[x]))]
        hp = [y for y in range(N) if all(q == p for q in prime_divisors(H.orders[y]))]
        assert set(f_S0[x] for x in gp) == set(hp), f"Primary part mismatch at p={p}"
        G_prim.append(gp)
        H_prim.append(hp)

    # Step 2: Unit-shift conjugation tau_{G,i}(x) = x^{w_i^h} on elements of order p_i^h.
    h_maps = {}  # i -> dict mapping x in G_{p_i} to y in H_{p_i}
    for i, p in enumerate(primes):
        if k == 1:
            t_pick = S0[0]
        else:
            j0 = min(subsets[i])
            t_pick = S0[j0]
        assert t_pick % p == 0 and t_pick % (p * p) != 0
        w = t_pick // p

        tau_G = {}
        tau_G_inv = {}
        for x in G_prim[i]:
            if x == 0:
                tx = 0
            else:
                ht = prime_power_height(G.orders[x], p)
                tx = G.pow(x, pow(w, ht))
            tau_G[x] = tx
            tau_G_inv[tx] = x
        assert len(tau_G_inv) == len(G_prim[i]), "tau_G not bijective!"

        tau_H = {}
        for y in H_prim[i]:
            if y == 0:
                ty = 0
            else:
                ht = prime_power_height(H.orders[y], p)
                ty = H.pow(y, pow(w, ht))
            tau_H[y] = ty
        assert len(set(tau_H.values())) == len(H_prim[i]), "tau_H not bijective!"

        # Check key identity tau(x^{p*w}) == tau(x)^p on G and H.
        for x in G_prim[i]:
            assert tau_G[G.pow(x, p * w)] == G.pow(tau_G[x], p)
        for y in H_prim[i]:
            assert tau_H[H.pow(y, p * w)] == H.pow(tau_H[y], p)

        # Conjugated map f_i^# = tau_H o f_S0 o tau_G^{-1} intertwines pure p-th power.
        f_sharp = {x: tau_H[f_S0[tau_G_inv[x]]] for x in G_prim[i]}
        for x in G_prim[i]:
            assert f_sharp[G.pow(x, p)] == H.pow(f_sharp[x], p)
        h_maps[i] = f_sharp

    # Verify cross-prime commutation invariance of (h_maps[0], .., h_maps[m-1]):
    # Two elements x_i in G_{p_i}, x_j in G_{p_j} (i != j) commute iff they are the primary
    # projections of a single element z = x_i * x_j in G.
    for i in range(m):
        for j in range(i + 1, m):
            for xi in G_prim[i]:
                for xj in G_prim[j]:
                    assert G.commutes(xi, xj) == H.commutes(h_maps[i][xi], h_maps[j][xj])

    # Step 3: One-prime-at-a-time surgery extracting subgroup-poset isomorphism alpha_i : C_i(G) -> C_i(H)
    # and compatible all-power primary bijection g_i : G_{p_i} -> H_{p_i}.
    def build_cyclic_subgroup_tree(grp: FiniteGroup, elems: list[int], p: int):
        # Each cyclic subgroup C is represented as frozenset of its generators (or full subgroup,
        # with generators gen(C) = {x in C : ord(x) == |C|}); root {0} has gen = {0}.
        gen_to_sub = {}
        subs = {}
        for x in elems:
            if x == 0:
                sub = frozenset([0])
                gens = (0,)
            else:
                o = grp.orders[x]
                full = frozenset(grp.pow(x, r) for r in range(o))
                gens = tuple(sorted(z for z in full if grp.orders[z] == o))
                sub = full
            subs[sub] = gens
            gen_to_sub[x] = sub
        # Parent map C -> C^p:
        parent = {}
        children = defaultdict(list)
        for sub, gens in subs.items():
            if sub == frozenset([0]):
                parent[sub] = None
            else:
                g0 = gens[0]
                par = gen_to_sub[grp.pow(g0, p)]
                parent[sub] = par
                children[par].append(sub)
        return subs, gen_to_sub, parent, children

    for i, p in enumerate(primes):
        subs_G, _, par_G, ch_G = build_cyclic_subgroup_tree(G, G_prim[i], p)
        subs_H, _, par_H, ch_H = build_cyclic_subgroup_tree(H, H_prim[i], p)

        # Colour each cyclic subgroup C in C_i(G) and D in C_i(H) by its centralizer subset in
        # bigsqcup_{j != i} H_{p_j} (using h_maps[i] on G_{p_i}, which matches H's commutation!):
        other_H = [(j, y) for j in range(m) if j != i for y in H_prim[j]]

        def colour_G(sub):
            g0 = subs_G[sub][0]
            yg0 = h_maps[i][g0]
            return tuple(sorted((j, y) for (j, y) in other_H if H.commutes(yg0, y)))

        def colour_H(sub):
            d0 = subs_H[sub][0]
            return tuple(sorted((j, y) for (j, y) in other_H if H.commutes(d0, y)))

        # Compute canonical bottom-up coloured rooted subtree signature for every subgroup node.
        sig_G = {}
        sig_H = {}

        def compute_sig(sub, ch_dict, col_fn, memo):
            if sub in memo:
                return memo[sub]
            child_sigs = tuple(sorted(compute_sig(c, ch_dict, col_fn, memo) for c in ch_dict[sub]))
            res = (col_fn(sub), child_sigs)
            memo[sub] = res
            return res

        root_G = frozenset([0])
        root_H = frozenset([0])
        assert compute_sig(root_G, ch_G, colour_G, sig_G) == compute_sig(root_H, ch_H, colour_H, sig_H), (
            f"Coloured primary subgroup tree mismatch at p={p}!"
        )

        # Match C_i(G) -> C_i(H) top-down preserving signatures, and lift compatible generators
        # x(C)^p = x(C^p), y(alpha(C))^p = y(alpha(C^p)).
        alpha = {root_G: root_H}
        gen_choice_G = {root_G: 0}
        gen_choice_H = {root_H: 0}
        queue = [root_G]
        while queue:
            cur_G = queue.pop(0)
            cur_H = alpha[cur_G]
            cG_by_sig = defaultdict(list)
            cH_by_sig = defaultdict(list)
            for c in ch_G[cur_G]:
                cG_by_sig[sig_G[c]].append(c)
            for d in ch_H[cur_H]:
                cH_by_sig[sig_H[d]].append(d)
            assert set(cG_by_sig.keys()) == set(cH_by_sig.keys())
            for s_key in sorted(cG_by_sig.keys(), key=repr):
                list_G = cG_by_sig[s_key]
                list_H = cH_by_sig[s_key]
                assert len(list_G) == len(list_H)
                for sub_c, sub_d in zip(list_G, list_H):
                    alpha[sub_c] = sub_d
                    if cur_G == root_G:
                        x_c = subs_G[sub_c][0]
                        y_d = subs_H[sub_d][0]
                    else:
                        target_x = gen_choice_G[cur_G]
                        target_y = gen_choice_H[cur_H]
                        x_c = next(z for z in subs_G[sub_c] if G.pow(z, p) == target_x)
                        y_d = next(z for z in subs_H[sub_d] if H.pow(z, p) == target_y)
                    gen_choice_G[sub_c] = x_c
                    gen_choice_H[sub_d] = y_d
                    queue.append(sub_c)

        # Build g_i : G_{p_i} -> H_{p_i} from compatible generators: g_i(x(C)^r) = y(alpha(C))^r.
        g_i = {0: 0}
        for sub_c, gens_c in subs_G.items():
            if sub_c == root_G:
                continue
            o = len(sub_c)
            xc = gen_choice_G[sub_c]
            yd = gen_choice_H[alpha[sub_c]]
            for r in range(1, o):
                if gcd(r, p) == 1:
                    g_i[G.pow(xc, r)] = H.pow(yd, r)
        assert len(g_i) == len(G_prim[i]) and len(set(g_i.values())) == len(H_prim[i])
        # Replace h_maps[i] by g_i (one-prime-at-a-time surgery).
        h_maps[i] = g_i

    # Step 4: Assemble global bijection g(x_1 * .. * x_m) = g_1(x_1) * .. * g_m(x_m).
    g_global = [0] * N
    for x in range(N):
        y_prod = 0
        x_check = 0
        for i in range(m):
            xi = G.pow(x, proj_exps_G[i])
            x_check = G.mul[x_check][xi]
            yi = h_maps[i][xi]
            y_prod = H.mul[y_prod][yi]
        assert x_check == x, "Primary decomposition failed to multiply back to x"
        g_global[x] = y_prod

    assert len(set(g_global)) == N, "Assembled g_global is not a bijection!"
    assert is_witness_for(G, H, g_global, prime_divisors(G.exp) + tuple(range(1, min(G.exp + 1, 65)))), (
        "g_global failed power check!"
    )
    return g_global


def scramble_s0_witness_on_s5(S5: FiniteGroup, S0: list[int]) -> list[int]:
    """
    A bijection f : S_5 -> S_5 that respects {6, 10, 15} but not 2.

    On elements of order 5 the exponent 6 acts as the identity, and 10 and 15 lead to 1. So f may
    exchange two elements of order 5 from different subgroups. They are no proper powers of other
    elements, since S_5 has no elements of order 10, 15 or 20.
    """
    ord5 = [x for x in range(S5.n) if S5.orders[x] == 5]
    x0 = ord5[0]
    # Pick y0 not in <x0>
    sub_x0 = {S5.pow(x0, r) for r in range(5)}
    y0 = next(y for y in ord5 if y not in sub_x0)
    f = list(range(S5.n))
    f[x0], f[y0] = f[y0], f[x0]
    assert is_witness_for(S5, S5, f, S0), "Scrambled map failed S_0!"
    assert not is_witness_for(S5, S5, f, [2]), "Scrambled map unexpectedly intertwined t=2!"
    return f


def test_constructive_group_compression() -> None:
    # Control A: S_5 (order 120 = 2^3 * 3 * 5, exponent 60, non-abelian Sylow-2 D_8 of exponent 4.)
    S5 = make_perm_group("S_5", list(itertools.permutations(range(5))))
    assert S5.n == 120 and S5.exp == 60
    S0_3, _ = build_sperner_schedule((2, 3, 5), 3)
    assert S0_3 == [6, 10, 15]
    f_bad = scramble_s0_witness_on_s5(S5, S0_3)
    g_fixed = reconstruct_all_power_witness(S5, S5, (2, 3, 5), 3, f_bad)
    assert is_witness_for(S5, S5, g_fixed, list(range(1, 61)))
    print("[PASS] Constructive Sperner reconstruction verified on S_5 (order 120, exp 60, non-abelian Sylow-2 D_8) from scrambled {6, 10, 15}-witness.")

    # Control A2: Odd prime-square height h = 2 (D_18 x C_5, order 90 = 2 * 3^2 * 5, exponent 90):
    # At p = 3, t_pick = 6 = 3 * 2 has w = 2, so on elements of order 9 (h = 2),
    # 3 * w = 6 != 3 * w^2 = 12 === 3 (mod 9), genuinely exercising tau(x) = x^{w^h}!
    G90 = make_direct_product("D_18 x C_5", make_dihedral(9), make_cyclic(5))
    assert G90.n == 90 and G90.exp == 90
    sig90 = [(49 * x) % 90 for x in range(90)]  # gcd(49, 90) = 1
    sig90_inv = [0] * 90
    for x, sx in enumerate(sig90):
        sig90_inv[sx] = x
    H90 = FiniteGroup("Permuted(D_18 x C_5)", [[sig90[G90.mul[sig90_inv[u]][sig90_inv[v]]] for v in range(90)] for u in range(90)])
    g90 = reconstruct_all_power_witness(G90, H90, (2, 3, 5), 3, sig90)
    assert is_witness_for(G90, H90, g90, list(range(1, 91)))
    print("[PASS] Odd prime-square height h = 2 conjugation tau(x) = x^{w^h} verified on D_18 x C_5 (order 90, exp 90).")

    # Control B: D_10 x (F_7 : C_3), order 210, four primes. First F_7 : C_3, where b acts by 2^b.
    frob21_elems = [(v, b) for b in range(3) for v in range(7)]
    frob21_idx = {el: i for i, el in enumerate(frob21_elems)}
    frob21_mul = [
        [frob21_idx[((v1 + pow(2, b1, 7) * v2) % 7, (b1 + b2) % 3)] for (v2, b2) in frob21_elems]
        for (v1, b1) in frob21_elems
    ]
    Frob21 = FiniteGroup("F_7:C_3", frob21_mul)
    D10 = make_dihedral(5)
    G210 = make_direct_product("D_10 x (F_7:C_3)", D10, Frob21)
    assert G210.n == 210 and G210.exp == 210

    primes4 = (2, 3, 5, 7)
    S0_4, _ = build_sperner_schedule(primes4, 4)
    assert len(S0_4) == 4
    # Conjugate G210 by a random-looking deterministic permutation sigma to create an isomorphic group H210
    # so f_S0 is a non-identity bijection G210 -> H210:
    sigma = [(73 * x) % 210 for x in range(210)]  # gcd(73, 210) = 1, sigma(0) = 0
    sigma_inv = [0] * 210
    for x, sx in enumerate(sigma):
        sigma_inv[sx] = x
    H210_mul = [[sigma[G210.mul[sigma_inv[u]][sigma_inv[v]]] for v in range(210)] for u in range(210)]
    H210 = FiniteGroup("Permuted(D_10 x (F_7:C_3))", H210_mul)
    g210 = reconstruct_all_power_witness(G210, H210, primes4, 4, sigma)
    assert is_witness_for(G210, H210, g210, list(range(1, 211)))
    print(f"[PASS] Constructive 4-prime Sperner compression (S_0 = {S0_4}) verified on D_10 x (F_7:C_3) (order 210).")

    # Control B2 (STRICT SUBLINEAR COMPRESSION k = 4 < 5 = m.):
    # 5-prime non-abelian group G2310 = (D_10 x (F_7:C_3)) x C_11 of order 2310 = 2 * 3 * 5 * 7 * 11
    # compressed into ONLY k = 4 exponents S_0 = [30, 154, 21, 55].
    G2310 = make_direct_product("D_10 x (F_7:C_3) x C_11", G210, make_cyclic(11))
    assert G2310.n == 2310 and G2310.exp == 2310
    primes5 = (2, 3, 5, 7, 11)
    S0_5_in_4, _ = build_sperner_schedule(primes5, 4)
    assert S0_5_in_4 == [30, 154, 21, 55] and len(S0_5_in_4) == 4
    # H is G with the labels permuted by x -> 137 x mod 2310.
    sig2310 = [(137 * x) % 2310 for x in range(2310)]
    sig2310_inv = [0] * 2310
    for x, sx in enumerate(sig2310):
        sig2310_inv[sx] = x
    H2310_mul = [[sig2310[G2310.mul[sig2310_inv[u]][sig2310_inv[v]]] for v in range(2310)] for u in range(2310)]
    H2310 = FiniteGroup("Permuted(G2310)", H2310_mul)
    g2310 = reconstruct_all_power_witness(G2310, H2310, primes5, 4, sig2310)
    assert is_witness_for(G2310, H2310, g2310, list(range(1, 2311)))
    print(f"[PASS] Strict sublinear Sperner compression (m = 5 primes -> k = 4 exponents {S0_5_in_4}) verified on order 2310.")

    # Control C (Negative control): D_30 (dihedral of order 30, i.e. C_15 \rtimes C_2) vs C_5 x S_3 (order 30).
    D30 = make_dihedral(15)
    C5_x_S3 = make_direct_product("C_5 x S_3", make_cyclic(5), make_dihedral(3))
    assert D30.n == 30 and C5_x_S3.n == 30
    # D_30 has 15 involutions and 0 elements of order 6; C_5 x S_3 has 3 involutions and 12 elements of order 10.
    assert Counter(D30.orders) != Counter(C5_x_S3.orders)
    assert not is_witness_for(D30, C5_x_S3, list(range(30)), S0_3)
    print("[PASS] Negative control D_30 vs C_5 x S_3 rejected as expected.")


if __name__ == "__main__":
    verify_schedule_properties()
    test_constructive_group_compression()
    print("verify_1_sperner.py: ALL CHECKS PASSED.")
