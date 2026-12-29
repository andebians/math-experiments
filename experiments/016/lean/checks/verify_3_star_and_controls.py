#!/usr/bin/env python3
r"""
verify_3_star_and_controls.py — Exact computational verification for Theorem 3 (Star-commutation
two-power reconstruction for unboundedly many primes, including non-abelian and non-solvable
complements) and finite-group hierarchy controls.

Standard library only. Executes:
1. Primitive-root Chinese Remainder Theorem pair {s, t} builder for Theorem 3:
   Given primes p_1 < p_2 < ... < p_{m-1} and hub prime p_m (distinct from p_1..p_{m-1}):
   - verifies v_{p_m}(s) == 1 and s mod p_i is a primitive root mod p_i (order p_i - 1) for 1 <= i <= m-1;
   - verifies (p_1 * ... * p_{m-1}) | t and t mod p_m is a primitive root mod p_m (order p_m - 1).
2. Constructive Flag-Complex Reconstruction from {s, t} alone (given matching order spectrum):
   - Recovers G_{p_m} \ {1} via z^s == 1 (z != 1) and partitions it into exact cyclic subgroups V_m
     as (p_m - 1)-cycles of z -> z^t!
   - Recovers each G_{p_i} \ {1} (1 <= i <= m-1) via z^t == 1 and exact s-cycle length (p_i - 1)
     (pairwise distinct since p_1 - 1 < p_2 - 1 < ... < p_{m-1} - 1!), partitioning it into exact
     cyclic subgroups V_i!
   - Recovers every cross-commutation edge (C_i, C_m) in E_{i,m} from elements z of order p_i * p_m
     via the projections z^{s^{p_i - 1}} = x_i and z^{t^{p_m - 1}} = x_m — both explicit iterates
     of s and t!
   - Verified on three groups with non-abelian complement (not covered by 011-014). The three-prime
     groups (a), (b) are covered by Theorem 3 of 010 (spokes never commute); (c) is not:
     (a) F_5^3 \rtimes S_3 (order 750, exponent 30 = 2 * 3 * 5, 3 primes, CRT pair {s, t} = {5, 12});
     (b) F_7^3 \rtimes A_4 (order 4,116, exponent 42 = 2 * 3 * 7, 3 primes, non-abelian A_4 complement);
     (c) F_{11}^3 \rtimes A_5 (order 79,860, exponent 330 = 2 * 3 * 5 * 11, 4 primes, NON-SOLVABLE
         icosahedral simple complement A_5 in SL_3(F_{11}), CRT pair {s, t} = {77, 90}!).
3. Hierarchy Control (Conformal equivalence != 1-wise power equivalence ~_5^{(1)}):
   - Constructs two explicit exponent-6 finite groups G_conf, H_conf = (F_3^2 \rtimes C_2)^3 of order
     5,832 = 3^6 * 8 having the EXACT SAME element-order spectrum (1 + 999 + 728 + 4,104 = 5,832),
     and verifies that the single power map P_2 (x -> x^2) already has distinct preimage-size
     distributions, proving conformal equivalence is strictly weaker than G ~_5^{(1)} H.
"""

import itertools
from collections import Counter, defaultdict
from math import gcd


def primitive_root_mod_prime(p: int) -> int:
    if p == 2:
        return 1
    phi = p - 1
    factors = []
    d = 2
    x = phi
    while d * d <= x:
        if x % d == 0:
            factors.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        factors.append(x)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise RuntimeError(f"No primitive root for {p}")


def build_star_crt_pair(spokes: tuple[int, ...], hub: int) -> tuple[int, int]:
    """
    Construct explicit positive integers (s, t) for Theorem 3:
      - hub | s, hub^2 not | s, and s === g_i (mod p_i) for every spoke p_i;
      - (prod spokes) | t, and t === g_hub (mod hub).
    """
    assert len(spokes) >= 1
    assert list(spokes) == sorted(set(spokes)) and hub not in spokes
    P = 1
    for p in spokes:
        P *= p
    # Target residue r0 mod P such that r0 === g_i (mod p_i) for each spoke p_i:
    r0 = 0
    for p in spokes:
        g_i = primitive_root_mod_prime(p)
        rest = P // p
        inv = pow(rest, -1, p)
        r0 = (r0 + g_i * rest * inv) % P
    for p in spokes:
        assert r0 % p == primitive_root_mod_prime(p)

    # Choose s = hub * u with s === r0 (mod P) and hub not dividing u:
    u = (r0 * pow(hub, -1, P)) % P
    if u == 0:
        u += P
    if u % hub == 0:
        u += P
    s = hub * u
    assert s % hub == 0 and s % (hub * hub) != 0
    for p in spokes:
        assert s % p == primitive_root_mod_prime(p)

    # Choose t = P * k0 with t === g_hub (mod hub):
    g_hub = primitive_root_mod_prime(hub)
    k0 = (g_hub * pow(P, -1, hub)) % hub
    assert k0 != 0
    t = P * k0
    assert t % P == 0 and t % hub == g_hub
    return s, t


def verify_star_reconstruction_on_semidirect(
    name: str,
    p_hub: int,
    dim: int,
    B_mats: list[tuple[tuple[int, ...], ...]],
    B_mul: list[list[int]],
    spokes: tuple[int, ...],
) -> None:
    """
    For G = F_{p_hub}^dim \rtimes B (squarefree exponent E = p_hub * prod(spokes), where every element
    of B has order 1 or a spoke prime p_i):
    1) Verifies star-commutation structure: E_{ij} = empty for 1 <= i < j <= m-1, while E_{i, hub}
       is non-empty and non-complete (0 < |E_{i, hub}| < |V_i| * |V_hub|) for every spoke p_i!
    2) Computes the Theorem 3 pair {s, t} and verifies DIRECTLY ON ALL |G| = p_hub^dim * |B| ELEMENTS
       that the {s, t} power maps alone (via s-cycles, t-cycles, s^{p_i - 1}, and t^{p_hub - 1})
       uniquely recover every primary cyclic subgroup set V_i, V_hub and every edge set E_{i, hub}
       of the commutation flag complex Gamma(G)!
    """
    nB = len(B_mats)
    nV = p_hub ** dim
    N = nV * nB
    s, t = build_star_crt_pair(spokes, p_hub)

    # Encode vectors in F_{p_hub}^dim as 0..nV-1 in base p_hub (0 = zero vector, B[0] = identity matrix)
    vecs = list(itertools.product(range(p_hub), repeat=dim))
    vec_idx = {v: i for i, v in enumerate(vecs)}
    assert vecs[0] == (0,) * dim

    # Precompute B-orders and verify every non-identity element of B has prime order in `spokes`!
    B_ord = [1] * nB
    for b in range(1, nB):
        cur = b
        o = 1
        while cur != 0:
            cur = B_mul[cur][b]
            o += 1
        assert o in spokes, f"Non-spoke order {o} in complement B of {name}"
        B_ord[b] = o

    # Precompute matrix action act[b][v_i] -> v_j and vector addition?
    # Even faster: for each b in B, precompute linear sum T_k(b) = I + b + ... + b^{k-1} for k in {s, t}!
    # Because in V \rtimes B: (v, b)^k = ((I + b + ... + b^{k-1}) v, b^k), and since ord(b) in {1} U spokes
    # is small (<= 5!), (I + b + ... + b^{k-1}) depends ONLY on k and b!!
    def mat_mul(X, Y):
        return tuple(
            tuple(sum(X[r][c] * Y[c][ col] for c in range(dim)) % p_hub for col in range(dim))
            for r in range(dim)
        )

    def mat_add(X, Y):
        return tuple(tuple((X[r][c] + Y[r][c]) % p_hub for c in range(dim)) for r in range(dim))

    I_mat = tuple(tuple(1 if r == c else 0 for c in range(dim)) for r in range(dim))
    Z_mat = tuple(tuple(0 for _ in range(dim)) for _ in range(dim))
    assert B_mats[0] == I_mat

    def power_op_table(exp_k: int) -> list[int]:
        r"""Compute x -> x^{exp_k} for all x in 0..N-1 in G = V \rtimes B."""
        out = [0] * N
        for b in range(nB):
            ob = B_ord[b]
            # Compute B-power b^{exp_k} and geometric matrix sum S = sum_{j=0}^{exp_k - 1} M^j
            # Using period ob: exp_k = q * ob + rem
            q, rem = divmod(exp_k, ob)
            M = B_mats[b]
            cur_M = I_mat
            period_sum = Z_mat
            rem_sum = Z_mat
            b_cur = 0
            b_rem = 0
            for j in range(ob):
                if j == rem:
                    rem_sum = period_sum
                    b_rem = b_cur
                period_sum = mat_add(period_sum, cur_M)
                cur_M = mat_mul(cur_M, M)
                b_cur = B_mul[b_cur][b]
            assert cur_M == I_mat and b_cur == 0
            q_mod = q % p_hub
            q_scaled = tuple(tuple((q_mod * period_sum[r][c]) % p_hub for c in range(dim)) for r in range(dim))
            S_mat = mat_add(q_scaled, rem_sum)

            # Apply S_mat to all v in 0..nV-1
            for vi, v in enumerate(vecs):
                nv = tuple(sum(S_mat[r][c] * v[c] for c in range(dim)) % p_hub for r in range(dim))
                out[vi * nB + b] = vec_idx[nv] * nB + b_rem
        return out

    P_s = power_op_table(s)
    P_t = power_op_table(t)

    # Now reconstruct the ENTIRE flag complex Gamma(G) PURELY from P_s and P_t (without looking at V or B)!
    # 1. Identity is the unique common fixed point of P_s and P_t (or unique point hit by iterates):
    common_fixed = [x for x in range(N) if P_s[x] == x and P_t[x] == x]
    # Note: if 2 in spokes, g_2 = 1 mod 2, so involutions satisfy P_s[x] == x, while P_t[x] == 0!
    assert common_fixed == [0], f"Unexpected common fixed points: {common_fixed}"

    # 2. Pure hub elements G_{p_hub} \ {0}: characterized by x != 0 and P_s[x] == 0!
    hub_elems = [x for x in range(1, N) if P_s[x] == 0]
    assert len(hub_elems) == nV - 1
    # Partition hub_elems into (p_hub - 1)-cycles of P_t -> exact V_hub!
    seen_hub = set()
    V_hub = {}  # element -> hub_vertex_id
    hub_subgroups = []
    for x in hub_elems:
        if x not in seen_hub:
            cyc = []
            cur = x
            while cur not in seen_hub:
                seen_hub.add(cur)
                cyc.append(cur)
                cur = P_t[cur]
            assert cur == x and len(cyc) == p_hub - 1
            vid = len(hub_subgroups)
            hub_subgroups.append(frozenset(cyc))
            for z in cyc:
                V_hub[z] = vid
    assert len(hub_subgroups) == (nV - 1) // (p_hub - 1)

    # 3. Pure spoke elements G_{p_i} \ {0}: characterized by x != 0 and P_t[x] == 0,
    #    separated across spokes by their EXACT P_s-cycle length (p_i - 1)!
    spoke_elems = [x for x in range(1, N) if P_t[x] == 0]
    seen_spoke = set()
    V_spoke = {p: {} for p in spokes}
    spoke_subgroups = {p: [] for p in spokes}
    len_to_prime = {p - 1: p for p in spokes}
    assert len(len_to_prime) == len(spokes), "Cycle lengths p_i - 1 must be distinct!"

    for x in spoke_elems:
        if x not in seen_spoke:
            cyc = []
            cur = x
            while cur not in seen_spoke:
                seen_spoke.add(cur)
                cyc.append(cur)
                cur = P_s[cur]
            assert cur == x and len(cyc) in len_to_prime
            p = len_to_prime[len(cyc)]
            vid = len(spoke_subgroups[p])
            spoke_subgroups[p].append(frozenset(cyc))
            for z in cyc:
                V_spoke[p][z] = vid

    # Helper for exact group multiplication in G = V \rtimes B:
    def mul_G(x: int, y: int) -> int:
        vx, bx = divmod(x, nB)
        vy, by = divmod(y, nB)
        M = B_mats[bx]
        v_x, v_y = vecs[vx], vecs[vy]
        nv = tuple((v_x[r] + sum(M[r][c] * v_y[c] for c in range(dim))) % p_hub for r in range(dim))
        return vec_idx[nv] * nB + B_mul[bx][by]

    # 4. Mixed elements (those with P_s[x] != 0 and P_t[x] != 0):
    #    Iterating P_s (p_i - 1) times gives the exact primary component x_i;
    #    iterating P_t (p_hub - 1) times gives the exact primary component x_hub (with x_i * x_hub == z)!
    def iterate_map(tbl: list[int], x: int, steps: int) -> int:
        cur = x
        for _ in range(steps):
            cur = tbl[cur]
        return cur

    recovered_edges = {p: set() for p in spokes}
    mixed_count = 0
    for z in range(1, N):
        if P_s[z] != 0 and P_t[z] != 0:
            mixed_count += 1
            x_hub = iterate_map(P_t, z, p_hub - 1)
            assert x_hub in V_hub
            y = P_s[z]
            p_found = next(p for p in spokes if y in V_spoke[p])
            x_i = iterate_map(P_s, z, p_found - 1)
            assert x_i in V_spoke[p_found]
            assert mul_G(x_i, x_hub) == z and mul_G(x_hub, x_i) == z, (
                f"Primary projection product mismatch at z={z}: x_i={x_i}, x_hub={x_hub}"
            )
            recovered_edges[p_found].add((V_spoke[p_found][x_i], V_hub[x_hub]))

    # Verify total element count matches flag-complex formula:
    # 1 + (nV - 1) + sum_p (p-1)|V_p| + sum_p (p-1)(p_hub-1)|E_{p, hub}| == N!
    formula_N = 1 + (nV - 1)
    for p in spokes:
        vp = len(spoke_subgroups[p])
        ep = len(recovered_edges[p])
        assert 0 < ep < vp * len(hub_subgroups), f"Edge set E_{{{p},{p_hub}}} in {name} is uniform (trivial)!"
        formula_N += (p - 1) * vp + (p - 1) * (p_hub - 1) * ep
    assert formula_N == N, f"Flag-complex element count mismatch: {formula_N} vs {N}"

    for p in spokes:
        true_edges = set()
        for id_p, sub_p in enumerate(spoke_subgroups[p]):
            gp = next(iter(sub_p))
            for id_h, sub_h in enumerate(hub_subgroups):
                gh = next(iter(sub_h))
                if mul_G(gp, gh) == mul_G(gh, gp):
                    true_edges.add((id_p, id_h))
        assert recovered_edges[p] == true_edges, f"Edge recovery mismatch for prime {p} in {name}!"

    print(
        f"[PASS] Theorem 3 star reconstruction verified on {name} (|G|={N}, primes={spokes + (p_hub,)}, "
        f"CRT pair {{s, t}} = {{{s}, {t}}}): non-uniform edges { {p: len(recovered_edges[p]) for p in spokes} } recovered 100%."
    )


def build_group_from_gens(dim: int, p_mod: int, gens: list[tuple[tuple[int, ...], ...]], max_order: int = 500):
    I_m = tuple(tuple(1 if r == c else 0 for c in range(dim)) for r in range(dim))

    def mmul(X, Y):
        return tuple(
            tuple(sum(X[r][c] * Y[c][col] for c in range(dim)) % p_mod for col in range(dim))
            for r in range(dim)
        )

    elems = [I_m]
    seen = {I_m: 0}
    idx = 0
    while idx < len(elems):
        cur = elems[idx]
        idx += 1
        for g in gens:
            nxt = mmul(cur, g)
            if nxt not in seen:
                assert len(elems) < max_order, f"Generated matrix group exceeded max_order={max_order}"
                seen[nxt] = len(elems)
                elems.append(nxt)
    mul = [[seen[mmul(a, b)] for b in elems] for a in elems]
    return elems, mul


def test_star_groups() -> None:
    # 1) F_5^3 \rtimes S_3 (order 750, exponent 30, natural 3D permutation representation of S_3 over F_5):
    #    transposition (0 1) fixes 2-plane {x0=x1}; 3-cycle (0 1 2) fixes diagonal line {x0=x1=x2}!
    g2_s3 = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
    g3_s3 = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    mats_s3, mul_s3 = build_group_from_gens(3, 5, [g2_s3, g3_s3])
    assert len(mats_s3) == 6
    verify_star_reconstruction_on_semidirect("F_5^3 : S_3", 5, 3, mats_s3, mul_s3, (2, 3))

    # 2) F_7^3 \rtimes A_4 (order 4,116, exponent 42, 3D tetrahedral irrep of A_4 in SO_3(F_7)):
    #    diag(-1, -1, 1) (order 2) and cyclic shift (0 -> 1 -> 2 -> 0) (order 3)
    g2_a4 = ((6, 0, 0), (0, 6, 0), (0, 0, 1))
    g3_a4 = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    mats_a4, mul_a4 = build_group_from_gens(3, 7, [g2_a4, g3_a4])
    assert len(mats_a4) == 12
    verify_star_reconstruction_on_semidirect("F_7^3 : A_4", 7, 3, mats_a4, mul_a4, (2, 3))

    # 3) F_{11}^3 \rtimes A_5 (order 79,860, exponent 330 = 2 * 3 * 5 * 11, NON-SOLVABLE icosahedral group!):
    #    phi = 8 mod 11 (8^2 - 8 - 1 = 55 === 0 mod 11), u = (1, 8, 7), A = 6 u u^T - I mod 11, B = cyclic shift
    u = (1, 8, 7)
    g2_a5 = tuple(tuple((6 * u[i] * u[j] - (1 if i == j else 0)) % 11 for j in range(3)) for i in range(3))
    g3_a5 = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    mats_a5, mul_a5 = build_group_from_gens(3, 11, [g2_a5, g3_a5])
    assert len(mats_a5) == 60
    s_a5, t_a5 = build_star_crt_pair((2, 3, 5), 11)
    assert (s_a5, t_a5) == (77, 90)
    verify_star_reconstruction_on_semidirect("F_11^3 : A_5", 11, 3, mats_a5, mul_a5, (2, 3, 5))


def test_conformal_vs_1wise_control() -> None:
    r"""
    Explicit 5,832-element exponent-6 finite-group pair G_conf, H_conf = F_3^6 \rtimes C_2^3:
      - H_conf = (F_3^2 \rtimes_{-I} C_2)^3: characters (e_1, e_1, e_2, e_2, e_3, e_3)
      - G_conf: characters (e_3, e_3, e_3, e_1+e_3, e_2+e_3, e_1+e_2+e_3)
    Verify directly on all 5,832 elements:
      1) Identical element-order spectra: {1: 1, 2: 999, 3: 728, 6: 4104} (conformal groups!).
      2) Distinct P_2 (x -> x^2) preimage-size multisets => G_conf not ~_5^{(1)} H_conf!
    """
    chars_G = ((0, 0, 1), (0, 0, 1), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1))
    chars_H = ((1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 0), (0, 0, 1), (0, 0, 1))

    vecs = list(itertools.product((0, 1, 2), repeat=6))
    vec_idx = {v: i for i, v in enumerate(vecs)}
    bs = list(itertools.product((0, 1), repeat=3))

    def analyze_5832(chars):
        orders = Counter()
        p2_fibers = Counter()
        for b in bs:
            signs = [1 if (ch[0]*b[0] + ch[1]*b[1] + ch[2]*b[2]) % 2 == 0 else 2 for ch in chars]
            for v in vecs:
                if b == (0, 0, 0):
                    o = 1 if v == (0, 0, 0, 0, 0, 0) else 3
                    sq = vec_idx[tuple((2 * vi) % 3 for vi in v)] * 8 + 0
                else:
                    # (v, b)^2 = (v + b.v, 0)
                    v_sq = tuple((v[i] + signs[i] * v[i]) % 3 for i in range(6))
                    o = 2 if v_sq == (0, 0, 0, 0, 0, 0) else 6
                    sq = vec_idx[v_sq] * 8 + 0
                orders[o] += 1
                p2_fibers[sq] += 1
        return dict(sorted(orders.items())), Counter(p2_fibers.values())

    ord_G, fib2_G = analyze_5832(chars_G)
    ord_H, fib2_H = analyze_5832(chars_H)
    assert ord_G == ord_H == {1: 1, 2: 999, 3: 728, 6: 4104}
    assert fib2_G != fib2_H
    print(
        f"[PASS] Conformal vs ~_5^(1) control verified on order 5,832 (exp 6): "
        f"identical order spectrum {ord_G}, distinct P_2 fiber distributions."
    )


if __name__ == "__main__":
    test_star_groups()
    test_conformal_vs_1wise_control()
    print("verify_3_star_and_controls.py: ALL CHECKS PASSED.")
