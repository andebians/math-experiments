> The report of the second-round referee as delivered on 9 December 2026, with local paths shortened. `stage/` is
> the package as staged before the corrections listed in `../../AUDIT.md`, section 3; see `README.md` in this
> directory.

SECOND-ROUND REFEREE REPORT: the note with separating pairs, including one of order 288 (stage/note.tex)

Line numbers are those of stage/note.tex. Statement numbers come from stage/note.pdf, which matches the .tex. All my programs and outputs are in audit/referee2/. I modified nothing else. I did not read review/round2_aborted/, to keep this review independent.

OVERALL
- No ERROR and no GAP found.
- (S1) and (S2) hold. I re-derived the written proofs. I also checked both by computation, on groups I built from the Section 3 definitions and on SmallGroup(288,610) and SmallGroup(288,621) from the GAP library.
- Theorem 1(d) is confirmed.
- Every change in changes.diff is correct and resolves the finding it answers.
- The additions are correct: Theorem 1(b) for every odd u, Proposition 24, and the new Section 9 text. The Section 9 sentences follow from the logs.
- Five MINOR points remain.

======================================================================
1. FINDINGS
======================================================================

ERROR: none.

GAP: none.

MINOR

MINOR-1. Line 539, Section 7, paragraph "Proofs": "The power formula (Lemma 10) is Grp.pow_eq."
- Lemma 10 is stated for n in Z.
- Grp.pow_eq (lean/PowerMaps/Family.lean) is stated for natural n only:
  `theorem pow_eq (x : Grp v m) (n : ℕ) : x ^ n = ⟨(Nc (neg₁ x.q) n : ℕ) * x.x1, (Nc (neg₂ x.q) n : ℕ) * x.x2, x.q ^ n⟩`.
- Integer exponents are handled separately by `Grp.zpow_eq_pow (hm : m ≠ 0) (x) (t : ℤ) : x ^ t = x ^ (t % ((4*m : ℕ) : ℤ)).toNat`.
- Nothing is wrong in the Lean code. The sentence equates a statement over Z with one over N.
- Fix: "Lemma 10 for n ≥ 0 is Grp.pow_eq; integer exponents are reduced to these by Grp.zpow_eq_pow (x^{4m} = 1)."

MINOR-2. Line 347, proof of Theorem 1(d): the cited script gap/family_a_ids.g does not exist in the package (there is no stage/gap/).
- The script is code/family_a_ids.g.
- I checked mechanically that every other path cited in note.tex exists.
- Fix: correct the path.

MINOR-3. Line 459, Remark 16: "... and for 49 further semidirect products with non-cyclic A".
- Referee A's report (audit/refereeA/REPORT.md) says "49 valid jobs, 292 bijections verified, 0 failures"; the runs are in out_thmC_direct.txt and out_thmC_direct2.txt.
- Each of the 49 jobs is a pair (A, C_b), run with one action of C_b for each conjugacy class in Aut(A). That is 1 to 160 actions per pair, several hundred semidirect products in total, and 292 bijections were checked.
- So "49 semidirect products" misdescribes and undercounts the evidence. The number 49 also appears one sentence earlier with a different meaning.
- Fix: "for 49 further pairs (A, C_b) with A non-cyclic, each with one action for every conjugacy class (292 bijections between groups with equal order multisets, no failure)".

MINOR-4. Line 109, table "What is verified, and how", row Theorem 1(a),(b): "Brute-force check of (b) for B = Z/m, m ∈ {3,5,7,9,15}, and B = C_3^2".
- code/family_a_b.py runs two values: u = exp B, and the smallest multiple of exp B that is ≡ 1 mod 4 (see logs/family_a_b.log).
- For m = 5 and m = 9 these two values coincide (u = m).
- So the case added in this revision, u ≡ 3·exp B (mod 4·exp B) (for example u = 15 for m = 5, u = 27 for m = 9), is checked by the package only for m ∈ {3, 7, 15} and for C_3^2.
- The statement does hold in those cases. My runs give the expected invariants for u = ±15 with m = 5, and for u = 27 and u = −9 with m = 9.
- Fix: add u = 3·exp B to family_a_b.py and regenerate the log, or state which u were run.

MINOR-5. Package files, not the note.
- (a) AUDIT.md line 80 still contains the literal placeholder "ROUND2_RESULT".
- (b) README.md line 14 already reports the result of all three referee instances ("They found no error in a statement; ..."), although this round was not finished. It must be made to agree with this report.
- (c) README.md line 14 says exhaustive computations confirm item 1 "for B = C_3 × C_3". The package's own program checks only (b) and the exponent for C_3 × C_3 (family_a_b.py). Part (a) for C_3 × C_3 rests on referee A's fam1.py in audit/refereeA (and on my run). Say so, or cite it.
- (d) changes.diff is out of date in one place. Its line 161 reads "k=5: p=3, n ≤ 13", while stage/note.tex line 628 (and note.pdf) reads n ≤ 14. The value n ≤ 14 is the one supported by logs/elab_orbits_3_5_14.log (47,882 orbits at n = 14, 0 collisions).

Optional wording, not findings.
- Line 364, "The groups depend on the choice of ζ": up to isomorphism, S_β does not depend on ζ at all. The automorphism for ζ^j is τ^j, so the subgroup <τ> of Aut(P_β) is the same. The sentence is correct, just cautious.
- Line 630, "determine the group up to isomorphism": this is meant within the groups F_p^n ⋊ C_2^k with the same p, n, k, as the following sentence says.

======================================================================
2. THE PAIR OF ORDER 288 (B = C_3)
======================================================================

(S1) Γ_t(G_B) ≅ Γ_t(H_B) FOR ALL t IN Z: CONFIRMED

Why the exponents I checked cover all of Z
- In both groups x^12 = 1 for every x: the exponent 4·exp B = 12 was checked by computing all 12th powers.
- Hence x^t = x^(t mod 12) for every integer t, including t < 0 and t = 0. So Γ_t and Γ_(t mod 12) are the same digraph, and t = 0, ..., 11 are all the cases. Γ_0 is the constant map to 1.
- I also checked x^t = x^(t mod 12) directly for all x: for −24 ≤ t < 0 in Python, and for −36 ≤ t ≤ 36 with GAP's own arithmetic on the library groups.
- Independently, the written proof splits t into three cases (t odd; t ≡ 0 mod 4; t ≡ 2 mod 4). These cases cover all of Z, and the proof uses Lemma 10, which holds for all n in Z.
- I checked the three cases by hand. I also built the three bijections of the proof; each commutes with x ↦ x^t for every t mod 12.

Method
- Exact canonical form of each functional graph Γ_t:
  - each in-tree gets an AHU code, with one dictionary shared by both graphs;
  - each cycle is encoded as the least rotation of its sequence of tree codes;
  - the graph is the multiset of its cycle codes.
- Independently of the canonical form, an explicit isomorphism φ is constructed and verified: φ is bijective and φ(x^t) = φ(x)^t for all 288 elements x.

Groups
- (i) My own implementation of Section 3 (model.py):
  - K0 = Z/4 × (Z/2)^2;
  - τ_G from τcτ = ck1, τk1τ = k1, τk2τ = k2c^2;
  - τ_H from τcτ = c, τk1τ = k1, τk2τ = k2k1;
  - Q = K0 ⋊ <τ>, acting on A = B × B by ((−1)^i, (−1)^(i+e));
  - group axioms checked in full.
- (ii) SmallGroup(288,610) and SmallGroup(288,621), exported from GAP as multiplication tables.
  - Associativity was checked on all 288^3 triples, and the table powers equal GAP's powers.
  - The 12 isomorphisms found were re-verified inside GAP with GAP's own multiplication.

Commands and outputs (run in audit/referee2/)
- `python3 check_model.py 3 > out_check_model_3.txt`
  - "G_B: x^12 = 1 for all x: True; max element order 12; exponent 12; x^t = x^(t mod 12) for all x and -24 <= t < 0: True" (same for H_B)
  - "order statistics equal: True [(1, 1), (2, 19), (3, 8), (4, 108), (6, 80), (12, 72)]"
  - "t = 0 .. 11: canonical forms equal True; explicit isomorphism found and verified True". The numbers of components are 1, 288, 5, 74, 9, 208, 1, 198, 5, 128, 9, 154.
  - "Theorem 1(a) for all t mod 12 (hence all t in Z): True"
  - "bijections of the proof of Theorem 1(a) valid for all t mod 12 : True"
- `gap -q -A -b export_lib.g` then `python3 check_lib.py > out_check_lib.txt`
  - "SmallGroup(288,610): table is a group (full associativity) True; table powers = GAP powers for t = 0..11: True; x^12 = 1 for all x: True" (same for 621)
  - "(S1) on the library groups, t = 0..11: True"
- `gap -q -A -b verify_lib_bij.g > out_verify_lib_bij.txt`
  - "t = 0..11: bijective true, f(x^t) = f(x)^t for all x: true"
  - "x^t = x^(t mod 12) for all x in both groups and -36 <= t <= 36: true"
  - "RESULT: true"
- The same checks pass for B = Z/5 (order 800, all t mod 20) and B = C_3 × C_3 (order 2592, all t mod 12), via `python3 check_model.py 5` and `python3 check_model.py 3 3`.

(S2) NO BIJECTION COMMUTES WITH BOTH x ↦ x^2 AND x ↦ x^3: CONFIRMED

Why the argument covers every bijection
- The written proof (Section 3, "Proof of Theorem 1(b)", with u = 3) uses only Lemma 7(i) for T = {2, u}.
- Lemma 7(i): a bijection f with f(x^t) = f(x)^t maps {x : x^t = w} bijectively onto {y : y^t = f(w)}. This holds for any bijection. It does not need f(1) = 1, preservation of orders, or a homomorphism.
- So r(f(w)) = r(w), where r(w) = #{x : x^2 = w}.
- w0 is characterised intrinsically as the unique element with r = 8m^2 + 4m = 84. Therefore f(w0) = w0, the corresponding element of H_B.
- S = {w : w^u = w0, r(w) = 4m} is defined by the two maps and r, so f(S_G) = S_H.
- r(f(w)^2) = r(f(w^2)) = r(w^2).
- The multisets {r(w^2) : w ∈ S} are {20, 20} in G_B and {8, 8} in H_B. Contradiction.
- I re-derived each step, including: q^u = q^(±1) = z0 forces q = z0, and (b; z0)^u = (ub; z0) = w0 because z0 is in K, of type (+,+), and exp B divides u.
- Negative u is also covered, because Lemma 10 holds for all n in Z.

Isomorphism-invariant computation
- Joint colour refinement of the structure (X; x ↦ x^2, x ↦ x^3) on the disjoint union G_B ⊔ H_B, with colour names shared by both groups.
  - Start with one colour for all elements.
  - In each round, the new colour of x is the tuple (old colour of x, old colour of x^2, old colour of x^3, sorted old colours of the square roots of x, sorted old colours of the cube roots of x).
  - Iterate until the number of colours stops growing.
- Result: stable after 7 rounds with 52 colours, and the colour histograms of G_B and H_B differ.
- Why this is conclusive:
  - Let f: G_B → H_B be any bijection with f(x^2) = f(x)^2 and f(x^3) = f(x)^3.
  - By Lemma 7(i), f maps x^2, x^3 and the sets of square roots and cube roots of x onto those of f(x).
  - By induction on the rounds, colour(f(x)) = colour(x) for every x, so the two histograms would have to be equal.
  - They differ, so no such f exists.
  - Every element is coloured (no sampling), and nothing about f is used beyond bijectivity and the two commutation rules.

Commands and outputs
- `check_model.py 3`, on my model of Section 3:
  - "G_B: formula (1) holds: True; table of r holds: True; max r = 84 (8m^2+4m = 84) attained 1 time(s)" at w0 = (0; c^2); same for H_B.
  - "u = 3: S_G: 2 elements, r(w^2) multiset [(20, 2)]; S_H: 2 elements, r(w^2) multiset [(8, 2)]; different: True". The same holds for u = −9, −3, 9, 15, 21.
  - "colour refinement of (G; x^2, x^3) on G_B and H_B jointly: 52 colours after 7 rounds; histograms equal: False". The same for (x^2, x^9).
  - Remark 11 invariant: Φ = 24 for G_B and 0 for H_B; in both groups, 19 involutions commute with (1,0;1).
- `check_lib.py`, on the library groups:
  - "colour refinement of (x^2, x^3): 52 colours, 7 rounds; histograms equal: False".
  - SmallGroup(288,610): r_max = 84 at 1 element; |S| = 2; multiset of r(w^2) over S is [(20, 2)]; Φ = 24.
  - SmallGroup(288,621): the same, except the multiset is [(8, 2)]; Φ = 0.
- `export_lib.g`, with the invariant computed entirely inside GAP, for u = 3, 9, −3:
  - SmallGroup(288,610): rmax 84, nrmax 1, ord w0 2, w0 central, |S| 2, R = [[20,2]].
  - SmallGroup(288,621): identical except R = [[8,2]].
- Further cases: B = Z/5 (u = ±5, ±15, 25, 35), C_3 × C_3 (u = ±3, ±9, 15, 21) and Z/9 (u = ±9, ±27; `python3 check_b_only.py 9 > out_check_b_only_9.txt`). In every case the invariants differ and colour refinement of (x^2, x^u) separates the groups.

THEOREM 1(d): CONFIRMED
- `check_model.py 3` writes perm_3.g, the regular representation of my model. `gap -q -A -b ident.g > out_ident.txt` gives:
  - "IdGroup(G) = [ 288, 610 ], IdGroup(H) = [ 288, 621 ]";
  - Q_G = [32,30] and Q_H = [32,25] (the latter is C4 × D8);
  - explicit isomorphisms to SmallGroup(288,610) and SmallGroup(288,621) found;
  - "G isomorphic to H: false".
- A second, GAP-native construction gives the same identifiers [288,610] and [288,621], with exponents 12 and 12. It builds Q as a SemidirectProduct of K0 by τ, with the action on C3×C3 through s1 and s2. Each automorphism and homomorphism used was checked.

LEMMAS 7, 9, 10: CORRECT
- Lemma 7: proof checked. Part (i) needs only bijectivity; part (ii) needs T = Z.
- Lemma 9:
  - The proof was checked by hand: (kτ)^2 = k·τ(k), and the formulas for τ_G(k) and τ_H(k).
  - Computed in both Q:
    - K = <c^2, k1, k2> is elementary abelian;
    - every square lies in Z, and q^4 = 1;
    - each type has 8 elements;
    - the ρ-table is exactly as printed.
- Lemma 10:
  - The proof was checked, including negative n (ν_(−1)(s) = −s, and ν_n·ν_(−1) = ν_(−n)).
  - Verified for all x and −30 ≤ n ≤ 30, in both groups, for B = Z/3, Z/5 and C_3 × C_3.
- Formula (1) and the r-table: verified for every element, for the same three B.

======================================================================
3. VERDICT TABLE FOR CHANGED AND ADDED STATEMENTS
======================================================================
Each row: lines of stage/note.tex | statement | AUDIT finding answered | verdict.

- L28, abstract item (1) | M11 | Correct: this is Theorem 1(b) with u = exp B, which is odd. Resolves M11.
- L31, abstract item (4) | M6 | Correct. "Computer-assisted" is now stated. Resolves M6.
- L32, abstract item (5) | M1 | Correct. It matches PowerMaps.main (for odd m ≥ 3: Rel₅ ∧ ¬Rel₂), and the two-maps statement (b) is correctly said to be not formalised. Resolves M1.
- L57, Theorem 1(b) | M11 | Correct. Proof re-derived; computations as in Section 2 above. Resolves M11.
- L100, sentence after Proposition 6 (Section 1.2) | M7 | Correct and consistent with Lemma 8(ii),(iii). Resolves M7.
- L109, table row for Theorem 1 | M1, M4, M11 | Correct, apart from the coverage of u described in MINOR-4.
- L112, table row for Theorem 4 | M2 | Correct. "Mainly the referee's runs" is accurate: the certificate cross-check adds only three pairs with non-cyclic A (orders 100, 147, 200). Resolves M2.
- L113, table row for Theorem 5 | M5 | Correct. Resolves M5.
- L133, relation of Lemma 19 to the source paper | M9, F, G | Correct. Checked against the local TeX source of arXiv:2609.20516 (src/eprint/paper-FQRR-final.tex):
  - Lemma 4.1: ∼5 implies isomorphic Γ_p on the p-elements;
  - Lemma 4.3: isomorphism without bad pairs;
  - Corollary 4.4: isomorphic digraphs of cyclic p-subgroups.
  All are stated without nilpotency, and "essentially" is fair. Resolves M9.
- L134, Proposition 20 vs. Theorem 1.8 of the source paper | M9 | Correct. Theorem 1.8 is stated for the class of nilpotent groups; for an arbitrary second group H, Lemmas 17 and 18 are needed to see that H is nilpotent. Resolves M9.
- L240 and L250, exponent 4·exp B | G1 | Correct.
  - x^(4·exp B) = 1 by Lemma 10 and q^4 = 1.
  - (a1, 0; q), with a1 of order exp B and q of type (+,−) with q^2 ≠ 1, has order lcm(exp B, 4) = 4·exp B. There are 4 such q in each Q (Lemma 9).
  - Computed exponents: 12, 20, 36, 12 for B = Z/3, Z/5, Z/9, C_3^2.
  Resolves G1.
- L274 and L277, proof of Theorem 1(b) | M11 | Correct; every step re-derived. Valid for negative u.
- L284, Remark 11 | M11 | Correct: u = 3; Φ = 24 vs. 0; 84 = r(w0); 19 = 7 + 4m. "As for the pair of [Tru]" matches §5 of the order-4374 note (src/trureturing_separation.md).
- L364, choice of ζ and δ | G2 | Correct, though cautious (see "Optional wording" in Section 1).
- L365, the case r = 3, q = 2 is the pair of order 4374 | G2 | Correct. In F_3 the only non-square and the only element of order 2 are both −1. Then β0 = B0, β1 = (v1w1 − v2w2, v1w2 + v2w1) = B1, τ = τ_i, and the products agree with (1.2) and (1.3) of [Tru]. Resolves G2.
- L367, the proofs follow [Tru] step by step | M3 | Fair. [Tru] §§3–5 use centralisers of involutions, the sets N(t) = C_i(t), and class sizes 9 and 27 via the right kernels K_i. The note's sizes (q−1)r^2 and (q−1)r^3 give 9 and 27 for q = 2, r = 3. Resolves M3.
- L381, proof of Proposition 13 | M8 | Correct. The element 1 is a fixed point, while the other cycles have length ord(t mod p), so n(1) must be recorded separately. Resolves M8.
- L388, proof of Proposition 13 | M8 | Correct: n(1) = (q−1)r^5 is the number of elements of order q.
- L400, "Proposition 14 does not use admissibility" | M10 | Correct. The facts used all hold for every bilinear β:
  - C_P(τ^k) = V;
  - the elements of order q are conjugate to powers of τ (Schur–Zassenhaus);
  - N(y) = C_P(y);
  - |N_P(V) : V| = r^2·|R_β|.
  Resolves M10.
- L453, proof of Theorem 4(iv) | G3 | Correct; the gap is closed.
  - In a group where every element has prime power order, every element is either a p-element or a p'-element.
  - p divides |G|, so the component of the p-elements has more than one vertex, while the non-trivial p'-elements are loops.
  - Lemma 19 then applies to the restriction.
- L457–459, Remark 16 | M2 | Correct, except the wording in MINOR-3.
  - 931 classes, 935 types, and the four exceptional orders (260, 273, 340, 399) as in logs/zgroups_isotypes.log.
  - A is non-cyclic at orders 100, 147 and 200 (C5^2, C7^2, C5^2) and cyclic at 260 and 273: confirmed by `gap -q -A -b classA_cyclic.g > out_classA_cyclic.txt`.
  - The 17 skipped orders are 6 + 11, as in referee A's report.
- L475 and L493, "cf." in the headings of Lemma 19 and Proposition 20 | M9 | Appropriate.
- L520, second check "separately written ... (by the same AI system)" | M5 | Correct.
- L524–550, Section 7 (Lean) | M13, M1 | Correct, apart from MINOR-1. I did not build the package; the description matches what I read:
  - the statements in PowerMaps/Main.lean;
  - the copied declarations in Defs.lean, which are identical in code to the local upstream copy src/formal-papers/Defs.lean (whose SHA-256 matches the build log);
  - the Q32 coordinates and the formulas for τ_G and τ_H;
  - the statement list of Presentation.lean (generators, relations, normal form, action by signs);
  - 33 uses of decide +kernel outside comments, and no native_decide;
  - 31 of 31 audited statements use only standard axioms; leanchecker OK;
  - 319,712 cross-check lines with 0 mismatches.
  The phrase "one bijection for n ≢ 2 mod 4" agrees with Cases 1 and 2 of Section 3 and with RelFive.lean.
- L592, Proposition 23(ii) | M14 | Correct.
  - The involutions commuting with all of A are exactly [h,0,0] with h in N∖1, and f2 must preserve this set, so |N| = |N'|.
  - The cosets argument and St'(f_p(c)) = β(St(c)) check out.
  Resolves M14.
- L594–596, setup before Proposition 24 (new) | Correct. F_p[B] is split semisimple for odd p, so the module A is determined by the multiplicity function m.
- L597–619, Proposition 24 and its proof (new) | Correct; see Section 4 below.
- L620–621, consequence and coding-theory formulation (new) | Correct. The codeword of b is (χ_j(b))_j, of weight n − d(b); r(c) is the sum of p^weight over the b ≠ 1 whose codewords vanish on the support of c.
- L623, "for k ≤ 2 the d-multiset determines the action" | Correct.
  - For k = 2: m(1) = (Σ_(b≠1) d(b) − n)/2, and {d(b) : b ≠ 1} = {m(1) + m(χ_i)}.
  - GL(2,2) ≅ S3 permutes the three non-trivial characters arbitrarily.
- L624–631, Section 9 ranges and conclusions (new or corrected) | They follow from the logs (Section 4). The staged value n ≤ 14 for k = 5, p = 3 is the correct one.
- L630–631, comparison with the earlier program elab_search | Correct. The class counts in elab_search_v2.log (2655, 1172, 1172, 239, 122, 122) equal the summed orbit counts of the elab_orbits logs over the same ranges.
- L641, Question 26 | M6 | Correct, and the statuses are now separated. "[FQRR, Section 2]" is right: the theorem on direct products, and its weak converse for coprime orders, give the orders nk. Resolves M6.
- L647, novelty list | M3 | Consistent with the rest of the note. Novelty itself cannot be checked offline.

No change introduces a new error or an overstatement. MINOR-3 and MINOR-4 are imprecise descriptions of checks, not overstatements of results.

======================================================================
4. PROPOSITION 24 AND SECTION 9 (task 3)
======================================================================

Proposition 24 (L597–619): CORRECT. Steps checked:

(c) ⇒ (a)
- The twisted module A^γ has multiplicity m(χ∘γ^(−1)) at χ. With γ = α^(−1) this is m', so A' ≅ A^γ.
- (a, b) ↦ (a, γ(b)) is an isomorphism from A^γ ⋊ B onto A ⋊ B.

(a) ⇒ (b): clear.

(b) ⇒ (c)
- St(c) ∪ 1 is the annihilator in B of the span of supp(c), where supp(c) is a set of characters.
- Hence St(c) = B∖1 exactly for c in C_A(B), which gives m(1) = m'(1).
- St(c) = K_χ exactly when supp(c) ⊆ {1, χ} and χ ∈ supp(c). So N(K_χ) = p^m(1)·(p^m(χ) − 1).
- β(K_χ) ∪ 1 is the stabiliser of an element of A', of order 2^(k−1), hence equal to ker χ' for a unique non-trivial χ'.
- The formula for N' forces χ' ∈ X' and m'(χ') = m(χ). Applying the same to β^(−1) shows that φ is a bijection.
- Because β is a bijection, |∩_(χ∈Y) K_χ| = |B|/|<Y>| − 1 is preserved, so |<Y>| = |<φ(Y)>| for every Y ⊆ X. In other words, φ is an isomorphism of the binary matroids on X and X'.
- Circuit argument:
  - Take χ in X∖Y0 and let Y1 be its unique representation in Y0; then |Y1| ≥ 2.
  - Y1 ∪ {χ} is a circuit: a dependent proper subset containing χ and missing some η0 would put χ in <Y1∖{η0}>, contradicting uniqueness.
  - φ preserves dependence and independence, so the image is again a circuit.
  - Over F_2 the only relation among the elements of a circuit is that their product is 1. Hence φ(χ) = Π φ(η) = g(χ).
- Passage from φ to γ:
  - g: <X> → <X'> extends to an automorphism of the character group, since the two subspaces have equal dimension.
  - Every automorphism of Hom(B, ±1) has the form χ ↦ χ∘γ for some γ in Aut(B).
  - Then m'(χ∘γ) = m(χ) for all χ: for χ in X by construction, for χ = 1 as shown, and for other χ both sides are 0, because g maps X ∪ {1} onto X' ∪ {1}.
  - So α = γ^(−1) satisfies (c).
- The edge case X = ∅ is fine.

Computational confirmation of (a) ⇔ (c)
- `python3 gap_iso_test.py p k n` (outputs out_gap_iso_{a,b,c}.txt).
- For all multiplicity functions with (p,k,n) in {(3,2,3), (3,2,4), (3,3,2), (3,3,3), (3,3,4), (3,4,2), (3,4,3), (3,5,2), (5,3,2)}, the partition into GL(k,2)-orbits equals the partition into isomorphism types by IdGroup. Example: "p=3 k=4 n=3: 816 functions, 8 GL(4,2)-orbits, 8 isomorphism types (IdGroup); partitions equal: True".
- Orbits are computed by union-find over the transvections; see glorbits.py.

code/elab_orbits.py: one representative per orbit, and exactly the invariants of Proposition 23(i)

Generation
- The candidates of weight n+1 are the representatives of weight n with one value (including m(0)) increased by 1.
- If the weight-n representatives meet every orbit, so do the candidates: if m' = m + δ_χ and m = rep∘g, then m' is in the orbit of rep + δ_g(χ).

Deduplication
- Candidates are compared only within the same (I5, key2) bucket.
- I5 is a ∼5-invariant, and key2 (colour refinement of the weighted family of the sets St(c)) is invariant under every β of Proposition 23(ii). So equivalent candidates always land in the same bucket.
- `equivalent` is an exact individualisation–refinement search for β with N(T) = N'(β(T)). It is sound, and a positive answer is verified on the β found.
- So the representatives are one per class of the relation in Proposition 23(ii), that is, one per ∼2-class.

Exactly one per orbit
- GL-equivalent functions are ∼2-equivalent, so (number of representatives) ≤ (number of orbits), with equality only if every ∼2-class is a single orbit.
- `gap -q -A -b glcycles.g` (all conjugacy classes of GL(k,2), k ≤ 6, with their cycle types) and `python3 burnside.py > out_burnside.txt`: in all 11 logs the orbit count equals the Burnside count at every level, the number of ∼5 classes equals the number of orbits, and there are 0 collisions. Output ends "ALL AGREE: True". The totals are 9215, 87272, 329724, 81928, 3422, 9215, 28652, 63062, 14384, 28652 and 19690.
- Therefore the representatives are exactly one per orbit. As a by-product, Proposition 24 (b) ⇒ (c) is confirmed computationally in all logged ranges.

The invariant I5
- I5 = (n, the sorted d(b) for b ≠ 1, the multiset of r(c)), where:
  - d(b) = m(0) + Σ over χ ≠ 0 with χ(b) = 1 of m(χ);
  - the number of c whose support spans W is obtained by Möbius inversion over the subspace lattice from p^(Σ_(χ∈W) m(χ));
  - r(c) = Σ over b in W^⊥∖1 of p^(n − d(b)).
- This is exactly the data of Proposition 23(i); d(1) = n is implied by n.

Brute-force confirmation
- `python3 test_elab.py p k nmax` (outputs out_test_elab_{a,b}.txt) for (p,k,nmax) = (3,2,6), (3,3,4), (3,4,3), (3,5,2), (5,2,2), (5,3,2), (7,3,2): "RESULT: True" in every run.
- In each run, for every function m: the package's I5 equals (n, d, r) computed by brute force on the actual group G(m); and the partition by exact canonical forms of all Γ_t (that is, by ∼5) equals both the partition by I5 and the partition into GL-orbits.

Logs
- All 11 logs are complete: every level is present and each ends with its total line.
- My re-runs of the package program for (3,4,12), (3,5,9), (5,3,14) and (3,6,7) reproduce the logged lines (out_rerun_elab_*.txt).

Conclusion
- "No two orbits with the same two multisets were found for ..." is exactly what the logs show.
- "In these ranges the two multisets therefore determine the group up to isomorphism" then follows from Proposition 23(i) and Proposition 24, within the groups F_p^n ⋊ C_2^k with fixed p, n, k.

======================================================================
5. WHAT I DID NOT CHECK
======================================================================
- Lean: I did not build or replay the package. I read the statements and the logs (forbidden-construct scan, axioms, leanchecker, cross-check) and compared the copied definitions with the local upstream copy, src/formal-papers/Defs.lean.
- External sources: no network. I used only the local copies of the source paper's TeX source and of the order-4374 note.
  - Not read: [TruLean] and its final statement; [TruIssue]; the pull request mentioned in Question 25; the DeepMind repository beyond Defs.lean; [Lar], [QR], [FR], [MS], [Rob].
  - The novelty claims (L647) cannot be checked offline.
- Theorem 2 (Section 4): only the changed sentences and proof steps were checked, by hand. I did no computation on the second family.
- Not re-examined beyond the changed sentences, and not re-run:
  - Theorem 4(i)–(iii) and Lemmas 17–19 (I only read the logs);
  - Proposition 20;
  - Theorem 5 and its certificate, and Section 6 generally;
  - zgroups_check, zgroups_isotypes, classA_crosscheck;
  - referee A's runs.
- Theorem 1(c), Lemma 8 and Proposition 6: unchanged; read but not re-verified in depth. Proposition 6 is used in Proposition 23(ii).
- Not checked at all: Section 8 (the list of pairs up to order 500), Remark 21, the content of Questions 22 and 25, and the one-sided search agroup_search.py (L632–633).
- Section 9: the large searches were not repeated, only four smaller re-runs. The brute-force tests of Proposition 23(i) and the IdGroup tests of Proposition 24 cover only small cases (group order at most 2916).
- I did not compile the LaTeX. Statement numbers were taken from stage/note.pdf via pdftotext.
- I did not check package files beyond those cited above (index.html only by grep; SHA256SUMS not at all).

MY FILES (audit/referee2/)
- Helper modules: model.py, fg.py, glorbits.py.
- Section 3 model: check_model.py → out_check_model_{3,5,3x3}.txt and perm_*.g.
- Identification: ident.g → out_ident.txt.
- Library groups: export_lib.g → lib_288_*.txt and out_export_lib.txt; check_lib.py → out_check_lib.txt and lib_bij.g; verify_lib_bij.g → out_verify_lib_bij.txt.
- Theorem 1(b) for B = Z/9: check_b_only.py → out_check_b_only_9.txt.
- Burnside counts: glcycles.g → glcycles.txt and out_glcycles.txt; burnside.py → out_burnside.txt.
- Re-runs of the package search: out_rerun_elab_*.txt.
- Brute-force tests: test_elab.py → out_test_elab_{a,b}.txt.
- IdGroup tests: gap_iso_test.py (with gap_iso_*.g) → out_gap_iso_{a,b,c}.txt.
- Remark 16: classA_cyclic.g → out_classA_cyclic.txt.
- Statement numbers: note_stage.txt (pdftotext of stage/note.pdf).
- Every run took under a minute, except check_model.py 3 3 (a few minutes). Peak memory was below 200 MB, with at most two processes at a time.
