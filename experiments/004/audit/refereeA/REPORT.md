# Referee report A: `note/note.tex` (Revision 2), Sections 2–6

## Read this first

1. **The note changed while I was reviewing it.** I first read it at about 00:47 (533 lines). The file was modified at 01:05:07 and now has 597 lines (md5 `e9b0d783bf40febe7d9a4db5ff1bde26`). I re-read the 01:05 version completely and re-checked every finding against it. Line numbers below refer to the 01:05 version. Section B lists findings on the 00:47 text that are already repaired.
2. **`REPORT.md` was not written.** My Write call for `audit/refereeA/REPORT.md` was refused by the harness ("Subagents should return findings as text, not write report files"), and I did not work around it. This message is the complete report; save it yourself if you want the file. All programs and outputs are in `audit/refereeA/`.

Statement numbers are those of the compiled note: Theorems 1–5, Proposition 6, Lemmas 7–10, Propositions 13–14, Lemmas 17–19, Proposition 20. Theorem 4 is the one the brief calls "Theorem 3". The 01:05 version adds Remark 21 and Proposition 23.

**Summary.** I found no error in any statement of Sections 2–6. I reconstructed every proof by hand and tested every theorem with programs written from scratch; all computations agree with the note. I could not find a counterexample to Theorem 4(i) in 532 verified pairs, most with non-cyclic A. What remains is three one-line omissions and a list of wording points, three of which are overstatements (M1–M3).

## A. Findings by severity (01:05 version)

### ERROR
None.

### GAP (unjustified one-liners; no statement is affected)

- **G1. Section 3.2, line 240:** "Both groups have order 32m² and exponent 4 exp B" is stated before Lemma 10 and never proved. Fix: x^(4 exp B) = 1 by Lemma 10, and (a_1,0;q) with q of type (+,−) of order 4 and ord a_1 = exp B has order 4 exp B. Confirmed numerically for 10 groups B.
- **G2. Theorem 2, line 68:** "For r=3, q=2 they are the two groups of order 4374 of [Tru]" has no argument anywhere. It is true: in the local copy `src/trureturing_separation.md` the maps are β_0 and β_1 with δ = −1, and τ = (v,−w,−z). Add that sentence, and say the theorem holds for every choice of δ and ζ.
- **G3. Theorem 4(iv), lines 447–448:** "so the trees T_p(G) and T_p(H) are isomorphic, and Lemma 19 applies" skips one sentence. A graph isomorphism maps the component of 1 onto the component of 1 because it is the only component with more than one vertex, and x^t = x^p there; that gives the ψ of Lemma 19. Also say "the common exponent".

### MINOR

- **M1 (overstatement). Abstract (5), line 32, and table row 1, line 109.** Both say Lean checks statement (1), respectively "Theorem 1(a),(b)". The Lean theorem `PowerMaps.main` states `Rel₅ (G m) (H m) ∧ ¬ Rel₂ (G m) (H m)`, that is (a) and only the corollary G_B ≁_2 H_B. The prepared `note/lean_section.tex` itself lists "the stronger statement (b) about two exponents" under "Not formalised". Fix: write "(a) and G_B ≁_2 H_B".
- **M2 (evidence described too generously). Remark 16, line 451, and table row "Theorem 4", line 112.** The 931 classes contain only 935 isomorphism types. Exactly four classes contain two non-isomorphic groups (orders 260, 273, 340, 399), so nearly all of the "1976 bijections" join isomorphic groups. The "metacyclic presentations" are the groups with cyclic A only; for non-cyclic A the note's own evidence is three pairs (orders 100, 147, 200). State this. My runs in section D add the missing evidence.
- **M3 (attribution of method). Section 4 and Section 10, line 578.** The proofs of Propositions 13 and 14 follow [Tru] step by step: centralisers of the order-q elements, the sets N(t) = {x² : x³ = t}, class sizes 9 against 27 through the right kernel. Section 4 never says so. Write "generalisation of the example and of its proof".
- **M4. Table row 1 is labelled "B = Z/m".** The hand proof covers every abelian B of odd order, but no machine check in the note covers a non-cyclic B. Mine do (section D).
- **M5. Line 513 and table line 113:** "a second GAP script written independently" and "second independent check" were written by the same author system. Say "separately written".
- **M6. Abstract (4), line 31:** "it now rests on short proofs given here and on a certificate" omits the dependence on GAP and the SmallGroups library. That dependence is stated properly at line 93 and in the theorem header. Add "computer-assisted" to the abstract. Question 25 ("Known: 288 is the smallest…") mixes proved, computer-assisted and revision-1 statements.
- **M7. Line 100:** "Γ_t only records … the isomorphism type of the tree" is not accurate. It also records the cycle lengths and which trees share a cycle.
- **M8. Proposition 13, line 377:** "Hence Γ_t is determined by the multiset {n(u): u∈P}". Strictly it is determined by n(1) and the multiset over u ≠ 1. This is harmless because n(1) = (q−1)r⁵ for every β; add half a sentence.
- **M9. Citation precision.**
  - Proposition 20 carries the header "[FQRR, Theorem 1.8]". That theorem is stated for the class of nilpotent groups; the form with arbitrary H also needs Lemmas 17–18, as the note's proof and line 124 say.
  - Lemma 19 "is contained in [FQRR, Lemma 4.3 and Corollary 4.4]". Corollary 4.4 concludes an isomorphism of the digraphs of cyclic p-subgroups; the passage to a bijection of p-elements is the step ∼_3 ⇒ ∼_2. "Equivalent to" is more accurate.
  - I verified in the source tex that FQRR Theorems 1.7, 1.8, Proposition 2.12, Lemmas 4.1, 4.3, Corollary 4.4 and Problems 6.1–6.4 exist and say what the note says.
- **M10. Proposition 14** holds for arbitrary bilinear β; admissibility is not used. Worth saying.
- **M11 (optional strengthening). Theorem 1(b).** The hypothesis u ≡ 1 (mod 4) can be weakened to "u odd". At line 276, q^u = q^(±1), and q^(−1) = z_0 if and only if q = z_0; the rest is unchanged. So u = exp B works, which for B = C_3 is "squares and cubes" as in [Tru]. This agrees with Remark 21 and with my colour refinement for C_3 and C_3×C_3.
- **M12. Notation.** [h,u,c] stands next to the commutator [A,h] in Section 5. The letters r, N, n, β, K, Z, q, b, u, e each carry two to four meanings across Sections 3, 4, 5 and 9.
- **M13. Section 7** is still the literal placeholder `LEANSECTION` (line 517), although the abstract, the table and Section 10 refer to it.
- **M14. Proposition 23 (new, Section 9; outside my brief, read once by hand, not tested).** Both parts are correct as far as I can see. At line 559, "Comparing the 2-parts and p-parts of these numbers shows |N|=|N′|" needs a case analysis as written. Shorter: the involutions centralising all of A are mapped onto those centralising all of A′, so |N|−1 = |N′|−1.

## B. Findings on the 00:47 text already repaired in the 01:05 text

I re-checked the new wording of each; all are now correct.

- **Lemma 19 (tree lemma):** the induction hypothesis was incomplete (order-preserving bijection on elements of order ≤ p^k; bijection D ↦ D′). The new proof at lines 476–484 is complete, including k = 0 and p = 2.
- **Attributions** for Lemmas 17–19 and Proposition 20 are now in Section 1.4 and the headers.
- **Theorem 1(c):** the detour through "G′ abelian, Proposition 20" is gone; the argument at line 345 is correct.
- **Corollary 3(iii):** now has a direct argument (lines 402–403), which is correct.
- **Section 10** now restricts the two-exponent novelty claim to the first family.

## C. Points of the brief examined and found correct

- **m = 1.** The uniqueness of w_0 uses exactly m > 1 (8m²+4m = 8+4m only for m = 1). For m = 1 the groups are SmallGroup(32,30) and (32,25), and all Γ_t agree.
- **B non-cyclic.** No step of Section 3 uses cyclicity.
- **t = 0 and t < 0.** Lemma 8, Lemma 10 (via ν_n ν_(−1) = ν_(−n)) and all cases of Theorem 1(a) and Proposition 13 handle them.
- **b = 0 in Case 3** of Theorem 1(a) is fine.
- **Second family.** q = 2 and q odd behave alike. p odd is used exactly for p | binom(p,2). τ needs F-bilinearity, which I tested over F_9.
- **Tables.** The tables of ρ, r and n were recomputed by hand and by brute force.
- **Theorem 4(i).** Normalisation, the bijection A/C_A(h) × C_A(h) → Ah, the element count, e_d e_d′ = e_lcm, the δ's, A_d = ⊕ M_n, cancellation and well-definedness of F are all correct.
- **Theorem 4(ii)–(iii)** are correct. The Robinson citation was not looked up.
- **Lemmas 7, 8, 17, 18, Propositions 6, 20 and the logic of Theorem 5** are complete.

## D. Computational verification

All code is my own, run in `audit/refereeA/` with Python 3.15.2 and GAP 4.16.1, at most 3 processes, each under 1 GB.

**Theorem 1, including non-cyclic B.** `python3 fam1.py 3 3`, and likewise for `1`, `3`, `5`, `7`, `9`, `15`, `3 9`, `3 3 3`, `5 5`. For B = C3×C3 (order 2592):
```
G_B: exponent = 12 (claimed 12); order statistics: [(1, 1), (2, 43), (3, 80), (4, 756), (6, 848), (12, 864)]
(a) Gamma_t(G_B) ~ Gamma_t(H_B) for all t mod 12: YES
G_B: |S| = 8, S consists of {('b1!=0', 'b2=0', 'z0'): 8}, values r(w^2) for w in S: {44: 8}
H_B: |S| = 8, S consists of {('b1=0', 'b2!=0', 'z0'): 8}, values r(w^2) for w in S: {8: 8}
colour refinement for (x^2, x^9): 52 colours; histograms equal: False  => no common bijection (proved)
pairs (t1,t2), 0<=t1<t2<12, separated by colour refinement: [(2, 3), (2, 6), (2, 9), (3, 10), (4, 6), (6, 8), (6, 10), (9, 10)]
```
The same holds for every B tested, up to order 23328. For B = Z/3: `Phi(G_B) = 24`, `Phi(H_B) = 0`. `out_fam1_more.txt` contains four tracebacks from my own argument handling; the correct re-runs are in `out_fam1_more2.txt`.

**Table of ρ (Lemma 9)**, by brute force:
```
Q_G: rho by type: {'+1+1': {'1': 8}, '+1-1': {'1': 4, 'z0': 4}, '-1+1': {'z2': 4, 'z1': 4}, '-1-1': {'z0': 8}}
Q_H: rho by type: {'+1+1': {'1': 8}, '+1-1': {'1': 4, 'z1': 4}, '-1+1': {'z0': 4, 'z2': 4}, '-1-1': {'z0': 8}}
```

**Theorem 2.** `python3 fam2.py 3 2`, `5 2`, `7 3`, `9 2`:
```
r=3,q=2: S_0: orders [(1, 1), (2, 243), (3, 2186), (6, 1944)]; as claimed: True
         multiset n(u) = [(0, 2114), (27, 72), (243, 1)]; as claimed: True   (both; also by literal commutation test)
         class sizes: beta_0 {9: 27} (claimed all 9), beta_1 {27: 9} (claimed all 27)
         Gamma_t(S_0) ~ Gamma_t(S_1) for all t mod 6: YES
r=9,q=2: class sizes: beta_0 {81: 729}, beta_1 {729: 81}; Gamma_t ... for all t mod 6: YES      (order 9565938)
r=7,q=3: class sizes: beta_0 {98: 343}, beta_1 {686: 49}; Gamma_t ... for all t mod 21: YES     (odd order 2470629)
```

**Theorem 4(i), search for a counterexample.** `gap -q -A -b thmC_run1.g` and `thmC_run2.g` take every group of the SmallGroups library of the form in (i), build the bijection of the proof, and check it by brute force for all x and all t modulo the exponent:
```
orders 2..300:     groups in class (i): 1065; classes with >= 2 groups: 10; verified: 10 of 10 (8 with A non-cyclic); failures: 0
orders 301..1000:  3637 groups; 61 classes; verified 62 of 62 (37 with A non-cyclic); failures: 0; skipped [384,576,640,768,896,960]
orders 1001..2000: 6083 groups; 158 classes; verified 168 of 168 (92 with A non-cyclic); failures: 0; skipped [1152,1280,1344,1408,1440,1536,1600,1664,1728,1792,1920]
```
- **Direct constructions** (`thmC_direct.g`, `thmC_direct2.g`): A ⋊ C_b with one action per conjugacy class of Aut(A). 49 valid jobs, 292 bijections verified, 0 failures.
  - The A tested: C3×C9, C9², C3², C5², C7², C4², C2²×C4², C2⁴, C2⁶, C3³, C3⁴ (up to order 6480), C5³, C7³, C3²×C9, C3×C9², C3²×C5².
  - Two jobs I mis-specified (b not prime to |A|) are not counted; one job (C5³, b = 124) was stopped as too slow.
- **Negative control** (`thmC_negctl.g`): pairs with different order multisets are rejected, 126 of 126.
- **Line 88** ("below 288 … orders 100, 147, 200, 260, 273") is confirmed.
- **Remark 16** (`extra2.g`): 49 of the 1987 certificate groups are of this form, and the same five orders carry the classes.

**Theorem 1(d) and named groups.** `gap -q -A -b gap_ids.g`, built from the presentation:
```
G_B, B = Z/3: order 288 (expected 288), IdGroup = [ 288, 610 ], exponent 12
H_B, B = Z/3: order 288 (expected 288), IdGroup = [ 288, 621 ], exponent 12
   derived length 2; supersolvable: true; non-trivial direct decompositions: [  ]   (both)
```
- B trivial gives [32,30] and [32,25] = C4×D8; Z/5 gives [800,739] and [800,750]; Z/7 gives [1568,562] and [1568,572].
- SmallGroup(260,9)/(260,10) and (273,3)/(273,4) are non-isomorphic, act faithfully on both factors, and have equal order multisets.

**Theorem 5 (beyond the brief).** I re-verified the certificate data with `gap_counts.g`, `export_pw.g`, `count5.py` and `verify_cert.py`:
```
non-prime-power orders below 288: 209; groups: 4429; non-nilpotent: 3475; classes with >= 2: 438 in 25 orders, containing 1987 groups
number of ~5-classes among these groups: 1304;  pairs ...: 3517  smallest separating t: {2: 3510, 3: 4, 6: 3}
bijections in the certificate: 683; representatives (blocks): 1304; equalities f(x^k)=f(x)^k checked: 1142041
groups covered: 1987 of 1987 ; all bijections valid and classes as recomputed: True
pairs of representatives in a common class: 3517; not separated by any Gamma_t: 0
```
- The figure "3 555 130" is the sum of |G|·exp(G) over the 683 bijections (`extra.py`).
- Positive control: the class of (288,610) is [228, 607, 609, 610, 617, 620, 621], with Γ_t-classes {228}, {607,617}, {609}, {610,621}, {620}. `pair_search.py` found and verified a power-preserving bijection (288,607) → (288,617), so "exactly one unseparated pair of representatives" is consistent.

**Section 8 and Remark 21 (beyond the brief).** `count5.py`, `sec8_check.py`, `extra.py`:
- All five listed pairs have isomorphic Γ_t for every t and are proved not ∼_2.
- Colour refinement for (x², x³) separates the 288 pair, the 432 pair and (486,165)/(486,166).
- For (486,103)/(486,236) with (3,4) and (486,105)/(486,177) with (9,10), the 27 involutions fall into 3 classes of 9 against 9 classes of 3. Refinement does not separate these pairs. All of this is as the note says.

## E. Not checked

- Section 7 and the Lean proofs; I read only the statement of `main` and `lean_section.tex`, for M1.
- (486,177) ∼_2 (486,238): my search hit its node limit. Completeness of the Section 8 list between 288 and 500.
- The note's own programs and verifier (logs read only), the 15 damaged-certificate tests, the contents of `stage/`, and the count of 2907 presentations.
- Prior-art claims and the citations [FR], [MS], [Lar], [QR], [DM], Robinson 10.1.10. [Tru] was compared only with the local copy.
- Theorem 4(i) for the skipped orders and above 2000, apart from the direct jobs. Theorem 4(iv), Lemma 19 and Proposition 23 were checked by hand only.
- The searches quoted in Section 9.
- Everything computational assumes GAP and the SmallGroups library.

## F. Verdict

| Statement | Verdict |
|---|---|
| Lemma 7, Proposition 6, Lemma 8, Lemma 9, Lemma 10 | correct as stated |
| Theorem 1 (a), (b), (c), (d) | correct as stated (G1 is one line; (b) even holds for every odd u, M11) |
| Propositions 13, 14; Theorem 2; Corollary 3 | correct as stated (G2, M8 are wording) |
| Theorem 4 (i), (ii), (iii) | correct as stated; proofs complete |
| Theorem 4 (iv) | correct as stated; one implicit sentence (G3) |
| Lemmas 17, 18, 19; Proposition 20 | correct as stated; the Lemma 19 proof is now complete |
| Theorem 5 | logic correct; computer-assisted with the dependence stated; certificate independently re-verified |

Corrections I consider necessary before circulation: M1, M2, M3, and inserting Section 7 (M13). Everything else is optional.
