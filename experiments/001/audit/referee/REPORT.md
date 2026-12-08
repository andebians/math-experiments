# Referee report on `paper/gridhp.tex`

"The Maximum Manhattan Length of Hamiltonian Paths in Multidimensional Grids" (8 pages).

> Note added on publication (by the main session, not by the referee). This report was returned as
> a message by a separate instance of the model and is reproduced unchanged, except for three
> passages that referred to local files outside this repository: the opening remark about how the
> report was delivered, one sentence about an unrelated local file (with the word counting it), and
> the absolute path in the heading and the last line of Section 5. `paper/gridhp.tex` is `note.tex`
> of this experiment; the reviewed version is `note_reviewed_version.tex` in this directory. What
> was done about each finding is listed in `../../audit.html`.

Reviewed version: `gridhp.tex`, 580 lines, md5 `a24effe1ce9a927775fb2fdde7acd6fe` (state of 08:07, 8 Dec 2026). All line numbers refer to this version.

## 0. Verdict

- **(A) Mathematical errors: none found.**
- **(B) Gaps in proofs: none that affects correctness**; two places where a statement or a sentence is slightly incomplete.
- **(C) Inaccurate or overstated claims: seven small ones**, none touching Theorem 1 or Theorem 10.
- **(D) Presentation: thirteen suggestions.** No typos, no undefined references or citations.

Every statement I could check by hand is correct, and every numerical claim I could reproduce with my own code was reproduced: Theorem 1, Corollary 2 (as arithmetic from (1)), Lemmas 3 and 4, Proposition 5(a)–(c), Lemmas 6 and 7, Proposition 8 (all five cases and the doubling), Example 9, Theorem 10(a)–(c), Remark 11, and the box counts 59, 30,168, 10,232 and 15 of Section 8.

Independence: I read only `paper/gridhp.tex` and the compiled PDF. I did not read `RESULT.md`, `README.md`, `ledger/`, `logs/`, `experiments/`, `lean/` or other audit directories, and reused no existing script.

One thing happened during the review:
- `gridhp.tex` changed once. As far as I can tell the only change is `\noindent` added at lines 461 and 487, which accounts exactly for the 20 extra bytes. The mathematics and the line numbering are unchanged.

## 1. Line-by-line check

| Item (lines) | Result |
|---|---|
| Theorem 1 and examples (63–75) | Correct. S and c for 2×3×4, 3×3×3, 4×4×4 are 104/3, 108/1, 384/6. The r = 2 clause is symmetric in the two sides. |
| r = 1 and hypercube specialisations (78–79) | Correct for n even and n odd (n = 2 gives 1, n = 3 gives 3) and for the hypercube, r = 1 included. Checked symbolically, for n ≤ 59 and r ≤ 11 by code, and against the DP. |
| Corollary 2 (94–98) | Correct arithmetic from κ = c − k, including "attained iff exactly one side is even" for r ≥ 3. It depends on (1) being Yuan's bound, which I could not check. |
| Section 2 (112–128) | Heuristic but consistent with Section 3; the units of "loss" agree with λ. |
| Lemma 3 (141–151) | Correct, including the parity statements and both "iff"s. |
| Lemma 4 (153–163) | Correct. Σ\|2x−n−1\| = ⌊n²/2⌋ checked for n ≤ 2000. Uses only N ≥ 2. |
| Proposition 5 (174–199) | (a), (b), (c) correct. (c) uses n ≥ 3, as stated, and that the interior vertices are consecutive. "Class" is well defined; the count 2^(k−1) is claimed only for k ≥ 1. |
| (2), (3) (213–224) | Correct. |
| Lemma 6 (226–251) | Correct for q = 0 (empty), q = 1 (R = R* = P(m), no closing property claimed) and q ≥ 2. Note that R*(B) is built from R(B′), not R*(B′). |
| Fibres, (4), Lemma 7 (253–288) | Correct in all sub-cases: a ≥ 2; a = 1 with L1 or L2 empty; a = 1 with both non-empty (assumption needed and used); Y empty. |
| Proposition 8 (290–330) | The five cases are disjoint and cover all boxes. Each case satisfies the hypotheses of Lemma 7. For k = 1, n1 = 2 the non-2×odd assumption forces q ≥ 2 and Lemma 6 supplies the extra hypothesis. For 2×odd and k ≥ 2 the extra hypothesis is void because L2 = ∅. The doubling induction (vertex sets, end points, d(t, ν_j t) = w(t) − \|x_j(t)\|, δ recursion, δ0, δ1) is correct, also for q = 0. |
| Example 9 (335–345) | Both orderings are permutations, of lengths 23 and 101. The only lossy step is 112→133 with loss 1 (clash in coordinate 1). The endpoints 223 and 222 are central. The second half equals ν1 of the reversed first half. |
| Theorem 10 (351–400) | (a), (b), (c) correct, each "iff" proved in both directions. The (E2) reformulation and the two "that is" clauses are correct. The exclusion of (1,1) in (c) is correct (N − 2 is even). |
| Remark 11 (402–416) | All five orderings behave as claimed (lengths 5, 5, 3, 19, 21). The counts 8, 28, 464, 48 are correct, counting an ordering and its reverse separately. Two sentences are imprecise, see C2 and C3. |
| Section 7 (418–440) | Consistent with Corollary 2 and Theorem 10. The paraphrase of Yuan's problems could not be checked. |
| Section 8 (442–529) | The displayed Lean statements express Theorem 1 and Theorem 10(a): `excess` equals c(D) when all sides are ≥ 2, `hex` means "not 2×odd", and the conjunction is (E1), (E3), (E4), (E2). I found no contradiction with the rest of the note; small omissions are C5 and C6. |

Edge cases examined explicitly:
- r = 1 with n even, n odd, n = 2, n = 3.
- Sides equal to 2, including a = 1 and the hypercube with T0 = (c+, −c+).
- 2×n with n odd versus 2×n×m.
- k = 1, n1 = 2, q ≥ 2; q = 0; k ≥ 2 with q = 0.
- Sides of length 1 (see D2).

No proof silently needs N ≥ 3.

## 2. Independent numerical verification

All code is mine and lives in `audit/referee/` (Python 3.15 and C). Lengths are always computed with |x − y| on the original coordinates.

**2a. Exact maximum (Held–Karp, `hk.c`, `run_hk.py`).**
- All 59 sorted boxes with N ≤ 27, dimensions 1 to 4: the DP value equals S(D) − c(D) every time. The N = 27 run took 62 s.
- All 87 boxes with N ≤ 24 in every order of the sides: all agree.
- Brute force over all N! orderings for the 18 ordered boxes with N ≤ 10 gives the same maxima.

**2b. Theorem 10 against all optimal orderings (`ext_enum.py`).**
- Complete enumeration of all N! orderings for the 15 boxes with N ≤ 9 (every order of the sides), plus [10], 2×5 and 5×2.
- Conditions implemented from the definitions in the note: x_i, w, clash, λ, σ, class, (E1)–(E4), (b), (c).
- Result: "optimal ⟺ conditions" has 0 mismatches in every box, in both directions.
- The (E2) reformulation and the "that is" clauses of (b) and (c) also have 0 mismatches.
- Lemma 3 was asserted for all pairs, the cost identity for all orderings, and min cost = c(D).
- Counts of optimal orderings: 2×3: 8, 2×4: 28, 3×3: 464, 2×2×2: 48, as in Remark 11.

Beyond what was asked, two counting DPs (`ext_dp.c`, `ext_dp2.c`) test Theorem 10 exactly for all 52 sorted boxes with N ≤ 24 and all 42 ordered boxes with N ≤ 16. In every box the number of orderings satisfying the conditions equals the number of optimal orderings, and every such ordering has length M, so the two sets coincide. This includes 2×3×4 (27,195,392 optimal orderings) and 2×2×2×3 (3,264).

As a further cross-check, for two even sides and no odd side Theorem 10(a) implies #optimal = 2·L·((N/4 − 1)!)^4, where L is the number of loss-1 pairs between the two classes. This reproduces the DP counts for 2×2, 2×4, 2×6, 2×8, 4×4, 2×10, 2×12 and 4×6.

**2c. Construction of Section 5 from the text only (`constr.py`, `run_constr.py`, `run_constr_large.py`, `check_lemmas.py`).**

I implemented R(B), R*(B), Φ, F, F°(0), G, the five cases and the doubling. The free choices are randomised: the order of the even sides among themselves, the order of the odd sides, and the order inside every F(z).

| Test set | Boxes | Failures |
|---|---|---|
| Sorted, N ≤ 600 (3 random repetitions each) | 3,792 | 0 |
| Sorted, N ≤ 3000 | 30,168 | 0 |
| Every order of the sides, N ≤ 400 | 10,232 | 0 |
| Special boxes up to N = 270,270 (2^17, 3^10, 2×100001, 2×3×16667, unsorted variants) | 57 | 0 |
| Random boxes with random side order, N ≤ 60,000 | 400 | 0 |

In every case the result is a permutation of the box of length S(D) − c(D).

Intermediate claims checked directly:
- Lemma 6 for 133 odd boxes, q = 0..5.
- Lemma 7 for 12,540 instances.
- All claims on T_j (vertex set, start, end, δ_j) for 2,065 boxes with k ≥ 2.
- The constructed orderings satisfy the conditions of Theorem 10 for 5,906 boxes.

The extra hypothesis of Lemma 7 is necessary: in all 1,590 instances with a = 1 where it was violated, G was not a ⊥-chain. R* is really needed: G(R, −R, ∅) fails for 2×3×3×3.

**Ambiguities:** none that required a guess. With the sides in their given order my implementation reproduces both orderings of Example 9 exactly.

A copy of the source compiles offline without overfull boxes or undefined references, and the shipped PDF has the same size as my build.

## 3. Findings

### (A) Mathematical errors

None found.

### (B) Gaps in proofs

Nothing that affects correctness.

- **B1, lines 301–309.** In the three cases with k = 1 the text passes from "⊥-chain through Ω+ ∪ Ω−" (Lemma 7) to "ordering of D" without saying that Ω+ ∪ Ω− = D when k = 1.
  Fix: add "For k = 1 we have Ω+ ∪ Ω− = D, so G(…) is an ordering of D."
- **B2, lines 227–230.** Lemma 6 as stated only says the chains contain one vector of every pair. What is proved (246–247) and used later ("through all of B′" in 242, "exactly once" in Lemma 7) is that they consist of exactly these vectors, each once, and do not contain 0.
  Fix: "…whose terms are exactly one vector of every pair {v, −v}, v ∈ B∖{0}, each occurring once".
- Example 9 and Remark 11 rest on computation. The note says so for Remark 11; I reproduced both.
- Corollary 2 rests on the transcription of formula (6) of [9]. The note says so in Section 9.

### (C) Inaccurate or overstated claims

- **C1, lines 42–43 (abstract).** "It confirms the pattern κ3 = 2^(k−1) − 1" is true only for k ≥ 1; for k = 0 the gap is 1, as lines 101 and 427–428 say.
  Fix: "it confirms, for k ≥ 1, the pattern …".
- **C2, lines 410–413.** "Properties of the orderings of Section 5 … For instance, the two vertices of a step between classes need not be central." This suggests that the orderings of Section 5 always change class between central vertices. That holds only without odd sides. With q ≥ 1 the junction t0 → ν1(t0) joins two vertices of weight k + 2. The note's own Example 9 shows it: 112 → 133, both of weight 4 with k = 2.
  Fix: "For instance, if all sides are even, every step between classes in the orderings of Section 5 joins two central vertices; this is not necessary: …".
- **C3, lines 403–408.** "No three of them are [sufficient]" is true for the theorem as a whole but not box by box. For k = 1, (E2) and (E4) are void. For 2×2, (E1), (E3) and (E4) hold automatically. The four examples come from three different boxes.
  Fix: say "in general", or give all four in the single box 2×4, where I verified:
  - only (E1) fails: (11,23,12,24,13,21,14,22), length 20;
  - only (E2) fails: (12,13,11,14,21,24,22,23), length 16;
  - only (E3) fails: (12,11,23,24,13,14,21,22), length 13;
  - only (E4) fails: the note's ordering, length 19.
- **C4, lines 413–414 and 432–433.** "Local conditions" and "conditions on the two endpoints and on the individual steps": (E2) is neither. It is a global condition on the number of class changes, and it is not implied by the other three.
  Fix: "…conditions on the two endpoints, on the individual steps, and on the order in which the classes are visited".
- **C5, lines 523–525.** "The 15 boxes with N ≤ 9" is right only if both orders of 2×3 and 2×4 are counted; up to order there are 13. "37 boxes with N ≤ 20": there are 40 sorted boxes, and the text does not say which were used, nor what the "equivalent earlier formulation" was.
  Fix: state the convention and the missing boxes. For what it is worth, I tested all 40, and all 52 with N ≤ 24, with the theorem as stated.
- **C6, lines 509–511, 487–488, 534–538.** "The definitions and statements above express Theorems 1 and 10": `dist1`, `E`, `cls` and the statements of `optimal_iff_odd` and `optimal_iff_two_odd` are only paraphrased, not displayed. Parts (b) and (c) are formalised with w(v1) + w(vN) = 2 resp. 4, not with {w(v1), w(vN)} = {0,2} resp. {1,3}.
  Fix: say that the remaining definitions are in the repository, and add this parity reformulation to the list of non-formalised steps in Section 9.
- **C7, lines 78–79 (low confidence, from memory).** "Due to Bulteau, Giraudo and Vialette": the value ⌊n²/2⌋ − 1 is, as far as I remember, older than [2] (OEIS A047838; Chao and Liang, European J. Combin. 13, 1992).
  Fix: "classical; see e.g. [2]". Please verify, I had no network access.

### (D) Presentation

- **D1, lines 82–86.** "For r ≥ 3, Yuan proved the upper bound" is followed by a display that says (r ≥ 2). Fix: "For r ≥ 2 …".
- **D2, lines 60–61.** Add that the formula for c(D) must be applied after deleting sides of length 1. Applied literally to 1×2×3 it would give 13, while M = 12.
- **D3, lines 119–123.** "Orthant" means the sign pattern on the even coordinates only. "This gives c(D) ≥ k + 2^(k−1) − 1" uses c(D) for the minimal cost before that is known. Fix: "this gives cost(π) ≥ k + 2^(k−1) − 1 for k ≥ 1".
- **D4, lines 210–212.** Warn that ≈ is not transitive (1 ≈ 0 ≈ −1), and that empty and one-term sequences count as chains.
- **D5, lines 226–240.** One sentence on why two chains are needed would help: R ends at a neighbour of the centre, R* closes up, so that −R* can follow R* when the zero fibre provides no connector (a = 1). Stress that R* is built from R(B′).
- **D6, lines 254–256.** Say that the order inside F(z) may be chosen independently for every z.
- **D7, lines 261–264.** State that Ω+ ∪ Ω− is the class of c+. This links Section 4 to the name "class path".
- **D8, lines 308–312.** Remark that the extra hypothesis of Lemma 7 is void here because L2 = ∅, although a = 1 can occur.
- **D9, lines 319–329.** ℓ(·) and "v ∈ T_j" are used for sequences that are not orderings of D. "By Lemma 3" in 328 means "summing Lemma 3 over the steps of T0, as in the proof of Lemma 4". Optional shortcut: ν_j preserves λ, and every junction t → ν_j(t) has its only clash in coordinate j with |x_j(t)| = 1. So T_(k−1) has exactly 2^(k−1) − 1 steps of loss 1, all other steps loss-free, and central endpoints, and Lemma 4 gives the cost without the δ recursion.
- **D10, lines 336–343.** "The construction gives" depends on taking the even sides in the order (first, third); the other order gives a different second half. "Mirror image" could be "ν1 of the reversed T0".
- **D11, lines 354–361.** Say that for k = 1 conditions (E2) and (E4) are void. A reader checking r = 1 will ask.
- **D12, lines 396–398.** "Changes the sign of x1" and "does not change x1" use x1 = ±1. Add "(recall x1 = ±1)".
- **D13, lines 414–415.** Say that an ordering and its reverse are counted separately.
- Cosmetic: the labels `eq:delta` and `sec:ext` are never referenced, and `inputenc` is ignored by the engine that built the PDF.

Typos: none found.

## 4. Not checked

- Everything about the literature: formula (6), the six values, Sections 6.1 and 6.3 and the three open problems of [9]; the attributions to [2], [3], [5], [8]; and novelty. I had no network access, and [9] postdates what I can recall.
- The Lean development, by instruction. Section 8 was only compared with the rest of the note.
- The upper bound beyond N = 27 and Theorem 10 beyond N = 24 by exact computation. There they rest on the proofs, which I checked by hand.

## 5. Files (all in this directory)

No existing file was modified.

- `hk.c`, `run_hk.py`, `hk_*.log`
- `ext_enum.py`, `ext_enum_N9.log`, `ext_enum_N10.log`
- `ext_dp.c`, `ext_dp2.c`, `run_ext_dp.py`, `run_ext_dp2.py`, `ext_dp*.log`
- `constr.py`, `run_constr.py`, `run_constr_large.py`, `constr_*.log`
- `check_lemmas.py`, `check_examples.py`, `check_small_identities.py` and their logs
- `remark_examples.log`, `class_steps.log`, `closed_form_k2.log`, `example_reproduction.log`, `side1.log`
- `note_reviewed_version.tex` (the reviewed source; named `gridhp_snapshot_0807.tex` during the review). The directory `build/` (offline compile) and the compiled programs are not published.
