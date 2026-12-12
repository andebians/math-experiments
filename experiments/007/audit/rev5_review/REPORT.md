# Review of revision 5, first reading (report as returned)

The reviewer, a second instance of Claude Opus 5.5 with a fresh context, returned this report as text on
12 December 2026 at 21:36 UTC: the harness of the session does not let sub-agents write report files.
It is reproduced without change, apart from the removal of the harness frame and of the indentation
that the harness added. Line numbers refer to `note_reviewed_round1.tex` in this directory.

---

**Summary.** The mathematics of revision 5 holds up: I found no false theorem, `thm:N` is correct as a hand argument (conditional on Theorem A of the Vojta manuscript over Q with r = 1), and every number I recomputed is right. But the draft has one major omission and should be revised before publication.

The report file `REPORT.md` was not written: the harness refused it ("Subagents should return findings as text, not write report files"), and I did not work around that. The full report is below. My only files are scratch scripts in `review5/work/`.

**Findings:**
1. **Major** – The same OpenAI release has Lean main results on exactly the plane and four lines behind (I): `minimal_four_term_exception` with `curve_degree_bound`, and a formalised Theorem B, `height_bound_on_open`. Either gives, by a short hand argument, injectivity for all sufficiently large odd n, with a threshold that is not computable. Section `sec:hypI`, Table `tab:deps` and the abstract never mention them.
2. **Minor** – The release is dated 11 December; the repository dates it 12 December 2026 (11 December is the manuscripts' date). The release is also misdescribed: twelve manuscripts, and `log_radical_bound` is not a statement of either manuscript.
3. **Minor** – "Every theorem of `sec:oai` is formalised" is too broad: the value-set clause of `thm:maxtail` at level j ≥ 1 has no Lean proof, and several Kf_j instances are missing.
4. **Minor** – The abstract's height bound 2^{(n−10)/2} is not what Lean proves (Lean has 2^{⌊(n−10)/2⌋}).
5. **Minor** – "Would need a bound for the running time" overstates what is missing, and the quote of Theorem A omits the clause that the constant can be prescribed.
6. **Minor** – Three passages give different accounts of what was read in the manuscripts.
7. **Minor** – "11 minutes, 28 GB" is contradicted by the recorded run (whole script about 10 minutes, peak 14.7 GB).
8. **Editorial** – `ab_zero_of_u_zero` proves a = 0 ∨ b = 0, not a = b = 0.
9. **Minor** – A comparison sentence uses the wrong quantifier in the abstract and in Limitations.
10. **Editorial** – The abstract mixes hand-checked and Lean results and does not give the decoder's range.

---

# Referee report on revision 5 (draft 2) of `experiments/007/note.tex`

12 December 2026. Reviewer: an AI model instance (Claude Opus 5.5) with a fresh context, acting as adversarial referee. This is not a review by a human expert.

## Material and method

- **Text.** The draft of `experiments/007/note.tex` supplied as `note_rev5_draft2.tex` (2,401 lines), with its difference from revision 4. Line numbers refer to this draft. I ignored the placeholders RUNPLACEHOLDER, REVIEWPLACEHOLDER, REV5COMMITA and REV5COMMITB.
- **Lean repository of the experiment** (paths relative to it):
  - the package `rev5/`: `rev5/Decode5/MaxForm.lean`, `rev5/Decode5/Tail.lean`, `rev5/Decode5/Decoder.lean`, `rev5/Decode5OAI.lean`, `rev5/Audit5.lean`, `rev5/verify.sh`, `rev5/README.md`, `rev5/lakefile.lean`, `rev5/lake-manifest.json`, `rev5/code/check_maxform.py`, `rev5/expected/`, `rev5/logs/`;
  - the revision-4 files `Decode/Hypotheses.lean` and `Decode/Sharp.lean`.
- **OpenAI's repository** at commit `0a7d702` (paths relative to it):
  - `lean/OAI/NumberTheory/ABC/Effective/{Main,Statement}.lean`;
  - the comparator challenges `lean/ComparatorChallenges/{EffectiveABC,EffectiveVojta,TruncatedVojta,MinimalFourTermException,SharpHigherABC,UnboundedVojta,ClassicalABC}.{lean,json}`;
  - the solution module `lean/OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean`;
  - `lean/docs/383.md`, `lean/formalization.yaml`, `history.md`, `CONTENTS.md` and the git history;
  - the sources and READMEs of the two manuscripts (`preprints/The-abc-conjecture-December-11-2026/`, `preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/`). The third manuscript of family 383 was only searched for keywords.
- **Novelty sources** as supplied for this review: [mfhmp], [bcg], [vol], [poo], [jb], [ag], [dug].
- **What I ran.** Small Python computations in a scratch directory: the numerical claims, the import closures of four OpenAI modules, a text scan of two of those closures, and a check that every cited Lean name is declared. I built nothing in Lean and ran no Lean command. I checked statement fidelity from the Lean sources and the recorded axiom report.

## Verdict

The mathematics of `sec:oai` is correct; I found no false theorem.

- `thm:N` is correct as a hand argument, conditional on Theorem A of `[oaivojta]` over Q with r = 1.
- The numerical claims I recomputed are correct.
- The Lean package agrees with the note in its names, its theorem counts, its axiom report and its replay log.

There is one major defect.

- The same release contains Lean main results on exactly the four-term problem behind (I): `minimal_four_term_exception` and `curve_degree_bound`. It also contains a formal Theorem B, `height_bound_on_open`.
- From either one, a short argument gives injectivity of x^n + 3y^n for all sufficiently large odd n, with a threshold that is not computable. That argument reuses Steps 1, 2 and 4 of `thm:N` and its case of the three lines.
- Section `sec:hypI`, Table `tab:deps` and the abstract never mention these results. So the answer to the section's own question is incomplete, and the support for the weak form of (I) is understated.

There are also eight minor or editorial findings (2–10 below).

**Recommendation:** revise before publication. No theorem has to change, but the framing of `sec:hypI`, Table `tab:deps` and the abstract do.

## Findings

### 1. Major: the release's four-term theorem and its formal Theorem B are not mentioned

**Location.**
- `sec:hypI`: lines 1341–1373 ("Three kinds of input"), 1450–1457, 1459–1473, 1475–1481 ("What remains of (I)").
- Table `tab:deps`: lines 1483–1511, especially line 1501.
- Abstract, lines 79–83; introduction, lines 124–127.
- `sec:formal5` "Not checked", lines 1557–1561; `sec:upstream`, lines 1841–1843.
- `sec:novelty`, lines 2015–2024 and 2033; `sec:limits`, lines 2049–2051.

**Claim.**
- The note separates three kinds of input: three-term abc, Theorem A, and Theorem C.
- It names one Lean formalisation of the Vojta manuscript, `EffectiveVojta`.
- It concludes that, conditionally on Theorem A and by hand, (I) can be replaced by a computable threshold.

**What is wrong.** `lean/docs/383.md` and `lean/formalization.yaml` list, among the main results of family 383, the following results that the note omits.

**(a) `OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception`.**
- Challenge file: `lean/ComparatorChallenges/MinimalFourTermException.lean`. Solution: `lean/OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean`. Its import closure has 850 OAI modules.
- It is stated for exactly the plane Π with its four coordinate lines:
  - points (1 : x0 : x1 : −1−x0−x1);
  - U: all four coordinates non-zero;
  - `hgt`: the absolute logarithmic projective height;
  - `rad E`: the logarithmic radical over the primes at which the four valuations are not all equal.
- For every real c > 1 it asserts `Smallest c`:
  - The set `bad c` of geometric curves passing the test "g = 0 and deg ≥ c(r−2), or g = 1 and deg ≥ c·r" is finite. Here r is the number of places over the lines.
  - The product of these curves is defined over Q.
  - `upper`: off these curves, `Estimate c` holds. That is: for every u > 0 there is a C with hgt ≤ c·rad_E + C·cost_u(E) for points of U over every number field E. For E = Q the cost is 1.
  - `good`: every curve failing the test satisfies the same estimate.
  - `minimal`: no smaller closed set has this property.
- It also asserts `CanCompute`: the curve equations are computable from a rational c > 1.
- The same file proves `curve_degree_bound`: a computable D(k) bounds the degree of every curve in `bad c` for c ≥ 1 + 1/k.

**(b) `OAI.NumberTheory.Vojta.height_bound_on_open`.**
- File: `lean/ComparatorChallenges/TruncatedVojta.lean`, lines 381–392. This is Theorem B of `[oaivojta]`.
- It states: off E(X,D), c·h_H ≤ d(F) + N^(1) + C whenever 0 < c < `slopeThreshold`.
- Line 2033 says Theorem B and E(X,D) were read, but the note never uses or mentions Theorem B.

**(c) Also relevant, but weaker:**
- `sharp_higher_abc`: four-term abc with exponent 1+ε, off a non-explicit hypersurface;
- `truncated_height_inequality`: Theorem A, without effectivity;
- `strong_bombieri_lang`: Theorem C.

**What (a) or (b) gives.** Either one yields, by a short hand argument: there is an N such that x^n + 3y^n is injective on Q×Q for every odd n ≥ N. That N is not computable from the statements.

**The argument via (a):**
1. Take c* ≥ 2 with c* > D(1). By `curve_degree_bound`, every curve in `bad c*` has degree at most D(1), which is less than c*.
2. Such a curve can pass the test only with g = 0 and r ≤ 2. With g = 1 it would need r = 0, which is impossible: a non-constant coordinate function has a zero, and that zero is a mark.
3. By the units argument of Step 5, the curves with g = 0 and r ≤ 2 are the three lines {X0+Xi = 0 = Xj+Xl}.
4. So `upper` gives hgt(P) ≤ c*·rad(P) + C for every rational point P in U off those three lines.
5. Take a collision as in Step 1, with no zero entry and m ≥ 2. Step 2 gives n log m − log 3 ≤ c*(log 3 + 4 log m) + C. This fails once n > 4c* + ((1+c*) log 3 + C)/log 2.
6. Step 4 (`lem:abcmax`, which is in Lean) and the case of the three lines finish the argument.

Every non-elementary input of this argument is a Lean main result. Neither Theorem A nor any unformalised manuscript is needed.

**The argument via (b):**
1. E(Π,D) is D together with the three diagonal lines. K+D is big on Π, and by the units argument these lines are the only curves with 2g−2+s ≤ 0.
2. The manuscript states τ > 0. With any 0 < c < τ, the same computation applies.
3. A Lean version of this route would also need to show `slopeThreshold` > 0 for (Π, D, O(1)) and to identify `E π D`. Neither is done in the release.

**What `thm:N` adds.** Neither route gives a computable N, because C is only shown to exist. Computability of N is therefore exactly what `thm:N` adds, and it is what needs Theorem A. With `CanCompute` and `curve_degree_bound`, even the exceptional curves are computable; only the constant in `Estimate` stays non-explicit.

**Why this matters.**
- These are the closest formal results to the question of `sec:hypI`, and they concern the very plane of `thm:N`.
- They change the answer to "what remains of (I)": the weak form rests on a Lean main result of the same release, not only on an unrefereed manuscript.
- Table `tab:deps` and the abstract are incomplete without them.
- The four-term results have no counterpart in the three released manuscripts of family 383; a keyword search finds none. So they can only be judged through their Lean statements, which neither the authors nor I built.

**Fix.**
- Describe (a) and (b) in `sec:hypI`.
- State the weak result as a hand-checked remark. Name the formal inputs and say they were not built.
- Say that the added content of `thm:N` is the computability of N.
- In "What remains", say an explicit N needs either an explicit constant in `Estimate` at one c*, or explicit output bounds for Theorem A (see finding 5).
- Add a row to `tab:deps`: "injectivity for all odd n ≥ N, N not computable", depending on `minimal_four_term_exception` (Lean, not built) or Theorem B, by hand.
- Update the abstract, `sec:upstream`, the "Not checked" paragraph of `sec:formal5`, and `sec:novelty`.

### 2. Minor: the date and the description of the release

**Location.**
- Lines 4–5, 63, 94, 114, 932–935.
- Lines 1341 and 1453.
- Lines 2100–2101.

**Claim.** "On 11 December 2026 OpenAI released two manuscripts … together with Lean proofs of some of their statements."

**What is wrong.**
- **(a) The date.** The repository dates the release 12 December 2026.
  - `history.md` heads it "December 12, 2026".
  - Commit `2c4c41bc` is dated 2026-12-12 16:59 UTC; the merge commit `0a7d702` is dated 17:28 UTC.
  - The manuscripts are labelled "December 11, 2026 edition". That is their date, not the release date.
- **(b) The count.** The release added twelve manuscripts. Family 383 alone has three; the third is on effective Zilber–Pink. The abc manuscript also relies on a further one, "Adelic comparison for tensors and Hodge filtrations".
- **(c) "Lean proofs of some of their statements".**
  - `log_radical_bound` is not a statement of either manuscript. Its constants (⌈64000/η⌉, s^50, d^3) appear in neither source.
  - The docstrings of `Statement.lean` and `Main.lean` attribute these constants to "Effective abc and exceptional hypersurfaces for higher sums", which is not in the release.
  - The four-term results likewise have no released manuscript.
  - The note's proof that the formal theorem implies Theorem A of `[oaiabc]` at ε = 1/(j+1) is correct and useful.

**Fix.**
- Write "On 12 December 2026 OpenAI added twelve manuscripts, dated 11 December 2026, … together with Lean formalisations".
- Add one sentence saying the theorem used is sharper than, and not stated in, the released manuscripts, and that the Lean files attribute its constants to an unreleased manuscript.
- Keep the manuscript dates in the bibliography.

### 3. Minor: the claim that every theorem of `sec:oai` is formalised is too broad

**Location.** Lines 171–173; `thm:maxtail`, lines 1248–1257; `thm:two`, lines 1079–1089.

**What is wrong.**
- **The value-set clause of `thm:maxtail` at level j ≥ 1 has no Lean proof at all.** That clause says z is a value if and only if z ∈ {−4..4} (n odd) or {0,1,3,4} (n even). In Lean it exists only as `image_odd_explicit`, `image_even_explicit` and their `Formal.` versions. All four assume `AbcMax 0 K` and 2L+10 ≤ n, so they cover only j = 0 (`rev5/Decode5/Tail.lean` lines 280–301; `rev5/Decode5OAI.lean` lines 385–396).
- **The location statement at level j with Kf_j** exists only as the generic `small_preimage_explicit_j`. Only uniqueness has a formal instance (`preimage_unique_formal_j`).
- **`thm:two`, "All this holds … for K = Kf_j".** The separate numerator and denominator bounds have no formal instance. `maxform_main_case`, `maxform_bound` and `maxform_bound_large_n` are generic; only the cancelled form has one (`maxform_cancelled_formal`).

These gaps are one-line instantiations or easy analogues, so nothing is in doubt mathematically. But the claimed coverage is not what the package contains, and the Lean list of `thm:maxtail` does not mark which names hold only for j = 0.

**Fix.**
- Either add level-j value-set lemmas with their formal instances, or qualify the sentence at lines 171–173 and restrict the Lean attribution of the value-set clause to j = 0.
- Mark the names that hold only for j = 0.

### 4. Minor: the abstract states a height range that Lean does not prove

**Location.** Abstract, lines 76–78.

**Claim.** "uniqueness of the preimages of height below 2^{(n−10)/2}", listed under "Consequences proved in Lean".

**What is wrong.**
- `Formal.injective_low_height_formal` and `thm:rangeI` (line 1298) give H(z) < 2^{⌊(n−10)/2⌋}. For odd n this is 2^{(n−11)/2}, a factor √2 lower.
- The abstract's version is true by hand (9H² < (9/16)·2^{n−6}), but it is not proved in Lean.

**Fix.** Write 2^{⌊(n−10)/2⌋}.

### 5. Minor: "running time" overstates what is missing, and the quote of Theorem A omits the prescribable constant

**Location.**
- Abstract, lines 80–83.
- Line 1341.
- Lines 1358–1369 (the quote of Theorem A).
- Steps 3 and 5 (lines 1403–1408 and 1430–1438).
- Lines 1475–1481.

**What is wrong.**
- **What the argument needs** is explicit bounds on the output of the algorithm, namely the exceptional sets. A running-time bound would give these, but so could an analysis of the proof. "Would need a bound for the running time" overstates.
- **The prescribable constant.** Theorem A of `[oaivojta]` ends with: "If dim X > 0, one may prescribe any integer in place of C, allowing Z to change."
  - This is formalised as `prescribed_correct`, in the very challenge file the note names (`lean/ComparatorChallenges/EffectiveVojta.lean`, lines 1049–1053).
  - The note's quote omits it.
  - With it, C (Step 3) and C_Y (Step 5) can be prescribed, for example C = 0, which gives N_1 = 15.
  - Then only the exceptional sets need explicit bounds: the degrees and heights of the components of Z, and the finite sets on its curves. The list in "What remains" is longer than necessary.
- **"Our answer is no" (line 1341)** reads as a negative result. The note shows only that its own argument does not give (I).

**Fix.**
- Quote the clause.
- Rewrite "What remains" in terms of bounds for the exceptional sets.
- In the abstract, write "would need explicit bounds for the exceptional sets computed by the algorithm".
- At line 1341, write "we do not obtain (I) as stated".

### 6. Minor: three accounts of what was read in the manuscripts

**Location.** Lines 1063–1064, 2026–2033 and 2074–2075; also lines 947–948.

**What is wrong.** The three passages disagree:
- **Lines 1063–1064:**
  - from `[oaiabc]`: Theorem A and Section 13.2;
  - from `[oaivojta]`: Theorems A and C and "Three marks".
- **Line 2033:** Theorems A, B and C with E(X,D).
- **Lines 2074–2075:** "only the statements named in Section `sec:oai` and Section 13.2". But `sec:oai` names neither Theorem B nor Theorem C, while `sec:hypI` uses Theorem C(i), d(F) and N^(1). Lines 947–948 also cite Theorem A.1.

**Fix.** Give one list and use it in all three places. Once Theorem B is listed as read, discuss it (finding 1).

### 7. Minor: the resource figures conflict with the recorded run

**Location.** Line 1052 ("11 minutes, 28 GB"); `rev5/README.md` line 86; `rev5/verify.sh` line 8.

**What is wrong.**
- The recorded fresh-clone run (`rev5/logs/fresh_clone_2026-12-12/`) is the whole `verify.sh` with `OAI_REPLAY=1`. That includes step 9, a single `lake env leanchecker -v OAI` process.
- **Time:** it ran from 20:38:55 to 20:48:57 UTC (`verify.log`); `time.txt` lines 59–60 give 601.95 s of real time. The replay alone therefore took under 10 minutes.
- **Memory:** the maximum resident set size was 14,703,542,272 bytes, as `rev5/logs/README.md` line 36 also says.
- No log in the package records a run of 11 minutes or 28 GB. `logs/run/` holds only the 10-module replay.

**Fix.** Use the recorded figures (whole script about 10 minutes, 14.7 GB maximum resident set size), or add the log behind 11 minutes and 28 GB.

### 8. Editorial: a Lean citation in the proof of `thm:two`

**Location.** Lines 1093–1094; `rev5/Decode5/MaxForm.lean`, `ab_zero_of_u_zero` (lines 306–307).

**What is wrong.** The note says u = 0 "forces a = b = 0", but the Lean theorem proves only `a = 0 ∨ b = 0`. That is enough for the proof, and the stronger statement is true for n ≥ 2.

**Fix.** Write "forces a = 0 or b = 0 (Lean: …), hence a = b = 0".

### 9. Minor: a comparison with the wrong quantifier

**Location.** Abstract, lines 83–84; `sec:limits`, lines 2055–2057.

**Claim.**
- Abstract: "at all heights that can be written down the new bounds are weaker".
- Limitations: no bound is smaller "at a height or an exponent that can be written down".

**What is wrong.** Both are false as written, by comparison (iii) (lines 1165–1171), which is itself correct:
- For 2^n > 3Kf_0 the new bound is smaller at every height.
- For n = 7 the new bound is smaller once H > H_7.

The statements hold only for heights and exponents that can both be written down, which is how line 1170 puts it.

**Fix.** Write "heights and exponents" in the abstract, and "and" instead of "or" in Limitations.

### 10. Editorial: the abstract mixes hand-checked and Lean results

**Location.** Abstract, lines 72–77; lines 1287–1294.

**What is wrong.**
- **The limit 1/(n−3)** stands next to the Lean results, but the limit, the choice of j and the O-term are hand-checked only (`rem:asym`, lines 1229–1230).
- **The decoder** is called "verified executable", but its guarantee needs 2^n > 3Kf_0, which no exponent that can be written down satisfies. Lines 1292–1294 say this; the abstract does not.
- **The `#eval` at −5..5** in `Audit5.lean` runs compiled code that the kernel does not check. "Verified" refers to the theorems, not to this evaluation.

**Fix.**
- Mark the limit as checked by hand.
- State the decoder's range in the abstract.
- Optionally say that the evaluation is by compiled code.

## Checked and found correct

**The formal theorem and the thresholds.**
- **`lem:abcmax`:** the closed form of Kf_j (η = 1/(j+3), ⌈64000/η⌉ = 64000(j+3), w_j = 3,200,000(j+3)) and the proof algebra. The quote of `log_radical_bound`, `heightThreshold` and `cutoff` is exact. radical = naturalRadical holds by `rfl`. `Kf_eq`, `heightThreshold_eq` and `abcMax_formal` match.
- **`lem:thresholds` and `abcMax_theoremA`** (N = j+2). The manuscripts' tow_k is the note's T_k.
- **`tab:sizes`:**
  - 6.492, 6.672, 6.977;
  - 9,600,001.585, 12,800,001.585, 19,200,001.585;
  - 2^{2^{2·10^15}}, 2^{2^{3·10^15}}, 2^{2^{5·10^15}}.
- **Other numbers:** θ < 2^{−9,600,000}; the binary-digit counts; T_3(90) < Kf_0 < T_6(2·10^15).

**The manuscripts and the release.**
- The quotes of Theorem A and Section 13.2 of `[oaiabc]`.
- From `[oaivojta]`:
  - d(F) and N^(1), truncated over the whole divisor;
  - the quote of Theorem A, apart from finding 5;
  - Theorem C(i) and its disclaimer.
- The manuscript checksums.

**`sec:oai`.**
- **`thm:two`:** the case a = 0 or b = 0, the refinement for 3K < 2^n, and |w| ∈ {2,4}.
- **Corollaries:**
  - `cor:epsone` (a) to (c). The integer-data Lean forms imply the rational form.
  - `cor:small` (d = 3, 1, 1).
  - `cor:largeH`.
- **The comparison with revision 4:** comparisons (ii) and (iii), H_n and its monotonicity, and `tab:compare`.
- **`rem:asym`:** the identity, the inequality d_j/(n+3j+6) < (n−3)/3, the fourfold-log claim, and the test data between n−2.5 and n−0.5 (both endpoints are attained).
- **`thm:maxbox` and `thm:maxtail`:** both statements, and the proof of `thm:maxtail`.
- **`rem:lower`:** L+o(L), and n ≥ L+2.
- **`thm:decoder`:** soundness for every odd n, the specification, and the recorded evaluation.
- **`thm:rangeI`.**
- **`rem:uniq5`:** about (n/4)·log₂ n digits.
- **`rem:least`:** both paragraphs.

**`thm:N`, all six steps.**
- **Step 1:** the primitive normalisation and the equivalence (x,y) = (x′,y′) ⟺ (α,β) = (γ,δ).
- **Step 2:**
  - the 3-part of the gcd is exactly 3;
  - h(P) ≥ n log m − log 3;
  - N^(1) ≤ log 3 + 4 log m.
- **Step 3:** N_1 = 9 + ⌈2(C+2)/log 2⌉ suffices.
- **Step 4:**
  - the gcd is 1 or 3;
  - m^n ≤ 3Kf_0 or m^{n−6} ≤ 27, so n ≥ 11 suffices;
  - the cases with one, two or more zero entries.
- **Step 5:** the units argument (which gives exactly the three diagonal lines), Riemann–Roch for κ, and the primes of bad reduction.
- **Step 6.**
- The four lines have normal crossings.

**The rest of `sec:hypI`, and the sources.**
- The collision-surface paragraph: S_n is smooth, and of general type for n ≥ 5.
- Poonen's Theorem 1.1 and Remarks 1.2–1.4 and 1.7; the observation attributed to [dug].
- The novelty sources:
  - [mfhmp] Corollary 5.9;
  - [bcg]: no collision of x^7+3y^7 of height below 100;
  - [vol] Section 2;
  - [jb] Section AI2;
  - [ag]: `offLines_height` and `statement_iff_height_bound`.

**The Lean package.**
- **Counts and names:**
  - 49 theorems in `Decode5` (27+19+3) and 44 in `Decode5OAI`;
  - every cited name is declared.
- **Axioms:** 94 `#print axioms` entries, each a subset of the three standard axioms.
- **The OAI library:**
  - 569 files in the closure of `Main.lean`, recomputed;
  - none of them contains `sorry`, `native_decide` or an axiom declaration;
  - `admit` occurs only in comments, and two files contain an `opaque` definition;
  - 572 checksums.
- **The Vojta closure:** 1,328 modules in the closure of `EffectiveVojta.SolverTheorems`, recomputed.
- **The challenge file:** `EffectiveABC.lean` imports only Mathlib, with 6 theorems and 12 definitions.
- **Pins:** the toolchain (v4.34.1) and the Mathlib pin agree with OpenAI's.
- **The fresh-clone log:**
  - commit `888594a`;
  - exit status 0;
  - 569 modules replayed in step 9 and 10 in step 8.

**Unchanged parts.** The revision-4 sections are unchanged. The README counts agree with the note, except for the resource figures (finding 7).

## What could not be checked

- The proofs in the manuscripts.
- **The other Lean formalisations of the release.** Nothing beyond the effective abc theorem was built or audited, in particular `minimal_four_term_exception`, `curve_degree_bound`, `height_bound_on_open`, `solve_correct` and `prescribed_correct`.
  - A text scan of the source closures of `MinimalException` (850 modules) and `Vojta.Main` (1,266 modules) found no `sorry`, `native_decide`, `admit` outside comments, or axiom declaration.
  - That scan is no substitute for a build.
- **The Lean hypotheses of finding 1(b).** I did not check whether `slopeThreshold > 0`, `Pair`, and the identification of `E π D` can be discharged in Lean for (Π, D). Finding 1(b) is argued by hand.
- **Tools not run:** Mathlib was not replayed, and OpenAI's comparator (Linux only) was not run. I ran no Lean command for this review.
- **Earlier announcement:** whether OpenAI announced the release anywhere before the 12 December commit. I checked only the repository.
- **Authors' machine:** resource figures beyond the recorded logs.
- **Literature:** I did not repeat the literature search.
