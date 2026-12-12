# Review of revision 5, second reading (report as returned)

The reviewer returned this report as text on 12 December 2026 at 22:49 UTC; the harness of the
session does not let sub-agents write report files. It is reproduced without change, apart from
the removal of the harness frame and of the indentation that the harness added. Line numbers refer
to `note_reviewed_round2.tex` in this directory; `review5/note_rev5_draft3.tex` is its name in the scratch directory of the session.

---

# Review of revision 5, second reading

12 December 2026. The reviewer is the AI model instance (Claude Opus 5.5) that made the first reading. It continued with the context of that reading, so this is not a fresh-context review, and it is not a review by a human expert.

Line numbers refer to `review5/note_rev5_draft3.tex` (2,596 lines). Paths are relative to these repositories:
- `rev5/...`: the Lean repository [art].
- `lean/...`: openai/math at 0a7d702.
- `experiments/007/README.md`: the working copy of the experiment's README.

## What I read and ran

- **The draft:** draft 3, its PDF and the diff from draft 2. Every hunk lies in the abstract, the introduction or Sections 8 to 15 and the bibliography. Sections 2 to 7 are unchanged.
- **The Lean commits:** d58ce22 and 9c1ccc9 (diff from 888594a), and 665cde0.
  - 665cde0 appeared during this reading. It adds the logs of the fresh-clone run at 9c1ccc9 and changes nothing outside `rev5/logs/`.
- **The runs:**
  - The fresh-clone run at 9c1ccc9 with `OAI_FOUR=1 OAI_REPLAY=1`. The files I was given are identical to those committed in `rev5/logs/fresh_clone_four_2026-12-12/`, apart from local paths.
  - The log of a local run with `OAI_FOUR=1`, which is not committed.
- **Also read:** openai/math at 0a7d702, and `experiments/007/README.md`.
- **Commands I ran:**
  - Small Python scripts:
    - import closures and manifests;
    - a text scan of the 954 files;
    - a check that every Lean name cited in Sections 8 to 10 exists;
    - the size of Δ(1), with exact integers for its inner numbers;
    - a keyword search of every `.tex` file of openai/math and of the text of the twelve PDFs dated 11 December.
  - One read-only GitHub API request: the file of [jb] at the cited commit.
  - One Lean command, the first in either reading. I ran the `lean` binary of the pinned toolchain (4.34.1) on two files of six `#print` commands each, against the compiled files of the fresh-clone run at 9c1ccc9. This was not a build, and nothing was written outside my scratch directory.
- **Not read:** NOTES.md, index.html, VERIFICATION.md.
- **Not checked:** the proofs of the manuscripts, and OpenAI's Lean proofs beyond their axioms and the recorded replay.

## Summary

- **No false theorem.** Theorem 9.2 (`thm:four`) and its proof are correct. I checked every step against the challenge file, including:
  - the reading of places, genus and marks;
  - the finiteness behind r ≥ 1;
  - the estimate with E = Q.
- **First-reading points.** All ten are addressed. Points 3, 5 and 10 leave small residues.
- **Lean and tooling.** These are in order:
  - the new Lean theorems and the attributions in Theorems 8.3, 8.9 and 8.11;
  - step 10 of `verify.sh`, the build-log check and the four-term fetch;
  - the recorded run at 9c1ccc9.
- **One new finding is substantive but minor (N1).** The note says that the route of Theorem 9.2 to (I) also lacks a degree bound, and that Δ(1) is unbounded and not comparable with T_6(421). In fact:
  - Δ is an explicit function, and T_4(181) < Δ(1) < T_4(182).
  - The only missing input is an explicit constant C.
  - The abstract's sentence on what (I) would need is inaccurate for the four-term theorems.
- **One tooling gap (N2).** The four-term comparison does not print the bodies of four data instances. I compared them separately, and they are identical.
- The remaining findings are editorial.

## 1. The ten points of the first reading

| Point | Verdict | Where in draft 3 |
|---|---|---|
| 1. Major: four-term theorems missing | Adequate (residues N1, N3, N8, N9) | 1369–1379, 1500–1613, 1631–1635, 1664–1666, 2200–2207 |
| 2. Date and description of the release | Fixed. history.md is dated 12 December; commit 2c4c41bc at 16:59 UTC, merge 0a7d702 at 17:28 UTC; twelve manuscripts dated 11 December; provenance of `log_radical_bound` | 63–64, 120–123, 944–965, 979–983, 2565–2570 |
| 3. Lean coverage | Fixed. The nine theorems exist with the stated hypotheses (residue N11) | 1111–1115, 1279–1286 |
| 4. Height range | Fixed: 2^{⌊(n−10)/2⌋}, as in `Formal.injective_low_height_formal` | 80, 1328 |
| 5. Running time; prescribed constant | Adequate (residue N10) | 1406–1410, 1635–1641 |
| 6. Three accounts of what was read | Fixed: one list, referred to twice | 1084–1088, 2222, 2266–2267 |
| 7. Resource figures | Fixed. `rev5/logs/README.md` records both runs; the placeholder is still open (N4) | 1074–1075, 1736 |
| 8. `ab_zero_of_u_zero` | Fixed | 1120 |
| 9. Quantifier | Fixed | 89–90, 2246–2249 |
| 10. Abstract mixed hand-checked and Lean results | Mostly fixed (residue N6) | 78–83, 1320–1324 |

## 2. Theorem 9.2 (lines 1500–1592), checked in full

- **Reading of the statements (1509–1531).** Checked against `lean/ComparatorChallenges/MinimalFourTermException.lean`; the description is correct.
  - coords and U, lines 152–156.
  - locus and PlaneCurve (irreducible, lex-monic, meets U), lines 158–164.
  - m is the total degree, line 172.
  - Fn, line 187.
  - Place, lines 218–224.
  - space, ell and genus, lines 235–263.
  - marks, and r as an `ncard`, lines 269 and 289.
  - rad (with `radical`, lines 25–28), lines 282–284.
  - Box, bad and exceptional, lines 292–302.
  - Estimate with cost, lines 312–316 and 17–18.
  - `upper : Estimate c (exceptional c)ᶜ`, line 341.
  - the theorem, lines 378–379.
  - `hgt` is the absolute logarithmic projective height, which is invariant under scaling, so h(x) = h(P).
- **`curve_degree_bound` with k = 1.** `DegreeBound D` requires `Computable D` and, for n ≥ 1 and real c ≥ 1 + 1/n, `totalDegree p ≤ D n` for every p in `bad c`. Its `#print` is in `rev5/logs/fresh_clone_four_2026-12-12/axioms_four.txt`.
  - Its `bad` is the constant compared in step 10, so both theorems concern the same curves.
  - c* = Δ(1) + 2 ≥ 2 gives m ≤ Δ(1) < c*. Correct.
- **r ≥ 1.** Correct.
  - The coordinate functions are non-zero. For example, χ0 = 0 would force p = X0, whose locus misses U.
  - The only data of a `Place` is its order function. So places are exactly the normalised discrete valuations of Fn that are trivial on Q̄, that is, the points of the normalisation, and r counts points.
  - The marks set is finite, so the `ncard` is not the default 0.
  - The marks set is non-empty: Fn has transcendence degree 1, so χ0 or χ1 is non-constant and has a pole.
- **Genus.** Correct.
  - The supremum is bounded by g (Riemann's inequality) and attained when deg > 2g − 2, so it equals g.
  - Each ℓ is finite, so `finrank` is not the default 0.
- **Cases.**
  - g = 1 forces r = 0, a contradiction.
  - g = 0 forces r ≤ 2.
  - The unit argument of Step 5 excludes r = 1 and gives the three lines for r = 2. It applies because p is irreducible over Q̄.
  - Correct.
- **(b).** Correct. It uses Lemma 4.4 for α^n = −3β^n and γ^n = 3β^n; on x1 = −1 it gives α = γ and then β = δ.
- **(c).** Correct.
  - With E = Q, the cost factor is 1 for every u (degree 1, discriminant 1).
  - Only primes dividing 3αβγδ are counted.
  - h ≥ n log m − log 3 by Step 2.
  - The arithmetic is right, and n > 4c* follows from the hypothesis.
- **Zero entries.** Step 4 uses only Lemma 8.1 with j = 0 and Lemma 4.4, and needs exactly n ≥ 11 and 2^n > 3K_0. Correct.
- **Decoding paragraph (1588–1592).** Correct; Theorem 8.8 needs only n ≥ 7.
- **Non-computability (1594–1596).** Correct: C is existential, and `CanCompute` returns only curve equations. See nit N8. The remark on Δ(1) is N1.

## 3. Lean attributions in Theorems 8.3, 8.9 and 8.11

Every cited name exists, with the hypotheses that the note describes. For example:
- `image_odd_explicit_j` and `image_even_explicit_j` assume AbcMax j K, 3K < 2^n, (L+5)(j+2) ≤ n(j+1) and H(z) < 2^L.
- `tailDecode_sound` holds for every odd n, without hypothesis.
- `tailDecode_spec` assumes AbcMax 0 K, 3K < 2^n, n ≥ 2L + 10 and H(z) < 2^L; `Formal.tailDecode_formal` is its instance for Kf_0.

Residue: N11.

## 4. Tooling and runs

- **verify.sh, step 10** (`rev5/verify.sh` lines 140–162): correct.
  - The step runs `AuditFour.lean`, then the axiom check. That check reads lists that span several lines, and it fails if a list is missing or contains anything else, such as `sorryAx`.
  - Then come the build of the challenge library and `compare_challenge.py --four`.
  - Step 9 replays all 954 modules, including the module of both theorems.
- **`rev5/tools/check_build_log5.py`:** safe.
  - It exempts only whole lines of the form "✔ [i/n] Built name (time)".
  - In the run at 9c1ccc9, all 965 "✔" lines match this pattern, and exactly one is exempted: build.txt line 537, the module `…ErrorBounds`.
  - Nit, no action needed: a duration printed in another format would make the check fail, which errs on the safe side.
- **Fetch and manifests:** correct.
  - `rev5/tools/oai_four_manifest.sha256` has 387 entries: 385 Lean files, plus the challenge `.lean` and `.json`. Every sum matches openai/math at 0a7d702.
  - The 385 files are exactly the closure of `Four.MinimalException` minus that of the abc theorem (850 − 465). They are disjoint from the 572 files of the main manifest, and the union has 954 files.
  - A scan of the 954 files, with comments removed, finds:
    - no `sorry`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `axiom` declaration;
    - `admit` only in comments;
    - `opaque` in two files, both in the abc closure.
- **The run at 9c1ccc9:** passed. Its details:
  - exit status 0, from 22:05:19 to 22:21:51 UTC;
  - 959 files fetched and checked;
  - 103 axiom lines (102 theorems and `log_radical_bound`), all within the three standard axioms;
  - 954 modules replayed, and step 10 passed with 55 definitions;
  - 992.86 s, and a maximum RSS of 17,194,860,544 bytes.
  - The logs README describes this run correctly. Its account of the run at d58ce22 that stopped at step 5 cannot be checked, because those logs are not kept.

## 5. New findings

### N1. Minor (substantive; appears in the abstract): the obstacle to (I) through Theorem 9.2 is misidentified

Lines 88–89, 1528–1531, 1596–1598 and 1632–1635; also `experiments/007/README.md` line 15 (item 7).

**What the text says.** One would need "an explicit bound for the degrees of the bad curves"; "we have no bound for Δ(1)"; "we do not know how it compares with T_6(421)". The abstract says that the explicit threshold of (I) would need explicit bounds for the exceptional sets of these theorems.

**What is the case.**
- `curve_degree_bound` is stated for the specific function Δ(k) = `exceptionalDegree 3 4 (HigherAbc.prec 3 k)`. It is a closed expression, defined in three files:
  - `lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/Degree.lean`;
  - `lean/OAI/NumberTheory/ABC/Zero/Statement.lean` (rise, jump);
  - `lean/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/DegreeEstimate.lean` (prec).
- For c*, step (a) determines the exceptional set: it lies in the three lines. So for Theorem 9.2 the exceptional set is not the obstacle, and the degree bound is explicit.

**The size of Δ(1), checked by hand from these definitions, with exact integers for the inner numbers.**
1. The inputs:
   - E = prec 3 1 = 7200;
   - tests 3 4 E = 4,480,842,499,216;
   - dilation 3 E = 1,555,459,207;
   - coarse 3 = 229,582,513;
   - Q = tests · dilation³.
2. N := number 3 4 E = 3^e, with e = 20 + 288,000·(2Q+1)·(coarse 3). So log₂ e ≈ 180.54 and log₂ log₂ N ≈ 181.21.
3. a₀ = unitScale 3 E N ≤ N⁴.
4. rise 3 a = 8·jump^[3] a, with jump a = a(a+1), so a⁸ ≤ rise 3 a ≤ a⁹ for a ≥ 2¹⁰.
5. Hence Δ(1) = (rise 3)^[N] a₀ satisfies 8^N ≤ log₂ Δ(1) ≤ 9^N · 4 log₂ N.
6. So log₂ log₂ log₂ log₂ Δ(1) ≈ 181.21, and T_4(181) < Δ(1) < T_4(182).

**Consequences.**
- T_6(421) = T_4(2^{2^{421}}).
- The term 4c* + (c*+1) log 3 / log 2 is less than 6·T_4(182), which is negligible against T_6(421).
- So Theorem 9.2 gives (I), with its threshold T_6(421), as soon as max(C, 0) ≤ T_6(421)/2 for c = c*.
  - Any u > 0 will do, since the cost factor is 1 for E = Q.
  - n ≥ 11 and 2^n > 3K_0 hold for n ≥ T_6(421) (`Formal.small_of_threshold`).
- The only missing input is an explicit C.

**Proposed fix.**
- **1528–1531:** "states that the function Δ(k) = exceptionalDegree 3 4 (prec 3 k), given by an explicit formula, is computable and that …".
- **1596–1598:** replace "we did not bound Δ(1) … T_6(421)" with the bound T_4(181) < Δ(1) < T_4(182), marked "checked by hand". Add that an explicit C ≤ T_6(421)/2 would give (I).
- **1632–1635:** say that for Theorem 9.2 only an explicit value of C is missing.
- **Abstract, 88–89:** "(I) as stated would follow from Theorem 9.2 with an explicit value of the constant of the four-term inequality, or from Theorem 9.1 with explicit bounds for the exceptional set of Theorem A; the release gives neither."
- **README item 7:** delete "and the degree bound for (a)".
- If this is adopted, update the account of point 5 in `audit/rev5_review/README.md`.

### N2. Minor (tooling; no consequence at the pinned commit): instance bodies are not compared

Files: `rev5/tools/compare_challenge.py` (docstring line 10, `DEFS_FOUR` lines 39–49). Draft lines 1604–1605, 1733–1734 and 1738–1740.

- The `pp.all` output refers by name to four data instances whose bodies are not printed:
  - `Four.instFieldK`;
  - `Four.Curve.instFieldFn`;
  - `Four.Curve.instAlgebraKFn`;
  - `Four.Curve.instAlgebraCoordRingFn`.
- Two Prop instances are not printed either, `Four.instCharZeroK` and `Effective.realCharZero`; for meaning they are irrelevant.
- The docstring says the instances "are not named"; they have generated names.
- Two of the data instances are elaborated by `infer_instance`, which in principle can find different terms in different environments.
- **My check:** I printed all six with `pp.all` from the challenge module and from the solution module. The outputs are byte-identical, 463 lines each, and the source texts are identical:
  - challenge file, lines 146–147 and 193–199;
  - `lean/OAI/NumberTheory/Vojta/Unbounded/Four/AlgebraicClosure.lean`, lines 29–30;
  - `…/Four/Plane/FunctionField.lean`, lines 33–39.
- The other names that the output references without printing them are structure projections and constructors, which the printed structures fix, and `_proof_` constants, which are Props.
- **Fix:** add the four data instances (optionally all six) to `DEFS_FOUR` and correct the docstring. Alternatively, say at 1738–1740 that instance bodies are not compared.

### N3. Minor/editorial: an unnamed file, and an ambiguous "Theorem C"

Lines 1506–1508, and 1617, 1627 and 2208.

- **Which file.** The comment is in `lean/OAI/NumberTheory/Vojta/Unbounded/Four/MinimalExceptionStatement.lean`, which defines the statement as a Prop and points to "Lines 223–239 in Main". The challenge file and the solution module have no such comment.
- **"Not in the repository" is supported.**
  - No `.tex` file of openai/math states a four-term exception.
  - Every manuscript source there is named `main.tex`, so "Main" cannot be identified by name.
  - Lines 215–245 of the Vojta manuscript's `main.tex` state no such theorem.
- **Fix:**
  - Name the file.
  - Say how "not in the repository" was established.
  - Write "(not Theorem C of [oaivojta])", because that theorem is used at 1617 and 2208.
  - Optional: the comments label the abc theorem "Theorem A" of the unreleased "Effective abc and exceptional hypersurfaces for higher sums" (`lean/OAI/NumberTheory/ABC/Effective/Main.lean`), and `sharp_higher_abc` "Theorem B" (`lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean`). This suggests, without establishing it, that "Theorem C" belongs to the same unreleased manuscript.

### N4. Minor (record): placeholders to fill

Lines 1686, 1736, 2489 and 2520; `experiments/007/README.md` line 20.

- **RUNPLACEHOLDER** should give:
  - **The run at 888594a** (`OAI_REPLAY=1`): 601.95 s, maximum RSS 14,703,542,272 bytes, 569 modules replayed.
  - **The run at 9c1ccc9** (`OAI_FOUR=1 OAI_REPLAY=1`): 992.86 s, maximum RSS 17,194,860,544 bytes, 954 modules replayed, all ten checks.
  - **The stopped run at d58ce22**, and why it stopped.
  - **Where the logs are:** `rev5/logs/` at 665cde0.
- **Do not cite the local `OAI_FOUR=1` run as a run "at d58ce22":** its commit line reads a67e7cd, because the changes were not yet committed.
- **REV5COMMIT:** 665cde0 or later. Say that from 9c1ccc9 to 665cde0 only `rev5/logs/` changed.
- **REVIEWPLACEHOLDER:** say that the second reading checked Theorem 9.2 by reading the definitions, not formally. Say that it ran one read-only Lean print command.

### N5. Editorial: lines 63–64

"among them proofs of" should read "among them manuscripts that claim proofs of". They are unrefereed releases.

### N6. Editorial (residue of point 10): lines 78–80

- The decoder's answers are preimages for every odd n (`tailDecode_sound`). Completeness needs, besides 2^n > 3K_0, also n ≥ 2L + 10 and H(z) < 2^L. Say so.
- "uniqueness of the preimages of height below …" should read "uniqueness of the preimage of every value of height below …".

### N7. Editorial: line 87

"gives a computable threshold" should read "would give a computable threshold, if that unrefereed manuscript is correct".

### N8. Nit: line 1596

"the field CanCompute" should read "the second conjunct, CanCompute". Of the two, only `upper` is a field (of `Smallest`).

### N9. Nit: line 1533

The proof also uses Lemma 8.1 (`log_radical_bound`). The text at 1605 and Table 3 say so, but the theorem's title does not; consider adding it.

### N10. Nit (residue of point 5): line 1636

N₁ = 15 with C = 0 holds only if the presented heights are h itself. Step 3 (1445–1449) absorbs a comparison constant into C. Say so, or keep the constant.

### N11. Nit (residue of point 3): lines 1110–1115

"All this holds … for K = Kf_j". The Kf_j forms of `maxform_cancelled_large_n` and `maxform_cancelled_rat` are not stated in Lean; each follows in one line from `abcMax_formal`. Either add two one-line theorems or add "(the other forms by abcMax_formal)".

### N12. Optional

- In Section 10 or around 1064–1067, say that the 385 further files were scanned with the same result. The README says so; the note does not.
- `sharp_higher_abc` (`lean/ComparatorChallenges/SharpHigherABC.lean`) excludes an unspecified hypersurface and gives no degree bound for it, so it is not a route.

## 6. A correction to my first report

My first report said that each of the two routes gives injectivity "by a short hand argument". For the route through `height_bound_on_open` this was a sketch: it needs the identification of E(Π, D) and τ > 0, which I did not check against the Lean definitions. The draft's wording, "might give a third route" (1609–1613), is the right level of claim.

## 7. Recommendation

Publish after correcting N1 (abstract, 1528–1531, 1596–1598, 1632–1635 and README item 7), N3 and N4, and after filling the placeholders.
- **N2:** fix it in the tool, or record it as a limitation.
- **N5–N12:** editorial.

No mathematical error blocks publication. If the bound on Δ(1) is added, mark it "checked by hand". These changes need no further review round.
