# Review of revision 5 before publication

On 12 December 2026, from 20:48:54 to 21:36:05 UTC, a second AI model instance (Claude Opus 5.5),
started with a fresh context and not given the reasoning of the session that wrote revision 5,
reviewed a draft of the note, the Lean package `rev5/` of the repository
[andebians/experiment-007-lean](https://github.com/andebians/experiment-007-lean) and the
repository [openai/math](https://github.com/openai/math) at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`.  It then read the corrections a second time.  These
were reviews by an AI system, not by a human expert.

## Files

| File | Content |
| --- | --- |
| `REPORT.md` | the report of the first reading, unedited (the reviewer returned it as text, and it was saved without change) |
| `REPORT_round2.md` | the report of the second reading, unedited |
| `note_reviewed_round1.tex` | the note as read in the first reading (SHA-256 `fe0e9560b587c68e75e3e07c6df4c6f5f0bb1f2dd3d8066d34da80e17290af28`) |
| `note_reviewed_round2.tex` | the note as read in the second reading (SHA-256 `29e1cd9c9a13e8901d75bd22877110ccd4b4fefd79564ce00ba02ca7d7623e71`) |
| `changes_after_review.diff` | the differences between the form read in the first reading and the published `note.tex` |

## What the reviewer was given

- the draft of the note as above, the PDF built from it, and its difference from revision 4;
- the Lean repository at commit `888594a9c3a4b80b07dfa0ce2094dc6644d5ae7d` with the logs of its
  fresh-clone run, as a local clone, read only;
- the repository openai/math at the pinned commit, as a local clone, read only;
- the public sources of the novelty section.

It built nothing in Lean and ran no Lean command; it ran small Python computations (the numbers of
the note, the import closures of four modules of openai/math, a text scan of two of these
closures).  For the second reading it was given the corrected draft, the new commits of the Lean
repository and the logs of the new runs.

## Result of the first reading

No false theorem.  The reviewer confirmed the numbers that it recomputed, the six steps of
Theorem 9.1, the statements of Section 8 and their Lean counterparts, and the quotes of the
manuscripts.  It recommended revision before publication and made ten points: one major, seven
minor and two editorial.

## The points and what was done

1. **Major: the release's four-term theorems were not mentioned.**  The release contains the Lean
   theorems `minimal_four_term_exception` and `curve_degree_bound` on the plane with the four lines
   behind hypothesis I, and a Lean statement of Theorem B of the companion manuscript
   (`height_bound_on_open`).  *Done.*  The main session checked the reviewer's argument by hand;
   it is now Theorem 9.2 of the note (injectivity of x^n + 3y^n for all odd n above a threshold
   that cannot be computed from the two statements), with a full proof that reads the definitions
   of the challenge file as the classical notions and says so.  Instead of saying that the two
   theorems were not built, as the reviewer proposed, we built them: `rev5/verify.sh` with
   `OAI_FOUR=1` fetches the 385 further files of their import closure (850 files) against a new
   list of SHA-256 sums, compiles them, prints the statements and checks the axioms of both
   theorems (`rev5/AuditFour.lean`), compares the challenge file with the solution module (55
   definitions, identical), and replays all 954 modules with `leanchecker` (step 10 and step 9).
   Section 9 was restructured (four kinds of input); it says that what Theorem 9.1 adds is the
   computability of the threshold; Theorem B is mentioned as a route that we did not pursue and
   whose Lean statement we did not build; Table 3 has two new rows; the abstract, the notice, the
   introduction and Sections 10 to 14 were updated.
2. **Minor: date and description of the release.**  *Done.*  The release is dated 12 December 2026
   (twelve manuscripts dated 11 December 2026); the note says that `log_radical_bound` is sharper
   than Theorem A of the abc manuscript, is stated in neither released manuscript, and that the
   Lean comments attribute its constants to a manuscript that is not in the repository.  Corrected
   also in `README.md`, `NOTES.md`, `index.html` and the READMEs of the Lean repository.
3. **Minor: not every statement of Section 8 had a Lean proof.**  *Done, by adding the proofs.*
   Nine theorems: `explicit_j_bounds`, `image_odd_explicit_j`, `image_even_explicit_j` (value sets
   of bounded height at every level j) and the formal instances `small_preimage_formal_j`,
   `image_odd_formal_j`, `image_even_formal_j`, `maxform_main_case_formal`,
   `maxform_bound_formal`, `maxform_bound_large_n_formal`.  The Lean lists of Theorems 8.3 and
   8.9 were corrected, and the names that hold only for j = 0 are marked.
4. **Minor: the height range in the abstract.**  *Done:* 2^⌊(n−10)/2⌋, as in Lean.
5. **Minor: "running time" overstated the obstruction; the prescribable constant was not
   quoted.**  *Done.*  The note now states that the manuscript allows any integer to be prescribed
   in place of the constant when dim X > 0, at the price of a different exceptional set; with C = 0,
   Step 3 gives N_1 = 15; "What remains of I" is written in terms of explicit bounds for the
   exceptional sets (after the second reading: for Theorem 9.2 only an explicit value of the
   constant C, see N1 below); "Our answer is no" became "we do not obtain I as stated".
6. **Minor: three accounts of what was read.**  *Done:* one list in Section 8 ("What was
   checked"), to which Sections 12 and 13 refer.
7. **Minor: the resource figures.**  *Done:* the note refers to the recorded runs
   (Section 10); `rev5/README.md` and `rev5/verify.sh` no longer give figures of their own and refer
   to `rev5/logs/README.md`.
8. **Editorial: `ab_zero_of_u_zero`.**  *Done:* "forces a = 0 or b = 0 (Lean: …), hence
   a = b = 0".
9. **Minor: wrong quantifier.**  *Done:* "heights and exponents that can both be written down" in
   the abstract; "and" instead of "or" in Section 13.
10. **Editorial: the abstract mixed hand-checked and Lean results.**  *Done:* the limit 1/(n−3) is
    marked as checked by hand; the abstract gives the range of the decoder (2^n > 3𝒦_0, which no
    exponent that can be written down satisfies); the text after Theorem 8.11 says that the
    evaluation in the axiom report is compiled code that the kernel does not check.

Found by the main session after the first reading: the first fresh-clone run with `OAI_FOUR=1`
stopped at step 5, because the check of the build output rejected Lake's success line for
OpenAI's module `…FiniteObstruction.ErrorBounds`, whose name contains the word "error".  The new
check `rev5/tools/check_build_log5.py` exempts exactly the lines of modules built without any
message, and prints them.

## Second reading

From 22:09:55 to 22:49:24 UTC the same instance, now with the context of its first reading (so
this reading is not a fresh-context review), read the corrected draft (`note_reviewed_round2.tex`,
SHA-256 `29e1cd9c9a13e8901d75bd22877110ccd4b4fefd79564ce00ba02ca7d7623e71`), its difference from
the first draft, the Lean commits `d58ce22` and `9c1ccc9`, the logs of a local run and of the
fresh-clone run at `9c1ccc9`, the repository openai/math and the README of the experiment.
Besides small Python computations it ran one read-only Lean command: six `#print` commands
against the compiled files of the run at `9c1ccc9`. Its report is `REPORT_round2.md`.

It found no false theorem. It checked Theorem 9.2 and its proof against the definitions of the
challenge file, by reading, not formally, and found them correct; it found all ten points of the
first reading addressed (points 3, 5 and 10 with small residues), and it made twelve new points.

| Point | Content | What was done |
| --- | --- | --- |
| N1 (minor, substantive) | The degree bound Δ of `curve_degree_bound` is an explicit function, with T_4(181) < Δ(1) < T_4(182); for Theorem 9.2 only an explicit value of the constant C is missing, and the abstract misstated the obstacle. | *Done.* The main session checked the bound by reading the definitions (`exceptionalDegree`, `rise`, `jump`, `prec`) and computing the inner numbers exactly. Section 9 now gives the formula and the bound, marked as checked by hand, and says that an explicit value C ≤ T_6(421)/2 would give I as stated; the abstract, "What remains of I", the README, the page and the Lean README say the same. |
| N2 (minor, tooling) | The four-term comparison did not print the bodies of four data instances (and two Prop instances) to which the printed definitions refer by name. | *Done in the tool.* `tools/compare_challenge.py --four` now prints and compares the six instances as well (55 definitions, 6 instances, 1 theorem; identical). |
| N3 (minor) | The file that calls the statement "Theorem C" was not named; "not in the repository" was not substantiated; "Theorem C" was ambiguous. | *Done.* The note names `MinimalExceptionStatement.lean`, says "not Theorem C of" the Vojta manuscript, says how the twelve manuscripts were searched and that all their sources are named `main.tex`, and adds that comments of the release attribute a Theorem A and a Theorem B to an unreleased manuscript, which suggests but does not show where this Theorem C belongs. |
| N4 (record) | Placeholders to fill; the local run must not be cited as a run at `d58ce22`. | *Done.* The run paragraph gives all three fresh-clone runs and the stopped attempt; the local run is not cited by commit; the commits and the review paragraph are filled in. |
| N5 (editorial) | "among them proofs of" | *Done:* "manuscripts that claim proofs of". |
| N6 (editorial) | The range of the decoder; "uniqueness of the preimages of height below". | *Done:* the abstract says that the answers are preimages for every odd n and all the preimages when moreover 2^n > 3𝒦_0 and H < 2^⌊(n−10)/2⌋, and "the preimage of every value of height below". |
| N7 (editorial) | "gives a computable threshold" | *Done:* "would give a computable threshold, if that unrefereed manuscript is correct", also in the introduction. |
| N8 (nit) | "the field CanCompute" | *Done:* "the second conjunct of the first theorem, CanCompute". |
| N9 (nit) | The title of Theorem 9.2 omits Lemma 8.1. | *Done.* |
| N10 (nit) | N_1 = 15 with C = 0 needs the heights to be presented as h itself. | *Done:* said so. |
| N11 (nit) | Two forms at K = 𝒦_j were not stated in Lean. | *Done, by proofs:* `maxform_cancelled_large_n_formal` and `maxform_cancelled_rat_formal` (104 theorems). |
| N12 (optional) | The scan of the 385 further files is not in the note; `sharp_higher_abc` is no route. | *Done:* both added to the note. |

The reviewer also corrected its first report: the route through `height_bound_on_open` was a
sketch, and the note's wording ("might give a third route") is the right level of claim. The
note keeps that wording.

The Lean changes were made in commit `b091ecf4717760ae0fb43c9f8673895018ae0b1f` and checked by a
third run of `rev5/verify.sh` in a fresh clone (see `lean/rev5/logs/README.md`). There was no
third reading.

`changes_after_review.diff` shows all changes of the note after the first reading, that is, from
`note_reviewed_round1.tex` to the published `note.tex`.
