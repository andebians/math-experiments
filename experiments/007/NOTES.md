# Research log of revision 2

Experiment 007, "A Conditional Height Bound for Preimages of (x, y) ↦ x^n + 3y^n" (title of revision 1: "Conditional Effective Decoding of Rational Polynomial Injections"). This log was written by the AI system that produced revision 2 (Claude Fable 5.2, `claude-fable-5-2`, in Claude Code). It records what was done, in which order, what failed, and what was not verified. All times are UTC. Nothing in this log has been reviewed by a human expert.

The mathematics is in [note.pdf](note.pdf). The short summary is in [README.md](README.md). The status of each group of statements is in [index.html](index.html).

**Revision 3 (9 December 2026).** Revision 3 is a check of revision 2 after its publication, with corrections. Its record is [VERIFICATION.md](VERIFICATION.md) and section 9 below. Sections 1 to 8 are the log of revision 2; where a statement there is out of date, a note in square brackets says so.

**Revision 4 (10 December 2026).** Revision 4 answers the review of the archive certXiv. The Lean development moved to the repository [andebians/experiment-007-lean](https://github.com/andebians/experiment-007-lean), of which `lean/` is now a copy. Its log is section 10 below. The section "Reproduction" was rewritten for revision 4. Where sections 1 to 9 describe files under `lean/` that no longer exist there (for example `lean/tools/offline_clean_rebuild.sh`) or that have changed (for example `lean/verify.sh` and `lean/tools/test_verify_cases.sh`), those files can be read in the repository history, at commit `0fa68d6e1923998b9ceea402be69581bb25a891e2b9e91d68c8d35d8f2126a14`.

**Revision 5 (12 December 2026).** Revision 5 uses the formal effective abc theorem that OpenAI released on 12 December 2026, with manuscripts dated 11 December 2026. Its Lean files are in the new directory `rev5/` of the repository [andebians/experiment-007-lean](https://github.com/andebians/experiment-007-lean); `lean/` is a copy of that repository at the commit named in section 11, and `lean/rev5/` holds the new package. Its log is section 11 below. Sections 1 to 10 are unchanged; they describe revisions 2 to 4.

## 1. Starting point

Revision 1 (8 December 2026) consisted of a Markdown note (the old `README.md`), a Lean draft (`code/Domino.lean`; it does not compile and is kept only as the record of revision 1), a test program (`code/check.py`) and an inventory of the 41 announced statements (`audit.md`). Its main statement was: under the announced abc statement A, every rational solution of x^n + 3y^n = z with n ≥ 7 satisfies M^(n−6) ≤ 27 · T_3(90) · H^6. Its status line said that the Lean draft was unchecked.

The task of revision 2 was to audit revision 1, to correct it, to sharpen it where a short argument allows, and to check everything in Lean. The two announced statements A and I had to remain explicit hypotheses of every theorem.

## 2. What was done, in order

Times on 8 December 2026 unless a date is given.

1. **About 22:35 to 23:10, audit of revision 1.**
   - The Proposition of revision 1 was derived again by hand. It is correct.
   - `code/Domino.lean` was compiled against the pinned mirror. It does not compile (two errors, see section 3) and is kept only as the record of revision 1. Only its theorem `unique_decode`, an instance of I, is accepted.
   - The Proposition of revision 1 was formalised as it stands (`lean/Decode/Height.lean`, theorems `height_bound_int`, `height_bound_of_abc`, `height_bound_rat`). The first version of the file had nine errors; they were fixed in two rounds (22:53 to 22:55).
   - Two research sub-agents of the AI system checked the status of the announcement and the literature (22:37 to 22:45, sections 4 and 5).
   - A sharper bound was found by hand: remove the factors that are common to all three terms before applying abc. A first test program, `code/check_improved.py`, tested the structural claims of this argument on 17,836 cases.
2. **About 23:15 to 23:36, formalisation of the new statements.**
   - `lean/Decode/Sharp.lean` (the sharp bound for every level j of A; compiled at 23:24), `lean/Decode/Decoding.lean` (finite boxes, uniqueness under I; 23:26), `lean/Decode/SharpReal.lean` and `lean/Decode/Tail.lean` (real exponents, constant tail; 23:30), then the cancelled form for general j, the boxes for n ≥ 4 and the explicit tail threshold (23:35).
3. **About 23:28 to 23:49, checks.**
   - Tools: `lean/tools/gen_audit.py` writes `lean/Decode/Audit.lean`, which prints the axioms of every theorem; `lean/tools/check_axioms.py` checks the output; `lean/tools/scan_forbidden.py` scans the sources; `lean/verify.sh` runs everything; `lean/tools/offline_clean_rebuild.sh` runs it in a fresh directory.
   - `check_axioms.py` was tested on two altered copies of the report, one with `sorryAx` inserted and one with a line removed. It rejected both.
   - Clean rebuild, three runs. The first (23:37) built everything, but its kernel replay step failed because the replay program had been given a namespace instead of module names (section 3). The second (23:42 to 23:45) passed with 64 theorems. One more theorem was then added, and the third run (23:46:45 to 23:48:55) passed with 65 theorems. That run was superseded by a fourth one after the referee's report (item 6).
   - `code/check_sharp.py` was written and run (47,915 tuples).
4. **23:32 and 23:47, upstream checks** (section 4).
5. **About 23:50 on 8 December to 00:30 on 9 December, writing.** The note, the README, the experiment page and this log were written. Three statements of the note that are not in Lean were added to `code/check_sharp.py` (the checks marked V, U and N2 in its header). The compile log of `code/Domino.lean` (the draft of revision 1, which does not compile and is kept only as a record) was produced again at 00:00 with a command that a reader can repeat. The upstream state was checked again (00:02 to 00:27, sections 4 and 5).
6. **9 December, about 00:28 to 00:50, referee round.** A second AI model instance had acted as referee between about 23:50 and 00:27. It worked from the Lean package and from a written summary of the statements and proofs; it did not read the final text of the note. It reported no error in the theorems, two gaps in the prose and eight minor points. Each point was checked before the text was changed; the record is at the top of [audit.md](audit.md). What changed:
   - Two theorems were added to `lean/Decode/Tail.lean`: `preimage_unique_tail` (the corollary proposed by the referee: in the tail the preimage is unique under A alone, for odd n) and `preimage_unique_tail_explicit` (the same with the explicit threshold). One comment in `lean/Decode/Decoding.lean` now says that `searchBound` is a bound and not a procedure. Both files compiled at the first attempt (00:33).
   - Fourth clean rebuild, 00:34:10 to 00:36:07: passed, with 67 theorems. Its log is `lean/logs/clean_rebuild_rev2_2026-12-09.log`, and the axiom report of that run is `lean/logs/axioms_rev2_2026-12-09.log`. The Lean sources in this directory have the SHA-256 values listed in that log. `check_axioms.py` was tested again on two altered copies of the new report and rejected both.
   - The note: new Theorem 6.6 and Remarks 5.6 and 6.3; the statements on the tail say that they concern values of bounded height; step 3 of the hand proof states the pairwise coprimality; the paragraphs on Cornelissen, Poonen and Faltings were rewritten or added; the title was changed.
   - For the literature points, Proposition 8 and Remarque 10 of Cornelissen's note (a scanned copy on the author's web page) and the introduction of Poonen's paper were read at first hand (00:34 to 00:37).
   - A separate short run confirmed one numerical finding of the referee on a smaller range: with the constant replaced by 1, none of the three final inequalities is violated on the 9,583 primitive triples with |a|, |b|, q ≤ 7 and 2 ≤ n ≤ 8.

## 3. What failed, and what was dropped

- **The Lean draft of revision 1 does not compile.** `code/Domino.lean`, line 15: the tactic `change` fails, because the instantiated hypothesis contains the natural number 0 cast to the real numbers where the draft wrote the real number 0. Line 35: the lemma `mul_le_mul_right` is used as an equivalence, which it is not in this version of Mathlib. Compiler output: `logs/domino_compile.log`. The file is kept unchanged, only as the record of revision 1.
- **First formalisation attempt.** A `simp` call tried to evaluate the constant T_3(90) and stopped at the recursion limit. The constant is now never evaluated: the proofs use only `tower (h+1) x = 2 ^ tower h x` and `1 ≤ tower 3 x`.
- **First clean rebuild.** The kernel replay program `leanchecker` was called with the namespace `Decode007`. It expects module names and stopped with "Could not find any oleans". The call now names the five modules. The build and the axiom report of that run were fine.
- **The sharp inequality is false for u = 0.** In the form with the factor |u| the right-hand side is 0 when z = 0, while the left-hand side is 1. So that form has the hypothesis u ≠ 0 (z ≠ 0), and the form with H^(j+2) is the one that holds for all z.
- **n = 1.** For n = 1 the case z = 0 has solutions with large M, for example (a, b, q) = (−3, 1, 1). So the step of the proof that treats z = 0 needs n ≥ 2, and the Lean theorems assume n ≥ 2. This is not a restriction of validity: for n ≤ 3 the inequalities are trivially true, and they have content only from n = 4 on. The main case of the proof works for n ≥ 1 and is proved in Lean in that generality (`sharp_main_case`).
- **Withdrawn.** The words "polynomial time" of revision 1. The inequality behind that item is now a theorem (`preimage_lt_two_pow`); no statement on running times is made. The title of revision 1 was given up as well, because the note contains no algorithm.
- **A summary sentence that was false.** A draft summary said that for very large exponents the image is a fixed finite set. The image is infinite for every n. [Revision 4: for every n ≥ 1; for n = 0 the map is the constant 4, with 0^0 = 1 as in Lean.] The theorems say: a number of height below 2^L is a value if and only if it is one of −4, …, 4 (n odd) or 0, 1, 3, 4 (n even), once n ≥ 10 + T_2(90) + 2L. The referee found this; the published texts use the correct form.
- **Not attempted.** Optimality of the exponents; the case n = 3; other coefficients than 3; a derivation of I from other statements; a formalisation of the unconditional restricted case (section 7 of the note).

## 4. Upstream status: what was checked, and when

Result: as far as these checks show, neither A nor I has a published proof, and neither has been withdrawn or corrected.

| Time | How | What |
|---|---|---|
| 8 Dec, 22:37 to 22:45 | research sub-agent, not opened again by the main system unless listed below | The announcement (posted 7 December 2026, 23:21:05, by the account `__alpoge__`; read through a third-party interface) says that proofs will "be out soon" and gives no date. No arXiv submission of December 2026 by its author was listed. The thread on the Lean Zulip chat about the announcement (57 messages, 8 December 00:05 to 22:04) contained no report that a file is false, vacuous or mis-stated, and the remark that there are no Lean proofs yet. |
| 8 Dec, 23:32 | directly | Mirror: `main` at the pinned commit `cf33598912f22fb27710f3dc09dba2623aa1c0af`. Archive: 69,913 bytes, SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`. |
| 8 Dec, 23:47 | directly | The archive was unpacked and compared with the mirror at the pinned commit: its 41 files are identical to the files in `Statements/` of the mirror. |
| 9 Dec, 00:02 | directly | Mirror: `main` still at the pinned commit; last push 8 December 00:58; no issue and no pull request, open or closed. Archive: size and SHA-256 unchanged. |
| 9 Dec, 00:05 and 00:18 | automated page reader, then a search in the page source | The description "Alpöge's 41 Lean files described" (Draft 0.5, 7 December 2026; its author line names three AI systems). The reader saw the first 100,000 of 107,062 characters. The description says that the archive contains no proofs. It reports no statement that is evidently false or evidently vacuous, and says that this was not checked systematically. It says that the statement of `FueterPolyaExplicit.lean` is not the conjecture of Fueter and Pólya. |
| 9 Dec, 00:05 | one web search | No report that proofs had been released. This is weak evidence. |
| 9 Dec, 00:22 | directly | Mirror: `main` still at the pinned commit. |
| 9 Dec, 00:26 | directly | MathOverflow question 518514 on the abc statement: the question, its one answer and the comments displayed by default were read; twelve further comments were not. No claim that the statement is false or mis-stated. The answer applies the announced abc statement to the Fermat equation (section 5). |

Not read: replies to the announcement, the static archive of the Zulip chat, a report in PDF form that was mentioned there, other forums.

The two statement files were read again in full for this revision. In the abc statement the exponent 1/(n+1) is a quotient of real numbers, and the constant is the natural number `tower 3 (12 * n + 90)` cast to the real numbers. The other 39 files were not read again.

## 5. Prior work and third-party repositories

Verdict on novelty: low. The height bound is the routine three-term abc computation for a Fermat-type equation with coefficients.

- **Literature** (research sub-agent, 8 December; opened again only where stated). Cornelissen (C. R. Acad. Sci. Paris 328 (1999), 3–8) and Poonen (arXiv:0902.3961) were read in full by the sub-agent; in Granville and Tucker (Notices AMS 49 (2002)) the quoted fact was looked up. Of Hirvensalo (Theoret. Comput. Sci. 1082 (2026), 116158) only the abstract and the reference list were seen. The bibliographic data of Cornelissen, Poonen and Hirvensalo were compared with public catalogues on 9 December at 00:04. The reference to Granville and Tucker was not compared again. On 9 December (00:34 to 00:37) Proposition 8 and Remarque 10 of Cornelissen's note and the introduction of Poonen's paper with its Remarks 1.2 to 1.8 were read at first hand. Cornelissen's proved result is over function fields, under side conditions on the exponent and on t; his remark on x^N + 3y^N over ℚ is one sentence without proof. Poonen proves an existence statement under the Bombieri–Lang conjecture and constructs no polynomial. The remark of the note on Faltings's theorem (finiteness of the set of preimages for n ≥ 4 without any hypothesis) is stated from general knowledge; the bibliographic data of Faltings's paper were compared with a public catalogue, and the paper of Elkies cited there was not read.
- **MathOverflow question 518514** (read directly, 9 December 00:26). Its answer, posted on 8 December 2026 and edited later that day, applies the announced abc statement to x^n + y^n = z^n and obtains (xyz)^(n−6) ≤ 2^(3·2^2^90). This is the same computation without coefficients. It was posted on the day of revision 1; we do not know which was first, and the question is of no importance for a routine computation.
- **Repository `cghart/alpoge-statements-audit`**, commit `56cbe4c897d6823a2f079928dbbe43e31e00bd84` (8 December 2026; 77 Lean files; toolchain v4.36.0). Read: the README file, the files that contain derivations of I, and text searches over all Lean files. Not built, so its own claim to be free of `sorry` is not confirmed here. Findings: it contains derivations of I from other announced statements (`fueterPolyaExplicit_of_effectiveSubspace : EffectiveSubspace.Statement → FueterPolyaExplicit.Statement` in `Reductions/Diophantine/SubspaceToFueterPolya.lean`, and a statement with an existential threshold from `FourTermEquation.Statement` in `Reductions/Diophantine/FueterPolya.lean`). No file combines the abc statement with the polynomial x^n + 3y^n; we found no bound for preimages and no statement on membership in the image. Its head was still at this commit on 9 December at 00:22.
- **Repository `antoine-olivier/alpoge-statements-audit`**, commit `b97ae5f5fcf3f70b278a3c9c53ccc676523cff36` (8 December 2026; 20 Lean files). Found on 9 December at 00:22 through the page of experiment 008 of this archive. Read (00:23 to 00:27): the README file, the passages of its audit reports on the two statements, its Lean file on I, and a text search over all Lean files. Not built. It is an audit of the 41 files. It reports that all 41 files compile, each with one `sorry`, and that it found no statement that is void because of a convention of Mathlib. Its file on I states that I becomes false without "n odd", and without the lower bound on n: (−39)^3 + 3·5^3 = (−36)^3 + 3·(−16)^3 = −58944. We checked this equality by hand. The polynomial occurs in no other Lean file of that repository.

The searches were not exhaustive. "Not found" is not a claim of priority.

## Reproduction

All commands are run from the directory of this experiment.

**Revision 5.** With `elan`, `git`, `python3` and a network connection:

    (cd lean/rev5 && ./verify.sh)                            # fetches the pinned files of openai/math, builds, checks; steps 1 to 8
    (cd lean/rev5 && OAI_REPLAY=1 ./verify.sh)               # also replays the 569 modules of OpenAI's proof (step 9)
    (cd lean/rev5 && OAI_FOUR=1 OAI_REPLAY=1 ./verify.sh)    # also the two four-term theorems (step 10); replays 954 modules

The run of item 5 of section 11 took 601.95 seconds with an empty Mathlib cache and `OAI_REPLAY=1`; afterwards `.lake/` took 8.9 GiB. The run of item 14 (the final files, with `OAI_FOUR=1` and `OAI_REPLAY=1`) took 971.65 seconds with an empty Mathlib cache, with a maximum resident set size of 15,413,723,136 bytes; afterwards `.lake/` took 9.8 GiB. Exit status 0 with `== done: all checks passed ==` means success; the script stops with exit status 1 at the first check that fails. The test program alone: `python3 lean/rev5/code/check_maxform.py` (Python 3, standard library, a few seconds; output as in `lean/rev5/expected/check_maxform_output.txt`). The rest of this section describes revisions 2 to 4.

[Revision 4: this section describes the files of revision 4. The reproduction paths of revisions 2 and 3, among them `lean/tools/offline_clean_rebuild.sh`, are in the repository history, at commit `0fa68d6e1923998b9ceea402be69581bb25a891e2b9e91d68c8d35d8f2126a14`.]

**Lean, full check with downloads.** Run for revision 4 on 10 December 2026, in a fresh clone of the repository experiment-007-lean with an empty Mathlib cache (`lean/logs/verify_fresh_clone_2026-12-10.log`; 174 seconds; afterwards `.lake/` took 7.6 GiB and the cache 440 MiB), and again, at a later commit of the repository, in 190 seconds (`lean/logs/second_run_2026-12-10/verify.log`). It needs `elan`, `git`, `python3` and a network connection, and it downloads the pinned dependencies and the prebuilt Mathlib files.

    cd lean && ./verify.sh

The script prints its environment and the SHA-256 of the sources, and then makes nine checks.
1. It scans the Lean sources for forbidden constructs.
2. It checks that the generated files `Decode/Audit.lean`, `DecodeUpstream/Audit.lean` and `DecodeUpstream/Bridge.lean` are up to date.
3. It runs the numerical tests.
After these it fetches the dependencies and the Mathlib cache.
4. It checks the pins.
5. It builds the default library `Decode` and checks the output.
6. It checks the axiom report of `Decode`.
7. It builds the library `DecodeUpstream` and checks the output.
8. It checks the axiom report of the bridge and compares it with revision 2.
9. It replays seven compiled modules with `leanchecker`.

It stops with exit status 1 at the first check that fails, also when `leanchecker` cannot be run. The lines `leanchecker: OK` and `== done: all checks passed ==` with exit status 0 mean success. In the build of `DecodeUpstream` Lean warns that the two announced theorems `statement` use `sorry`. These theorems are not used, and the build of the default library does not compile them.

**The Python checks of the replay of certXiv** (declared in `lean/certxiv.json`; standard library only):

    python3 lean/verify_generated.py    # the generated files are up to date
    python3 lean/verify_numerics.py     # the four test programs print their recorded output

**The Lean draft of revision 1** does not compile, as recorded in `logs/domino_compile.log`, and is kept only as the record of revision 1. To compile it, run `cd lean && lake env lean ../code/Domino.lean` after the full check. [Revision 4: the draft imports the announced files, which the default build no longer compiles, so run `lake build DecodeUpstream` first; `verify.sh` does this.]

**Python** (Python 3, standard library only; tested with Python 3.15.2):

    python3 code/check_sharp.py       # about 2 s; output as in logs/check_sharp_output.txt
    python3 code/check_improved.py    # under 1 s; output as in logs/check_improved_output.txt
    python3 code/check.py             # under 1 s; program of revision 1, unchanged; output as in logs/check_output.txt
    python3 code/check_uniqueness.py  # about 5 s; added in revision 3; output as in logs/check_uniqueness_output.txt

`check_sharp.py` prints `all assertions passed` and then counters, among them `main: 42980` (tuples in the main case), `u0: 35`, `a0: 2450`, `b0: 2450`, `U: 27210` (cases of the unconditional restricted case).

**PDF**: `tectonic note.tex` (Tectonic 0.17.0).

**Checksums**: `shasum -a 256 -c SHA256SUMS`.

## 7. What was not verified

1. The download path of `lean/verify.sh` (`lake exe cache get` in a fresh clone) was not run. [Revision 3: it has now been run twice, see section 9.] Only the path through `tools/offline_clean_rebuild.sh` was run. In that run the mirror was cloned from its public address; Mathlib and the other dependencies came from a local checkout, at the pinned revisions and with clean working trees, with their prebuilt compiled files. Mathlib was not recompiled.
2. The kernel replay covers the declarations of the five modules on top of their imports. The option that replays everything, Mathlib included, from an empty environment was not used. No independent checker was run.
3. One platform only (macOS, arm64).
4. Whether A and I are true. Whether the announced Lean statements express the classical statements after which their files are named. The 39 announced files that are not used here.
5. `audit.md` (the inventory of the 41 files and the table of possible applications, written for revision 1) was not audited again.
6. The unconditional restricted case, the remark on n = 2 and the trivial converse bound are checked by hand and tested on small cases; they are not in Lean. The remark on Faltings's theorem is not in Lean and was not tested. No algorithm and no statement on running times is formalised or claimed.
7. The papers of Hirvensalo and of Elkies were not read. The two third-party repositories were read and not built. The facts about the literature, the announcement and the Zulip thread come from research sub-agents and were not opened again, except where sections 4 and 5 say "directly" or "at first hand".
8. The test programs cover small ranges. They cannot test A, and they say nothing about its constants: no final inequality fails in these ranges when the constant is replaced by 1. The referee's programs are not part of this directory.
9. The referee did not read the final text of the note, the README or the experiment page. The changes made after its report were not refereed again by us.
10. No human has reviewed the proofs, the Lean statements, or this log.

## 8. Files

[Revision 4: this table describes the files of revisions 2 and 3. The files of revision 4 are listed in section 10.]

| File | Content |
|---|---|
| `note.tex`, `note.pdf` | The research note of revision 2. [Revision 3: now the note of revision 3; the note of revision 2 is in the repository history.] |
| `README.md`, `index.html` | Summary and experiment page. |
| `audit.md` | Inventory of the 41 announced statements, written for revision 1; a dated note and the record of the referee's report were added at the top, the rest is unchanged and was not audited again. |
| `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` | Lean package; the mirror of the announced statements is required at the pinned commit. |
| `lean/Decode.lean` | Root module. |
| `lean/Decode/Height.lean` | The bound of revision 1, M^(n−6) ≤ 27 · T_3(90) · H^6, proved from A; auxiliary lemmas. |
| `lean/Decode/Sharp.lean` | The sharp bound for every level j of A; the corollaries with 9 · T_3(90) · H^2 and 243 · T_3(126)^4 · H^5. |
| `lean/Decode/SharpReal.lean` | The sharp bound with real exponents. |
| `lean/Decode/Decoding.lean` | Primitive representations, finite boxes, uniqueness under I. |
| `lean/Decode/Tail.lean` | The constant tail, the explicit threshold, uniqueness in the tail under A alone, the inequality behind the withdrawn "promise regime". |
| `lean/Decode/Audit.lean` | Generated file: `#print axioms` for all 67 theorems, `#check` for the main ones. |
| `lean/verify.sh`, `lean/tools/` | Check script; clean rebuild script; generator and checker of the axiom report; source scan. |
| `lean/logs/clean_rebuild_rev2_2026-12-09.log` | Log of the clean rebuild, with the SHA-256 values of the sources. |
| `lean/logs/axioms_rev2_2026-12-09.log` | Output of `Decode/Audit.lean` in that run: axioms, the definitions of A and I as printed by Lean, the statements of the main theorems. |
| `lean/logs/verify_rev2_fresh_clone_2026-12-09.log`, `lean/logs/verify_rev2_fresh_clone_empty_cache_2026-12-09.log` | Revision 3: output of `lean/verify.sh` in two fresh clones, the second with an empty Mathlib cache. |
| `lean/tools/test_verify_cases.sh`, `lean/logs/test_verify_cases_2026-12-09.log`, `lean/logs/test_verify_cases_previous_2026-12-09.log`, `lean/logs/verify_technical_correction_2026-12-09.log` (with `_clone.txt` and `_time.txt`) | Technical correction of 9 December 2026: test of `lean/verify.sh` in three cases (corrected and previous version); run of the corrected script in a fresh clone with an empty Mathlib cache. |
| `code/check_uniqueness.py`, `logs/check_uniqueness_output.txt` | Revision 3: brute-force test of Remark 6.9(i) of the note, and its output. |
| `VERIFICATION.md` | Revision 3: report of the check after publication. |
| `code/check_sharp.py`, `logs/check_sharp_output.txt` | Test of the exact inequalities and of every step of the proof on small cases; output. |
| `code/check_improved.py`, `logs/check_improved_output.txt` | First test of the sharper argument; output. |
| `code/check.py`, `logs/check_output.txt` | Test program of revision 1, unchanged; output. |
| `code/Domino.lean`, `logs/domino_compile.log` | Lean draft of revision 1, unchanged. It does not compile and is kept only as the record of revision 1; compiler output. |
| `SHA256SUMS` | SHA-256 of every file of this directory except itself. |

## 9. Revision 3: check after publication

Made on 9 December 2026 by Claude Opus 5.5 (`claude-opus-5-5`) in the Claude Code session that had produced revision 2 with Claude Fable 5.2, at the request of the human researcher to check the experiment from a fresh checkout. This check had the earlier context of the session and is not independent of the authoring process. Times UTC. The full record is [VERIFICATION.md](VERIFICATION.md).

1. **06:22, fresh clone.** The public repository was cloned into an empty directory (`main` at `b97f8493c11cb5be8c7c5156227e832cf079dc82de6cdd754c4923a63527d3bd`; experiment 007 as in commit `18ceec10980ef9184a580f830072277d0780cdccade47d56e0b9fd176f69a26d`). `shasum -a 256 -c SHA256SUMS` passed for all 31 files.
2. **06:22, test programs.** `check_sharp.py`, `check_improved.py` and `check.py` were run in the clone; their outputs agree byte for byte with the files in `logs/`.
3. **06:22:35 to 06:24:51, first run of `lean/verify.sh`** in the clone: passed. All git dependencies were cloned from their public addresses; the prebuilt Mathlib files came from a cache directory that existed on the machine.
4. **06:27:40 to 06:30:00, second run of `lean/verify.sh`** in a second new clone, with an empty Mathlib cache directory (`MATHLIB_CACHE_DIR`): passed; all 8,690 prebuilt Mathlib files were downloaded from the public Mathlib cache. A first attempt to start this run failed before the script started, because of a syntax error in the calling shell command.
5. **Comparison of the note with the Lean statements** and of Section 2 of the note with the two statement files: they agree. The question which uniqueness follows from A alone led to a false sentence of revision 2 (section 10 of the note and the README): it said that three-term abc gives uniqueness of the preimage only for z of height small compared with 2^(n/2). A short argument (Remark 6.9 of the note) shows that A gives uniqueness for odd n whenever 2^(n−6) · B(z)^2 ≤ n^(n−6), which allows much larger heights. It was found by hand and tested with a draft program from about 06:27; the draft became `code/check_uniqueness.py`. In its first version the summary line printed the largest tested exponent instead of the largest exponent with a coincidence (the assertions were not affected); this was corrected before the recorded run, whose output is `logs/check_uniqueness_output.txt`.
6. **06:32, upstream.** Through the GitHub API: the mirror was still at the pinned commit (last push 8 December 00:58), with no issue and no pull request.
7. **Corrections** (from about 06:33): the note (new Remark 6.9; corrected sentences in the abstract, the introduction, Remark 5.6, Sections 8, 10, 11, 12 and 13, and the date), the README, the experiment page and this log. The list is in section 5 of [VERIFICATION.md](VERIFICATION.md). The Lean package, the three test programs of revision 2 and their outputs, and `audit.md` are unchanged.
8. **About 06:38 to 06:52, review.** A second AI model instance, started with a fresh context and given the changed note, its difference from revision 2, the Lean files and the new test program, read the corrections. It found no mathematical error and made nine points on references, consistency and wording in the note and three outside it, among them that `lean/verify.sh` exits with status 0 when `leanchecker` is missing. All were addressed. About 06:56 to 07:10 the same instance read the changed texts a second time: no mathematical error, all points addressed, eight further small points on accuracy and consistency, which were addressed before publication without a third reading (section 6 of [VERIFICATION.md](VERIFICATION.md)).

## 10. Revision 4: answer to the review of certXiv

Made on 10 December 2026 by Claude Opus 5.5 (`claude-opus-5-5`) in a new Claude Code session, started for this task. Times UTC.

1. **Starting point.** Revision 3 was submitted to the archive certXiv on 9 December 2026 at 23:16 (record certxiv:2612.00058), with the repository [andebians/experiment-007-lean](https://github.com/andebians/experiment-007-lean) at commit `37ec772633a6139cc1a13357dd0aa7dbc9a281b6` (made at 23:08). That commit held the Lean sources and the build files of revision 3, without the scripts and the logs.
   - **The review** (23:50, by an AI model, verdict "Conditional — Major Revisions Needed (50–69)") found no material gap in the conditional theorems and asked for these changes:
     - the comparison with Granville and Tucker omitted the normalisation with constant 1, and certXiv's resolver had attached the DOI of an unrelated article to this reference;
     - the note read Poonen's Remark 1.3 as a necessary condition;
     - the claim that the image is infinite "for every n" is false for n = 0;
     - some statements confused infeasibility with the absence of an algorithm;
     - the abstract described I as needed for larger inputs;
     - the abstract held revision history;
     - the statements on the runs of `lean/verify.sh` were not reconciled by date and source revision;
     - several references could not be checked;
     - the repository contained neither the logs nor the scripts.
   - **The replay of that commit by certXiv** (job-6ca3c12003a6) failed. `lake build` succeeded, but Lean reported the two announced theorems `statement` as declarations that use `sorry`, and no Python check was declared.
2. **From about 00:01, the documentation of certXiv** was read: its replay rules, the manifest `certxiv.json`, and the sandbox of the Python checks (Python 3.12, no network, read-only, 512 MB).
3. **Until 00:31, the Lean package was restructured** (commit `a1e013a7d8e3edc55eef858a852ca7c7496526e7`, 00:31:53).
   - The default library `Decode` imports only Mathlib. It states A and I in `Decode/Hypotheses.lean` with copies of the announced definitions.
   - The library `DecodeUpstream` imports the announced files. It proves in `DecodeUpstream/Bridge.lean` that the copies are the announced definitions, and it restates the 67 theorems with the announced statements.
   - New files: `verify.sh` with nine checks, `certxiv.json`, the Python checks `verify_generated.py` and `verify_numerics.py`, unchanged copies of the test programs (`code/`) and of their recorded outputs (`expected/`), and the axiom report of revision 2 (`reference/`).
   - No theorem, proposition, corollary or lemma of the note, and no proof, changed; as printed by Lean, the theorem statements are those of revision 3. No axiom and no `sorry` was added.
4. **00:34 to 00:46, the references were checked again** ([logs/reference_checks_2026-12-10.md](logs/reference_checks_2026-12-10.md)).
   - Crossref and OpenAlex were consulted for the bibliographic data and DOIs. No DOI was found for Granville and Tucker.
   - The cover of the issue of the Notices was compared with the cited volume, number and first page.
   - Cornelissen's Proposition 8 and Remarque 10 were read in the scanned copy, and Poonen's Remark 1.3 in the arXiv version.
   - The MathOverflow question and answer were read through the Stack Exchange API.
   - The cited files of the two third-party repositories were read at the cited commits.
   - The page and the PDF of the description of the 41 files were downloaded, with their size and SHA-256, and so was the archive.
   - The mirror was checked through the GitHub API.
   - The Internet Archive was asked for copies.
5. **00:42:05 to 00:44:59, `verify.sh` was run in a fresh clone** of commit `a1e013a` with an empty Mathlib cache. It passed: 8,690 Mathlib files were downloaded, both builds completed, the 67 theorems of `Decode` and the 79 of the bridge depend only on the three standard axioms, the comparison with revision 2 found 84 identical statements, and `leanchecker` replayed seven modules (`lean/logs/verify_fresh_clone_2026-12-10.log`).
6. **From 00:45:07, `verify.sh` was tested in five runs** (about seven minutes). All five were as expected.
7. **00:52:18, the two Python checks** were run in a read-only copy, under a sandbox profile that denies network access. Both passed.
8. **00:52:25, `tools/test_checkers.py`** tested the checks of the build output, of the axioms and of the comparison: 15 of 15 cases were as expected.
9. **00:53:27, commit `12dcb66693ed39cb4c6dba1e8bf0f57830d53cb9`** added the logs and `tools/test_checkers.py`. No Lean file changed.
10. **From about 00:55, the note was revised**, then the README, the experiment page and this log. Every commit id and checksum in the note was compared mechanically with its source.
11. **About 01:07 to 01:35, review before publication.** A second AI model instance (Claude Opus 5.5), started with a fresh context and not given the reasoning of this session, read the revised note and its difference from revision 3, the review of certXiv, the repository experiment-007-lean at commits `a1e013a` and `12dcb66` with its logs, the package and the logs of revisions 2 and 3, the record of the reference checks and the downloaded references. It made read-only calls to the GitHub API and contacted no other service; it built nothing and ran no program of the repository (it parsed the repository's Python files with Python's parser).
   - It found no mathematical error. It confirmed the Lean figures, the dated runs and the references wherever it could check them, and recommended publication after corrections.
   - It made 16 points: one error, seven imprecisions and eight nits. The error: the note said that the source scan covers the commands that define or run metaprograms, but `run_meta`, `run_elab` and `#eval` are not on its list. The imprecisions concerned the description of the 84 comparisons, what A contributes to the search (correctness, not termination), the range n ≥ 4 in the abstract, the scope of a replay by certXiv, the definitions in the restated theorems, the paths in `lean/`, and the undocumented Python 3.12 statements.
   - All 16 were addressed. [audit/rev4_review/README.md](audit/rev4_review/README.md) lists each point and what was done.
12. **01:41:18, commit `81fd75fe79ba4ca72378946e6c05c7a9c72824e5`** corrected the docstrings named in the review and the descriptions in the README of the repository, and added `tools/check_py_syntax.py`, a best-effort check against the grammar of Python 3.12. No Lean file and no step of `verify.sh` changed.
13. **01:42:19 to 01:45:29, `verify.sh` was run again in a fresh clone** of that commit, with an empty Mathlib cache. It passed, with the same results as in item 5 (`lean/logs/second_run_2026-12-10/verify.log`). Afterwards:
   - the two Python checks passed in a read-only copy without network, under Python 3.15.2 and under Python 3.9.6;
   - the grammar check found no syntax error in the 15 Python files;
   - the test of `verify.sh` in five runs was as expected in all five;
   - the test of the checkers was as expected in 15 of 15 cases.
14. **01:53:34, commit `15fe6bb5dbe4f705f516de01e99bd2147b9a2056`** added these logs. No Lean file changed.
15. **About 01:56 to 02:15, second reading.** The same instance, continued with a second brief (its context was summarised once during this reading), read the corrected note and its difference from the first reading, the repository at commit `15fe6bb` with the logs of the second run, the copy in `lean/`, the site texts and a copy of certXiv's submission guide saved on 10 December 2026. It made read-only calls to the GitHub API and once ran `git ls-remote` in the clone of the repository, a read-only contact with GitHub outside the API; it contacted no other service, built nothing and ran no program of either repository.
   - It confirmed that all 16 points had been addressed correctly, found no error and no change to a theorem, proposition, corollary, lemma or proof, and confirmed that `lean/` is an exact copy of the repository at `15fe6bb` plus the nine logs of revisions 2 and 3.
   - It made one point on an imprecision (the phrase on what it had run in the first reading, in three places) and eight nits: who identified the file `lean/Mutant_Abc.lean` of the audit repository; the range of the uniqueness statement in the abstract; which Python programs ran under Python 3.9.6; the date of the PDF of the description of the 41 files; details of the review record; the lists and the entry on the audit repository on the experiment page, and the run time in README.md; historical paths under `lean/` whose content changed; and `SHA256SUMS`, to be regenerated.
   - All were addressed before publication, without a third reading ([audit/rev4_review/REPORT_round2.md](audit/rev4_review/REPORT_round2.md)).
16. **08:58 UTC, after publication: submission to certXiv.** With the author's consent, revision 4 was submitted through certXiv's revision form as version 2 of certxiv:2612.00058: the published `note.tex`, the abstract and the BibTeX of this revision, the repository at commit `15fe6bb5dbe4f705f516de01e99bd2147b9a2056` and the requested tier TCB-0, without a PDF. Before sending, every field was compared by SHA-256 with the published files. certXiv answered with HTTP status 202 and lists the version as a private candidate in review. By its rules it accepts the version only after a passing replay of that commit, and makes it public only if its reviewer score is higher than that of version 1.
17. **09:15 UTC: publication on certXiv.** certXiv published revision 4 as [version 2 of certxiv:2612.00058](https://certxiv.org/abs/certxiv:2612.00058v2). Its review, by an AI model that read the repository at commit `15fe6bb`, gave 82 of 100 points, with the verdict "Sound — Minor Revisions (70–84)" (version 1: 67). The replay of the revision (job `job-3398f71f1b86`, a sandbox without network) ran the two Python checks of `certxiv.json`, both with exit status 0, and searched the Lean sources as text: no `sorry`, no axioms of the author's own. It did not build the Lean package; certXiv builds Lean only in a separate replay on GitHub Actions. The record therefore shows the tier TCB-2 ("Reproducible Compute") and marks the declared tier TCB-0 as not met. The review notes the same: the material it was given contained no certXiv replay of the current commit.
18. **13:48 to 14:06 UTC: certXiv's Lean replay.** At the author's request (a request for the declared tier TCB-0 on the article page), certXiv replayed the repository at commit `15fe6bb` on GitHub Actions (job `job-d09aa1ff3da4`, status verified) on a machine with 7.7 GB of memory. `lake build` exited with status 0 (peak memory 6.1 GB), and `lake env leanchecker` on the eight modules of `Decode` exited with status 0 (peak memory 6.2 GB). certXiv lists `DecodeUpstream/Bridge.lean` as a file with theorems that `lake build` did not compile, whose theorems it does not credit; `verify.sh` builds and checks it. The two Python checks of `certxiv.json` ran again without network in a container from the image `python:3.12-slim` and passed, so the programs they run have now been run with Python 3.12, on certXiv's machine; a second sandbox run of the same checks (job `job-cea252ea65ec`) also passed. Since this replay the article's record shows the tier TCB-0, which it declares, and lists 15 Lean declarations as verified claims.

**What failed, and what was corrected before publication.**
- A draft of the note gave a wrong second half of the commit id `37ec772…`. The mechanical comparison of item 10 found it.
- The first record of the disk use contained a local path. It was measured again with relative paths, and only that measurement is published.
- In the first run of the Python checks in the sandbox, the output of `/usr/bin/time -l` was mixed into the log. The run was repeated with that output written to a separate file, and only the repeated run is published.
- The server of the publisher of Granville and Tucker refused automated requests (HTTP status 403). An attempt to read the copy listed by the Internet Archive was not permitted in this session, so the article was not read again; the note now attributes nothing to it beyond its general subject.
- The zbMATH interface answered with an error (HTTP status 400) and was not used.

**What was not verified.**
- The two Python checks of the replay of certXiv, and the programs they run, were run with Python 3.15.2 and 3.9.6, the other Python programs with Python 3.15.2; none was run with Python 3.12. A best-effort check against the grammar of Python 3.12 found no syntax error.
- certXiv had not replayed the new commits when this log was written.
- Only one platform was used.
- Mathlib was used in prebuilt form.
- No independent checker was run.
- Granville and Tucker were not read again. Of Hirvensalo only the abstract and the reference list were seen. Elkies was not read.
- The copies in the Internet Archive were listed, not opened. The content of the announcement was not checked again.
- No human has reviewed revision 4.

**Files of revision 4** (in `lean/`, a copy of the repository experiment-007-lean at commit `15fe6bb`; its Lean files are those of commit `a1e013a`; `lean/logs/` also keeps the logs of revisions 2 and 3):

| File | Content |
|---|---|
| `lean/README.md` | Description of the repository and of its checks. |
| `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` | Lean package: libraries `Decode` (default) and `DecodeUpstream`; the mirror is pinned at `cf33598912f22fb27710f3dc09dba2623aa1c0af`. |
| `lean/Decode.lean`, `lean/Decode/Hypotheses.lean` | Root module; A and I as `Decode007.HypA` and `Decode007.HypI`, with copies of the announced definitions. |
| `lean/Decode/Height.lean`, `Sharp.lean`, `SharpReal.lean`, `Decoding.lean`, `Tail.lean` | The 67 theorems (as in revisions 2 and 3, with the restated hypotheses). |
| `lean/Decode/Audit.lean`, `lean/DecodeUpstream/Audit.lean` | Generated: `#print axioms` for every theorem, `#check` and `#print` for the main statements and definitions. |
| `lean/DecodeUpstream.lean`, `lean/DecodeUpstream/Bridge.lean` | Generated bridge: the copies are the announced definitions; the 67 theorems with the announced statements. |
| `lean/verify.sh`, `lean/tools/` | Check script and its tools: source scan, generators, checks of pins, build output and axioms, comparison with revision 2, tests of the script and of the checkers. |
| `lean/certxiv.json`, `lean/verify_generated.py`, `lean/verify_numerics.py` | Manifest and Python checks of the replay of certXiv. |
| `lean/code/`, `lean/expected/`, `lean/reference/` | Unchanged copies of `code/check*.py`, of `logs/*_output.txt` and of `lean/logs/axioms_rev2_2026-12-09.log`. |
| `lean/logs/README.md` and the files it lists | Logs of the two runs of 10 December 2026. |
| `logs/reference_checks_2026-12-10.md` | Record of the checks of the references. |

## 11. Revision 5: the formal effective abc theorem of OpenAI

Made on 12 December 2026 by Claude Opus 5.5 (`claude-opus-5-5`) in a Claude Code session, on a brief of the human researcher received at 18:48 UTC (Nutzerauftrag). Times UTC.

1. **Brief.** Use OpenAI's release (the manuscript "The abc conjecture", dated 11 December 2026, in particular its Theorem A and Section 13.2; the companion manuscript "Vojta's conjecture and strong Bombieri–Lang"; the Lean files of the repository openai/math) for a substantive revision: audit the formal theorem and its constants, derive bounds from the maximum form without weakening it to a multiplicative inequality, treat n = 4, 5, 6 and all degenerate cases, compare with revision 4, try to remove the hypotheses A and I, extend the Lean development, have the result reviewed by an independent instance, and publish only if the improvement is substantive and verified. The brief named an attached PDF of the abc manuscript; no attachment was present in the session, so the copy in the official repository at the pinned commit was used (its SHA-256 is in `lean/rev5/tools/oai_manuscripts.sha256`).
2. **18:50 to about 19:40, audit of the release.**
   - The repository openai/math was cloned; its default branch was at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (17:28 UTC), which is the pinned commit of revision 5.
   - Read: Theorem A (lines 125–137 of the LaTeX source) and Section 13.2 of the abc manuscript; Theorems A, B and C of the companion manuscript, its definition of the exceptional set E(X, D) and Theorem A.1 of its Appendix A; the Lean file `lean/OAI/NumberTheory/ABC/Effective/Main.lean` (eight public theorems) with `Statement.lean`, and the challenge file `lean/ComparatorChallenges/EffectiveABC.lean` with its configuration (six theorems; permitted axioms `propext`, `Quot.sound`, `Classical.choice`).
   - Findings. The formal theorem `log_radical_bound` is an inequality of maximum form: for 0 < η < 1/2, (1 − η) log c < log rad(abc) once log c ≥ heightThreshold(η). Its threshold cutoff(δ) = 3^heightThreshold(δ/(1+2δ)) lies between the constant T_3(12j+90) of A and the constant T_6(10^15(1+⌈1/ε⌉)) of Theorem A of the manuscript, so the formal theorem implies Theorem A for ε = 1/(j+1) but does not give A or the sharper constants of the announcement of 7 December 2026; it does not refute them either (for each j it reduces A to a finite computation that cannot be carried out, Remark 8.14 of the note). The formal theorem also gives the multiplicative form (`explicit_abc_bound`) and the computability of the least multiplier (`optimal_multiplier`, `primrec_optimum`).
   - Scan of the 569 files of the import closure of `Main.lean`: no `sorry`, no `axiom` declaration, no `native_decide`, `implemented_by`, `extern` or `unsafe`; `admit` only in comments; `opaque` in two files (`Witt/Vec.lean` and `Transcendence/Tensor/Diagonal/BoundCore.lean`). The challenge file has its six theorems with `sorry`, by design. The repository mentions neither x^n + 3y^n nor Poonen's question.
   - 19:26:03 to 19:37:10, the 569 modules were compiled and replayed with `leanchecker` in the working directory (666.51 s; maximum resident set size 27,967,340,544 bytes). This run is superseded by the run of item 5, whose logs are kept.
3. **About 19:40 to 20:35, the Lean package `rev5/`.** A separate Lake package with Lean 4.34.1 and the Mathlib commit of openai/math, so that the root package of revisions 2 to 4 and its replay by certXiv stay unchanged. Libraries, at that time: `Decode` (the six files of revision 4, compiled unchanged), `Decode5` (49 theorems under a generic `AbcMax j K`), `OAI` (OpenAI's files, fetched by `tools/fetch_oai.sh` and checked against `tools/oai_manifest.sha256`), `Decode5OAI` (44 theorems: `AbcMax j (Kf j)` from `log_radical_bound` and the results without hypothesis), and the challenge file; items 10 and 11 added nine theorems. The script `verify.sh` has nine steps (section 10 of the note). Problems on the way, each solved: `simp` reached the recursion limit on the threshold, which is now never evaluated; the kernel refused to evaluate large powers of 2, so the comparison with T_6(421) is proved by a generic lemma on towers; two rewrites (`pow_mul`, `Nat.lt_pow_self`) failed in the newer Mathlib and were replaced; the generator of the axiom report missed one theorem whose name it did not parse and one comment that it read as a theorem, and both were fixed; `leanchecker` was first given a module name twice.
4. **20:03 to 20:42, a research sub-agent** searched the literature and the public repositories for prior work on (A) the bounds of revision 5, (B) the bounded-height uniqueness, (C) a computable threshold for injectivity from OpenAI's Vojta theorem, and (D) the comparison of the formal threshold with A, and for the status of the proofs of the announcement of 7 December 2026 and public assessments of OpenAI's manuscripts. Its findings that the note uses were read again by the main session from the sources (item 7).
5. **20:38:44, commit `888594a9c3a4b80b07dfa0ce2094dc6644d5ae7d`** of the Lean repository (after a run of `verify.sh` in the working directory without downloads, which passed at 20:38:22). **20:38:55 to 20:48:57, `rev5/verify.sh` in a fresh clone** of that commit, with an empty Mathlib cache and `OAI_REPLAY=1`: it passed (601.95 s; logs in `lean/rev5/logs/`). **20:50:06, commit `a67e7cda01a88a72b755f2a4562e8b02fac1929e`** added the logs.
6. **About 19:50 to 21:10, the note.** New sections 8 and 9; changes to the title, the abstract, the introduction and sections 10 to 15. Before the review, five errors in the draft were found and corrected by rereading: the number of binary digits of the threshold was one exponential level too high; a remark on asymptotics claimed a range independent of n that is false for very large n; the comparison with revision 4 put the crossover height at 3𝒦_0 instead of H_n; a theorem called the representation in the box "primitive", which its Lean statement does not say; and a table caption used a command that LaTeX cannot move into the list of tables.
7. **About 20:45 to 21:05, checks of the sources of the novelty section**, by the main session: Corollary 5.9 of Mochizuki–Fesenko–Hoshi–Minamide–Porowski; the passage of Boneh–Corrigan-Gibbs on x^7 + 3y^7; section 2 of Voloch (arXiv version 1); Theorem 1.1 and Remarks 1.2 to 1.4 of Poonen; and three public repositories at the commits cited in the note (their files were fetched through the GitHub API). Bibliographic data were compared with Crossref. The release's catalogue `lean/formalization.yaml` gives the review status "unchecked".
8. **20:48:54 to 21:36:05, independent review, first reading,** by a separate instance of the same model with a fresh context, given the draft of the note (`audit/rev5_review/note_reviewed_round1.tex`), the Lean repository and OpenAI's repository. It could not write its report file (the harness of the session refuses report files from sub-agents) and returned the report as text, which is kept unchanged in `audit/rev5_review/REPORT.md`. It found no false theorem and confirmed the numbers it recomputed, and it made ten points: one major (the release contains Lean theorems on the four-term problem behind I, `minimal_four_term_exception` and `curve_degree_bound`, which the draft did not mention), seven minor and two editorial. What was done with each point is listed in `audit/rev5_review/README.md`.
9. **21:36 to 21:55, the four-term theorems.** The main session read the challenge file `lean/ComparatorChallenges/MinimalFourTermException.lean`, the solution module `OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException` and the definition of the degree bound, and checked the reviewer's argument by hand; it is Theorem 9.2 of the note. Neither theorem is stated in the twelve released manuscripts. The import closure of the solution module has 850 Lean files, 385 of them outside the closure of `Main.lean`; a text scan of these 385 files found no `sorry`, no `axiom` declaration, no `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`, and `admit` only in a comment. In the working directory, the 385 files were fetched and checked against the new list `tools/oai_four_manifest.sha256` (`OAI_FOUR=1`) and compiled (171.24 s with `LEAN_NUM_THREADS=4`, maximum resident set size 2,040,922,112 bytes); `#print axioms` showed `propext`, `Classical.choice` and `Quot.sound` for both theorems; and the challenge file and the solution module printed identical statements (55 definitions and the theorem, 4,298 lines each, with `pp.all`). These checks became step 10 of `verify.sh` (`AuditFour.lean`, `tools/compare_challenge.py --four`).
10. **Before 21:55, nine further Lean theorems** for the reviewer's third point: the value sets of bounded height at every level j (`explicit_j_bounds`, `image_odd_explicit_j`, `image_even_explicit_j`) and the formal instances `small_preimage_formal_j`, `image_odd_formal_j`, `image_even_formal_j`, `maxform_main_case_formal`, `maxform_bound_formal`, `maxform_bound_large_n_formal`. Now 52 theorems in `Decode5` and 50 in `Decode5OAI`. `SKIP_FETCH=1 OAI_FOUR=1 ./verify.sh` in the working directory passed at 21:55:01 (steps 1 to 8 and 10).
11. **21:56:04, commit `d58ce2279d1cf4dd6edc844d9e6fdd9e34616b68`** of the Lean repository. **21:56:19, `rev5/verify.sh` in a fresh clone** of it with an empty Mathlib cache, `OAI_FOUR=1` and `OAI_REPLAY=1`: it stopped at step 5 after 461.10 s, because the check of the build output, which rejects every line that contains the word "error", rejected Lake's line for OpenAI's module `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds`, which was built without any message. The local run had not seen this line because nothing was rebuilt there. **22:05:04, commit `9c1ccc9b9c6641e10d12a86b901ada95827b743a`** adds `rev5/tools/check_build_log5.py`, which exempts exactly the lines of modules built without any message, counts and prints them, and otherwise applies the same criterion; the root package and its tools are unchanged. **22:05:18, `rev5/verify.sh` in a fresh clone of commit `9c1ccc9`** with an empty Mathlib cache, `OAI_FOUR=1` and `OAI_REPLAY=1`: all ten checks passed (from 22:05:19 to 22:21:51, 992.86 s; the build log check printed the one exempt line). **22:23:06, commit `665cde0aa611dbe1e49846cb87425a12ec3d206e`**: the logs of this run, in `rev5/logs/fresh_clone_four_2026-12-12/`, described in `rev5/logs/README.md`.
12. **From 21:36, the note.** Theorem 9.2 and the rewritten Section 9 (four kinds of input; what remains of I, in terms of bounds for the exceptional sets; two new rows of Table 3); the date and description of the release; the corrected Lean lists; and the other points of the review (see `audit/rev5_review/README.md`).
13. **22:09:55 to 22:49:24, independent review, second reading,** by the same instance, now with the context of its first reading. It was given the corrected draft (`audit/rev5_review/note_reviewed_round2.tex`) and its difference from the first draft, the Lean commits `d58ce22` and `9c1ccc9` and their difference from `888594a`, the log of a local run with `OAI_FOUR=1`, the logs of the fresh-clone run at `9c1ccc9` (then still running), OpenAI's repository and the README of the experiment. Besides small Python computations it ran one read-only Lean command (six `#print` commands against the compiled files of the run at `9c1ccc9`). It found no false theorem, confirmed Theorem 9.2 and its proof by reading the definitions of the challenge file (not formally), found the ten points of the first reading addressed, and made twelve points, none a mathematical error (`audit/rev5_review/REPORT_round2.md`).
14. **22:49 to 22:56, the points of the second reading.** The main session checked the substantive point, that the degree bound Δ of `curve_degree_bound` is an explicit function with T_4(181) < Δ(1) < T_4(182), by reading its definition in the Lean files of openai/math (`JetCount/Degree.lean`, `ABC/Zero/Statement.lean`, `HigherAbc/DegreeEstimate.lean`) and computing the inner numbers exactly in Python (log₂ e = 180.541…, so log₂⁽⁴⁾ Δ(1) = 181.206…). It then extended `tools/compare_challenge.py --four` to the six instances of the challenge file (55 definitions, 6 instances, 1 theorem, 4,761 printed lines, identical) and added `maxform_cancelled_large_n_formal` and `maxform_cancelled_rat_formal` (104 theorems). A local run of `verify.sh` without downloads, with `OAI_FOUR=1`, passed from 22:54:08 to 22:55:57. **22:56:28, commit `b091ecf4717760ae0fb43c9f8673895018ae0b1f`** of the Lean repository. **22:56:53, `rev5/verify.sh` in a fresh clone of commit `b091ecf`** with an empty Mathlib cache, `OAI_FOUR=1` and `OAI_REPLAY=1`: all ten checks passed (from 22:56:53 to 23:13:05, 971.65 s; maximum resident set size 15,413,723,136 bytes; 104 theorems; the four-term comparison with the six instances; 954 modules replayed). **23:13:30, commit `87a37b5f0a8a919c267e7ca06941decd8bb69b48`**: the logs of this run, in `rev5/logs/fresh_clone_final_2026-12-12/`, described in `rev5/logs/README.md`. This is the last commit of revision 5; `lean/` is a copy of it.
15. **From 22:56, the note and the other files.** Section 9: the explicit formula and the bound for Δ(1), the remark that an explicit value C ≤ T_6(421)/2 of the constant of the four-term inequality would give I, the origin of the name "Theorem C", `sharp_higher_abc` as no route; abstract and introduction: "manuscripts that claim proofs", the range of the decoder, the uniqueness for values of bounded height, "would give, if that unrefereed manuscript is correct"; the counts and the run records; the provenance section. README.md, this file, the experiment page and `audit/rev5_review/` were updated accordingly.

**What was not verified.**
- Mathlib was used in prebuilt form and was not replayed by the kernel. OpenAI's comparator was not run. The Lean formalisation of the companion manuscript was not built. No human has reviewed the Lean proofs of openai/math.
- The proofs of the manuscripts were not checked. Theorem 9.1 depends on Theorem A of the companion manuscript and is checked by hand only, as are Theorem 9.2 (from the two four-term theorems, with a reading of their definitions as the classical notions), the bound T_4(181) < Δ(1) < T_4(182), Remarks 8.7, 8.13 and 8.14 and parts of Remark 8.10.
- Whether A and I are true. The status searches of item 4 were not exhaustive and rest partly on the sub-agent's reports.
- One platform (macOS, arm64). No human has reviewed revision 5.

**Files of revision 5** (in `lean/rev5/`, a copy of the directory `rev5/` of the repository experiment-007-lean):

| File | Content |
|---|---|
| `lean/rev5/README.md` | Description of the package and of its checks. |
| `lean/rev5/lakefile.lean`, `lean-toolchain`, `lake-manifest.json` | The package (Lean 4.34.1; Mathlib at the commit of openai/math). |
| `lean/rev5/Decode5/MaxForm.lean`, `Tail.lean`, `Decoder.lean` | The 52 theorems under `AbcMax j K`, the box `maxBox` and the decoder `tailDecode`. |
| `lean/rev5/Decode5OAI.lean` | The 52 theorems without hypothesis, from `log_radical_bound`. |
| `lean/rev5/Audit5.lean` | Generated axiom report. |
| `lean/rev5/AuditFour.lean` | Statements and axioms of OpenAI's two four-term theorems (step 10, with `OAI_FOUR=1`). |
| `lean/rev5/verify.sh`, `lean/rev5/tools/` | Check script; fetch of the pinned files of openai/math with their SHA-256 sums (`oai_manifest.sha256`, `oai_four_manifest.sha256`); pins; generator of the axiom report; check of the build output (`check_build_log5.py`); comparison of the challenge files with the solutions. |
| `lean/rev5/code/check_maxform.py`, `lean/rev5/expected/` | Numerical test of the two branches and of the tables, and its recorded output. |
| `lean/rev5/logs/` | Logs of the fresh-clone runs of 12 December 2026. |
| `audit/rev5_review/` | The review of revision 5 and the responses. |
