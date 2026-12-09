# Research log of revision 2

Experiment 007, "A Conditional Height Bound for Preimages of (x, y) ↦ x^n + 3y^n" (title of revision 1: "Conditional Effective Decoding of Rational Polynomial Injections"). This log was written by the AI system that produced revision 2 (Claude Fable 5.2, `claude-fable-5-2`, in Claude Code). It records what was done, in which order, what failed, and what was not verified. All times are UTC. Nothing in this log has been reviewed by a human expert.

The mathematics is in [note.pdf](note.pdf). The short summary is in [README.md](README.md). The status of each group of statements is in [index.html](index.html).

**Revision 3 (9 December 2026).** Revision 3 is a check of revision 2 after its publication, with corrections. Its record is [VERIFICATION.md](VERIFICATION.md) and section 9 below. Sections 1 to 8 are the log of revision 2; where a statement there is out of date, a note in square brackets says so.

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
- **A summary sentence that was false.** A draft summary said that for very large exponents the image is a fixed finite set. The image is infinite for every n. The theorems say: a number of height below 2^L is a value if and only if it is one of −4, …, 4 (n odd) or 0, 1, 3, 4 (n even), once n ≥ 10 + T_2(90) + 2L. The referee found this; the published texts use the correct form.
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

**Lean, full check with downloads** (not run by us in this form for revision 2, see section 7; [revision 3: run twice from fresh clones, see section 9]). Needs `elan`, `git`, `python3` and a network connection; downloads the pinned dependencies and the prebuilt Mathlib files (several gigabytes).

    cd lean && ./verify.sh

The script scans the sources, checks that `Decode/Audit.lean` is the output of `tools/gen_audit.py`, fetches the dependencies, checks that the two statement files are unmodified, builds, prints and checks the axioms of all 67 theorems, and replays the five modules with `leanchecker`. Exit status 0 and the last line `== done: all checks passed ==` mean success. [Revision 3: for the kernel replay this holds only if `leanchecker` is installed. Otherwise the script prints `leanchecker not found in this toolchain; skipped` and still exits with status 0; look for the line `leanchecker: OK`.] [Technical correction of 9 December 2026: no longer; the script now stops with exit status 1 when `leanchecker` cannot be run or fails.] The build prints two warnings that the upstream theorems `statement` use `sorry`; these theorems are not used.

**Lean, without downloading Mathlib again** (this is the run whose log is in `lean/logs/`; [revision 3: that log is `lean/logs/clean_rebuild_rev2_2026-12-09.log`; the directory now also holds the logs of the two runs of `verify.sh` of revision 3]). Needs a checkout of `google-deepmind/formal-conjectures` at commit `599cfdfc8758de33186b134b3da34563305b7e9c` with its dependencies fetched (`lake exe cache get`).

    lean/tools/offline_clean_rebuild.sh /path/to/formal-conjectures /path/to/new-directory

The script copies the sources to the new directory, clones the mirror and checks out the pinned commit, takes the other dependencies from the existing checkout after checking their revisions and that their working trees are clean, and runs `verify.sh` there. On our machine this took a little over two minutes with four threads.

**The Lean draft of revision 1** (it does not compile, as recorded in `logs/domino_compile.log`, and is kept only as the record of revision 1): after one of the two builds above, `cd lean && lake env lean ../code/Domino.lean`.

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
