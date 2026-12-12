# Verification report, revision 3

Experiment 007, "A Conditional Height Bound for Preimages of (x, y) ↦ x^n + 3y^n".

[Revision 5, 12 December 2026: the experiment now has the title "Height Bounds for Preimages of (x, y) ↦ x^n + 3y^n from a Formal Effective abc Theorem". This report concerns revisions 2 and 3; the checks of revision 5 are described in section 10 of the note, in section 11 of [NOTES.md](NOTES.md) and in [lean/rev5/logs/README.md](lean/rev5/logs/README.md).]

[Revision 4, 10 December 2026: this report concerns revisions 2 and 3. Since revision 4 the directory `lean/` is a copy of the repository [andebians/experiment-007-lean](https://github.com/andebians/experiment-007-lean), and paths under `lean/` named below may no longer exist there; the files as they were are in the repository history, at commit `0fa68d6e1923998b9ceea402be69581bb25a891e2b9e91d68c8d35d8f2126a14`. The logs of revisions 2 and 3 are still in `lean/logs/`. Revision 4 is recorded in section 8 of the note, in section 10 of [NOTES.md](NOTES.md) and on the [experiment page](index.html).]

This is the record of a check of revision 2 after its publication, and of the corrections that make up revision 3. The check was made on 9 December 2026; all times are UTC. It was made by Claude Opus 5.5 (`claude-opus-5-5`) in Claude Code, at the request of the human researcher, in the same session that had produced and published revision 2 with Claude Fable 5.2. It is therefore not independent of the authoring process. The corrections were read before publication by a second AI model instance with a fresh context (section 6). No human has reviewed any of this.

**Result.** The Lean package builds and passes all checks from a fresh clone, also with an empty Mathlib cache, and the three test programs reproduce their recorded output exactly. Every theorem, proposition, corollary and lemma of Sections 3 to 6 of the note agrees with its Lean statement, and the hypotheses A and I are stated in the note as in the announced files. The main error was one false sentence: revision 2 said that three-term abc gives uniqueness of the preimage only for z of height small compared with 2^(n/2). A short argument, now Remark 6.9 of the note, shows that A alone gives uniqueness for much larger heights. This sentence and several smaller errors and imprecisions were corrected (section 5).

## 1. Object of the check

Revision 2 as published: repository `andebians/math-experiments`, branch `main` at commit `b97f8493c11cb5be8c7c5156227e832cf079dc82de6cdd754c4923a63527d3bd`; the directory `experiments/007` was last changed in commit `18ceec10980ef9184a580f830072277d0780cdccade47d56e0b9fd176f69a26d` (revision 2). The repository was cloned from GitHub into an empty directory at 06:22, and `shasum -a 256 -c SHA256SUMS` passed for all 31 files of the experiment.

## 2. Lean: `lean/verify.sh`

The script was run twice, each time in a new clone, on one machine (macOS, arm64), with `LEAN_NUM_THREADS=4`.

| Run | Time | Dependencies | Duration | Result |
|---|---|---|---|---|
| 1 | 06:22:35 to 06:24:51 | all git dependencies cloned from their public addresses; the prebuilt Mathlib files taken from a cache directory that existed on the machine (`No files to download`) | 2 min 16 s | passed, exit status 0 |
| 2 | 06:27:40 to 06:30:00 | as in run 1, but with an empty cache directory (`MATHLIB_CACHE_DIR`), so that all 8,690 prebuilt Mathlib files were downloaded from the public Mathlib cache | 2 min 21 s | passed, exit status 0 |

In both runs:

- Lean 4.33.1 and Lake 5.0.0-src+819816b, as pinned by `lean/lean-toolchain`.
- The SHA-256 values of the 15 source files printed by the script agree with `SHA256SUMS`.
- The source scan found no forbidden construct, and `Decode/Audit.lean` is identical to the output of `tools/gen_audit.py`.
- The dependencies were checked out at the revisions pinned in `lean/lake-manifest.json`; among them Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, the mirror of the announced statements `cf33598912f22fb27710f3dc09dba2623aa1c0af` and `formal_conjectures` `599cfdfc8758de33186b134b3da34563305b7e9c`.
- The two statement files have the git blob ids `d8cda33add567d0deb86d966a8572eb39fe2c4db` (`AbcInequalityRationals.lean`) and `96b2a1b36c424131716ec4b043b78e5b6735cccc` (`FueterPolyaExplicit.lean`) and are unmodified with respect to the pinned commit.
- `lake build` completed (8,715 jobs) with exactly two warnings, both saying that an upstream theorem `statement` uses `sorry`. The package does not use these two theorems; it uses the two propositions `Statement` as hypotheses.
- Axiom check: 67 theorems in the sources and 67 in the report, all within `propext`, `Classical.choice` and `Quot.sound`.
- Kernel replay of the five modules with `leanchecker`: OK. The script exits with status 0 also when `leanchecker` is not installed: it then skips the replay and prints `leanchecker not found in this toolchain; skipped`. So the exit status alone does not show that the replay ran; the line `leanchecker: OK` does, and both logs contain it. [Technical correction of 9 December 2026: since then the script stops with exit status 1 when `leanchecker` cannot be run or fails; see the revision history of the experiment page.]

Logs: [run 1](lean/logs/verify_rev2_fresh_clone_2026-12-09.log), [run 2](lean/logs/verify_rev2_fresh_clone_empty_cache_2026-12-09.log). They are the complete output of the script. The last two lines of each (the output of `time` and the exit status) were written by the calling shell. Line 77 of the second log is the progress display of the download, with carriage returns, as recorded. The logs contain no absolute path of the machine.

Not done: replay of Mathlib from an empty environment (`leanchecker --fresh`), an independent proof checker, a second platform, a build of Mathlib from source. The prebuilt Mathlib files were taken from the Mathlib cache, as `lean/verify.sh` does.

## 3. Test programs

`python3 -I code/check_sharp.py`, `code/check_improved.py` and `code/check.py` (Python 3.15.2) were run in the clone of run 1, at 06:22 and again at 06:41. Each run exited with status 0, and the outputs agree byte for byte with `logs/check_sharp_output.txt`, `logs/check_improved_output.txt` and `logs/check_output.txt`.

## 4. The note against the Lean theorems

Each theorem, proposition, corollary and lemma of Sections 3 to 6 of the note was compared with the Lean statements named in Table 1 of the note: quantifiers, ranges of n and j, the constants 3^(j+2), T_3(12j+90), 9 · T_3(90) and 243 · T_3(126)^4, the number B(z) (`searchBound`) and the side of the box for n ≥ 4 (`searchBound4`), primitivity of representations, and the hypotheses. They agree. The descriptions of A and I in Section 2 of the note were compared with the two statement files at the pinned commit; they agree.

Hypotheses of the Lean theorems, read from their statements:

| Note | Lean | Hypotheses |
|---|---|---|
| Proposition 3.1, Theorem 3.2, Corollary 3.3, Proposition 3.4 | `sharp_height_bound_all_rat`, `height_bound_nine_rat`, `height_bound_ge_four_rat`, `sharp_height_bound_rat`, `sharp_height_bound`, `sharp_height_bound_all`, `sharp_height_bound_cancelled`, `height_bound_nine`, `height_bound_ge_four`, `sharp_height_bound_real`, `sharp_height_bound_real_rat` | A |
| Lemma 4.1 | `abcPow_of_statement` (and `abcPow_max`, without hypothesis) | A |
| Lemmas 4.2 to 4.4 | `naturalRadical_le_of_dvd_pow`, `degenerate`, `no_pow_eq_three_mul_pow` | none |
| Lemma 5.1 | `exists_primitive_rep` | none |
| Theorems 5.2, 5.3 | `preimage_in_box`, `image_iff_box`, `preimage_in_box_ge_four`, `image_iff_box_ge_four` | A |
| Theorem 5.4 | `preimage_unique` | I |
| Theorem 5.5 | `decode` | A and I |
| Theorems 6.1, 6.2, 6.5 | `small_preimage`, `image_iff_small`, `image_odd_tail`, `image_even_tail`, `image_odd_tail_explicit`, `image_even_tail_explicit` | A |
| Lemma 6.4 | `searchBound_lt` | none |
| Theorem 6.6 | `preimage_unique_tail`, `preimage_unique_tail_explicit` | A |
| Theorem 6.7 | `preimage_lt_two_pow` | A |

### Which uniqueness follows from what

Let n be odd and z rational, H(z) the height of z and B(z) = 9 · T_3(90) · H(z)^2.

- **From I alone** (Theorem 5.4, `preimage_unique`): for n ≥ T_6(421), z has at most one preimage. This is an instance of I.
- **From A and I** (Theorem 5.5, `decode`): for n ≥ T_6(421), z is a value if and only if the box of side B(z) contains a preimage, and that preimage is the only one.
- **From A alone, in Lean** (Theorem 6.6, `preimage_unique_tail`, `preimage_unique_tail_explicit`): if n ≥ 6 and B(z) < 2^(n−6), in particular if H(z) < 2^L and n ≥ 10 + T_2(90) + 2L, then z has at most one preimage; all preimages lie in {−1, 0, 1}^2.
- **From A alone, by hand, new in revision 3** (Remark 6.9(ii), not in Lean): if n ≥ 7 and 2^(n−6) · B(z)^2 ≤ n^(n−6), then z has at most one preimage. For odd n ≥ T_6(421) this allows heights with about (n/4) · log2(n) binary digits, where Theorem 6.6 allows about n/2.
- **Without hypothesis, by hand, new in revision 3** (Remark 6.9(i), not in Lean): two different rational pairs with the same value x^n + 3y^n have primitive representations of sizes M and M' with n < 2MM'. Tested by `code/check_uniqueness.py` (section 5).
- **Not shown:** uniqueness for all z for a fixed n from A alone. For a fixed n both ranges of heights above are bounded. How far A alone gives uniqueness for a fixed n was not determined.

## 5. Deviations found, and the corrections of revision 3

1. **A false sentence.** Section 10 of the note and the README said that three-term abc gives uniqueness of the preimage only for z of height small compared with 2^(n/2). This was not proved, and Remark 6.9 shows that it is false. The sentence was corrected in both places. Remark 6.9 was added to the note with its proof, and the program `code/check_uniqueness.py` with its output `logs/check_uniqueness_output.txt`. The program finds all coincidences α^n + 3β^n = γ^n + 3δ^n between different integer pairs with absolute values at most 60, for odd n ≤ 121 (255,790 unordered pairs of pairs, all with n = 1 or n = 3), and all coincidences between different rational pairs whose primitive representations have size at most 12, for odd n ≤ 289 (45,034, all with n = 1 or n = 3). All satisfy the inequalities of Remark 6.9(i) and of its proof: S^n ≤ 7(S − 1)^n and n < 2S for the integer pairs, where S is the largest of the four absolute values, and n < 2MM' for the rational pairs. Within these bounds the inequalities allow coincidences only for n ≤ 115 and n ≤ 287 respectively; coincidences at larger exponents were not searched for. The program runs in about 5 seconds.
2. **An incomplete statement.** The introduction of the note, the README and the experiment page said that I is needed for uniqueness only when the height of z is at least about 2^(n/2). This is true, but it describes only the range of Theorem 6.6. The texts now give that range exactly, L = ⌊(n − 10 − T_2(90))/2⌋, and the larger range of Remark 6.9, and say that for a fixed n neither covers all z. Remark 5.6 refers to Remark 6.9.
3. **A wrong list of hypotheses.** The caveats in the introduction of the note said that all results assume A and that Theorems 5.4 and 5.5 also assume I. Theorem 5.4 assumes only I, and Lemmas 4.2 to 4.4, 5.1 and 6.4 and Proposition 7.1 assume neither hypothesis. Corrected, and the corresponding sentence of Section 11 was adjusted. In the README and on the experiment page, "everything is conditional" was replaced by "the main results are conditional".
4. **Off by one.** The same paragraph said that T_3(90) = 2^(2^(2^90)) has 2^(2^90) binary digits. It has 2^(2^90) + 1.
5. **Imprecise wording.** The abstract of the note said "no further axioms"; the theorems use the three standard axioms of Lean, as the note says elsewhere. The introduction said that all numbered statements of Sections 3 to 6 are formalised and that everything is machine-checked. This holds for the theorems, propositions, corollaries and lemmas of Sections 3 to 6; it holds for the remarks only where they name a Lean theorem, in their text or in Table 1, and not for Proposition 7.1 and the paragraph on Faltings's theorem. Section 8 of the note now says so too. Item (2) of the README said that the preimage is unique under A and I; uniqueness needs only I (Theorem 5.4), and A is needed for the box (Theorem 5.5).
6. **Outdated statements on what was run.** The note, the README, the experiment page and `NOTES.md` said that the download path of `lean/verify.sh` had not been run. It has now been run (section 2). The note reports the runs in Section 8, under the checks that were made, and in Section 13. In `NOTES.md` the statements of revision 2 are kept and marked.
7. **Success criterion of `lean/verify.sh`.** The README, the experiment page and `NOTES.md` said that exit status 0 means that the kernel replay passed. This holds only if `leanchecker` is installed (section 2). They now say that the line `leanchecker: OK` shows it. The header comment of the script makes the same claim; the script was left unchanged, so that it is identical to the version that was run. [Technical correction of 9 December 2026: the script was corrected afterwards, so that a missing `leanchecker` stops it; see the revision history of the experiment page.]
8. **Repository hygiene.** Running `lean/verify.sh` leaves the build directory `lean/.lake/` (several gigabytes) and the generated file `lean/logs/axioms_report.txt` in the working tree, and the repository did not ignore them. The file `lean/.gitignore` now does.

The hand proofs of Sections 4 to 6 were not checked again line by line; the statements they prove are checked by the Lean kernel. The Lean package, the three test programs of revision 2 and their outputs, and `audit.md` are unchanged in revision 3.

## 6. Review of the corrections

A second AI model instance (Claude Opus 5.5, as a sub-agent started with a fresh context, without the context of this session) read the changed note, its difference from revision 2, the Lean files and the new test program between about 06:38 and 06:52. It was asked to check the proof of Remark 6.9 line by line, every changed sentence against the statements of the note and the Lean theorems, the numbers of Section 8, and whether anything overclaims. It was told not to use the network.

It found no mathematical error. It confirmed the proof of Remark 6.9(i) and (ii), the three statements after (ii), the lists of hypotheses (against the hypotheses of the Lean statements), the value of L in the introduction, and that the sentence of revision 2 is refuted: for example, z = 2^n + 3, with the preimage (2, 1), has height about 2^n, and Remark 6.9(ii) gives its uniqueness for large odd n. It recounted the numbers of the new test independently, found the outputs of the three older test programs byte for byte identical to their logs, and found the Lean package unchanged. Its own searches at larger exponents, whose scripts are not part of this directory, found no coincidence.

It made nine points on consistency and wording. All of them were addressed:

1. The note referred to the two logs and to this report, which had not yet been added to the directory when the reviewer read it. They were added.
2. "Everything is machine-checked" in the introduction contradicted Remark 6.9 and Proposition 7.1. Corrected.
3. The summary in Section 13 spoke of "one false sentence", although some of the smaller corrections also concern false statements. Reworded in the note, on the experiment page and in this report.
4. The rule "of the remarks, only the parts for which Table 1 names a Lean theorem are formalised" did not match Remarks 4.5 and 6.8, which name Lean theorems in their text. Under that rule the list of what is not formalised in Section 8 was also incomplete. Both corrected.
5. Section 8 reported the runs after publication under the checks that were not made. Moved to the checks that were made.
6. "It holds if …" in Remark 6.9 was ambiguous. It now reads "the hypothesis of (ii) is equivalent to …".
7. Section 8 did not define S, and its sentence on the tested ranges could be read as saying that the search was exhaustive. Corrected: exponents above the tested ranges were not searched, and all coincidences found have n = 1 or n = 3.
8. The proof uses the natural logarithm; it now writes ln.
9. Optional: a pointer from the abstract to what Remark 6.9 gives. Added.

Outside the note it pointed out that `lean/verify.sh` exits with status 0 when `leanchecker` is missing (section 5, item 7), that the experiment page said "of the note" where "of Sections 3 to 6 of the note" was meant (corrected), and that `SHA256SUMS` had not yet been regenerated (it was regenerated before publication). The reviewer did not check the description of A and I in Section 2 against the upstream files, or the state of the mirror.

After these corrections the same instance read the changed note, this report, the README, the experiment page, `NOTES.md` and the two logs a second time, between about 06:56 and 07:10. It found no mathematical error and confirmed that all its points were addressed; it checked the ranges n ≤ 115 and n ≤ 287, every statement of section 2 against the logs, and the table of section 4 against the Lean statements. It made eight further small points on accuracy and consistency (among them a space lost in the typesetting of `leanchecker: OK`, the description of the header comment of `lean/verify.sh`, the summary of its own points, and a sentence of section 5 that again read as if the search were exhaustive) and some optional ones. All were addressed before publication, without a third reading.

## 7. Status of the hypotheses

At 06:32 the public mirror of the announced statements was still at the pinned commit (last push 8 December 2026, 00:58), with no issue and no pull request, open or closed (GitHub API). The archive linked in the announcement was not downloaded again, and no new search for proofs, retractions or corrections of A and I was made.

## 8. Not covered by this check

- No human has reviewed the proofs, the Lean statements or this report.
- Whether A and I are true, and whether the announced Lean statements express the classical conjectures after which their files are named.
- Lean: no replay of Mathlib from an empty environment, no independent checker, one platform, prebuilt Mathlib (section 2).
- Remark 6.9 is checked by hand and tested on small ranges only; it is not formalised in Lean.
- The statements of revision 2 that are checked by hand and not in Lean were not checked again: Proposition 7.1, Remark 3.10, Remark 6.8 except the first sentence of (i), and the paragraph on Faltings's theorem.
- The literature and the third-party repositories cited in Sections 9 and 10 of the note were not checked again, and `audit.md` was not audited again.

## 9. Reproduction

From the directory of the experiment:

    (cd lean && ./verify.sh)                                      # as in run 1
    (cd lean && MATHLIB_CACHE_DIR="$(mktemp -d)" ./verify.sh)     # as in run 2, empty Mathlib cache
    python3 code/check_uniqueness.py                              # about 5 s; output as in logs/check_uniqueness_output.txt
    shasum -a 256 -c SHA256SUMS

The other test programs and the PDF are described in [NOTES.md](NOTES.md#reproduction).
