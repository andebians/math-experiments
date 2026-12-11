<!-- Report of the separate instance (Claude Opus 5.5) that reviewed the changes of version 3 on
10 December 2026. The instance had read access only; the main session saved the report from its final
message. The text below is unchanged. The note source in the reviewed state is
note_reviewed_version.tex in this directory. What was done about each finding: audit.html, Section 6. -->

# Review of the changes of version 3 of experiment 001

I am a separate instance of Claude Opus 5.5 and did not write these changes. I reviewed the files on 10 December 2026, in their state between 10:46 and 10:56 CET. Line numbers below refer to that state.

SHA-256 prefixes of the reviewed files:
- `paper/gridhp.tex`: 19718135d932
- `publish/001/lean/GridHP/Consecutive.lean`: 152efc8bab22
- `GridHP.lean`: 3700d10b29f2
- `verify.sh`: 6ccaa5d8b837
- `publish/001/README.md`: d2969ae07191
- `publish/001/NOTES.md`: 8c40fe12f0ad
- `publish/build_index.py`: 559502a44076
- `publish/fragments/revision_v3.html`: 95213c59ac22
- `audit_6_v3.html`: da06bed8c929
- `code_intro.html`: d5809c800722

## Verdict

**Mathematics and Lean: no error found.**
- The module `Consecutive` proves what the note says it proves. `card_classes_eq` gives exactly 2^(k−1) classes. `changes_eq_iff_consecutive` shows the two forms of (E2) are equivalent for every ordering. `optimal_iff_even_consecutive` is Theorem 10 (a) with the second form of (E2).
- The formal rendering of "the vertices of each class are consecutive" is correct, and no hypothesis makes a statement weaker than the note claims.
- These all agree with the sources and logs: the counts (13 statements, 15 modules, about 3,800 lines), the listing, and the figures of the fresh `verify.sh` run.

**Section 1: supported by the three sources, with three gaps.**
- One attribution is incomplete: Jiang's Lemma 3.2 already determines the multiset maximum for his rectangles (T6).
- Two qualifications are missing (T7, T8).

**Two errors, both in the release material.**
- T1: the staged `note.tex` and `note.pdf` are still those of version 2, and `paper/gridhp.pdf` is older than its source.
- T2: the header of `NOTES.md` still describes version 2.

**Other findings.**
- Two page sections were not updated for version 3 (T3, T4).
- The revision history makes a claim about the correction term that is false for r = 1 (T5).
- Several statements about J. Yuan's files are written as facts, although the files are not yet at hand, and are not marked DRAFT-RECHECK (T9, T10).
- No automatic check scans `README.md`, `NOTES.md` or the note for such markers (T15).

**The not-reviewed statement is intact.** Every document still says that the note has not been reviewed by a human expert, and nothing I found blurs this. T11 concerns only how literally accurate some of these sentences are.

### Fixed while this review was running (verified in the reviewed state)

- Note, Section 8 used to say "the ten statements … fourteen modules … On 9 December 2026" about the script run. `paper/gridhp.tex` now says thirteen statements, fifteen modules and 10 December, and that the run of version 2 is kept with version 2. The PDF has not been rebuilt (T1).
- The README's certXiv line now adds that version 3 has not been submitted to certXiv.
- The run figures in `README.md`, `NOTES.md`, `code_intro.html` and `audit_6_v3.html` have been filled in. They agree with the logs (see What I checked).

## Findings

| ID | Kind | Location | Finding | Evidence | Proposed fix |
|---|---|---|---|---|---|
| T1 | error | `publish/001/note.tex`, `note.pdf`, `SHA256SUMS`; `paper/gridhp.pdf`; `publish/001/index.html`, `audit.html` | The staged release is not version 3, and no automatic check would notice for the note files. | `note.tex` and `note.pdf` in `publish/001` are byte-identical to `publish/archive/v2/paper/gridhp.tex` and `.pdf` (SHA-256 3244c0157fec…, d05a212f7b4c…; the PDF has 9 pages). `SHA256SUMS` lists exactly these checksums, so the checksum check of `assemble.py` would pass, while the page says "note.pdf (version 3, 10 pages)". `paper/gridhp.pdf` (10:26) is older than `paper/gridhp.tex` (10:38), and its Section 8 still says "the ten statements … fourteen modules … On 9 December 2026". The draft pages were generated at 10:39:58, before `code_intro.html` and `audit_6_v3.html` changed (10:42:10). So the staged `index.html` says "the ten statements listed in GridHP.lean … replays the 14 modules … 9.4 minutes" and "the ten definitions and the four statements", against its own status table ("axioms of the 13 main statements … on all 15 modules"). | Rebuild the PDF: a Tectonic build of the reviewed tex gives 10 pages, no overfull or underfull boxes and the corrected Section 8. Copy tex and PDF to `publish/001/note.*`, then regenerate both pages and `SHA256SUMS`. A regeneration of the current fragments in a scratch copy (DRYRUN=1) gives the correct text. |
| T2 | error | `publish/001/NOTES.md`, line 5 | The header still describes version 2. | It reads "Version 2, 9 December 2026. … The changes of version 2 are listed under "Research log" below". README line 3 says "Version 3, 10 December 2026", and `NOTES.md` itself has version-3 rows (lines 40, 52, 53) and a version-3 research-log entry (line 147). | Write the header as in README line 3: version 3, the addresses of versions 2 and 1, and the changes of version 3 in the research log. |
| T3 | inaccuracy | Page, Unresolved problems, last item (`publish/fragments/unresolved.html`) | Not updated for version 3. | "The author of the source commented on version 1; what version 2 changed in response is listed in the revision history." The README Limitations now says "The author of the source commented on versions 1 and 2; versions 2 and 3 take up these comments". | Use the README wording. |
| T4 | inaccuracy | Page, Related discussions, "Correspondence" (`publish/fragments/related.html`) | Not updated for version 3. | The entry mentions only the message after version 1: "His reply contained the comments that version 2 takes up". The exchange about version 2 (his comments, his files, his permission) is recorded in `NOTES.md` (research log, 10 December) and in audit Section 6 (Privacy item), but not here. The entry on his preprint says "On 9 December 2026 arXiv still listed only version 1"; it is dated, so not false. | Add one sentence on the exchange about version 2, in the terms of the Privacy item. Refresh the arXiv sentence if it is checked again. |
| T5 | inaccuracy | Page, Revision history, version 3, second item (`publish/fragments/revision_v3.html`) | The claim about the correction term is false for r = 1. | The item says "with a correction term for multiplicity 1 and an odd number of values, which does not occur for boxes with all sides at least 2". A box [n] with r = 1 and odd n ≥ 3 has all sides at least 2 and multiplicity N/n = 1, so the term does occur. Yuan's Remark 2.5 uses the path P_3 as the example: the uncorrected bound gives 4, the true value is 3. The note's own value for r = 1 is ⌊n²/2⌋ − 1 (Section 1). The note restricts this correctly ("(r ≥ 2)" in (eq:U)), and so does audit Section 6 ("for r ≥ 2 and all sides at least 2"). | "… which does not occur for boxes of dimension at least 2 with all sides at least 2". |
| T6 | inaccuracy | Note, Section 1, lines 113–117: "Both upper bounds use … Fried … determines it for μ ≥ 2; [yuan, Theorem 2.3] gives it for every μ ≥ 1" | The antecedent of "Both" is ambiguous, and the attribution is incomplete. | "Both upper bounds" can mean the bounds of Fried and Yuan (lines 110–111) or those of Jiang and Yuan (the comparison just made). Jiang's upper bound uses the same quantity, and he determines it himself. His Lemma 3.2 (a construction plus an upper bound by the rearrangement inequality) gives the maximum of the sum of the x-distances over orderings of G_{a,b}: a²b/2 − 1 for even a, (a² − 1)b/2 for odd a. That is Fried's expression with d = a values of multiplicity μ = b, in the setting of his Theorem 3.1 (a, b > 2). In a paragraph that sorts out who contributed what, the sentence credits only Fried and Yuan for a maximum that Jiang (2014) had determined for his rectangles. | Name the bounds and credit Jiang, for example: "The upper bounds of Jiang, Fried and Yuan all use … Jiang [Lemma 3.2] determines it for the multisets of his theorem (d, μ ≥ 3), Fried for μ ≥ 2; [yuan] … for every μ ≥ 1 …". |
| T7 | suggestion | Note, Section 1, lines 114–117 | The condition d ≥ 2 is not stated. | Yuan's Theorem 2.3 assumes k ≥ 2 values; Fried's standing assumption is m, n ≥ 2. For d = 1 and μ = 1, "one less than Fried's expression" would give −1. | "… each of 1, …, d (d ≥ 2) exactly μ times". |
| T8 | suggestion | Note, Section 1, parenthesis after (eq:U), lines 123–125 | A reader comparing the note with Yuan's own summary will see a contradiction. | Yuan's abstract describes the correction term as "invisible in the planar case but not in higher dimensions", and his Section 1.3 says the same. The note says, correctly, that the term never occurs for sides ≥ 2. The two agree only once one knows Yuan's Remark 2.5 and Section 6.1: the term matters only when a side of length 1 is admitted (the box 1 × 1 × k, "degenerate boxes"). Audit Section 6 records that Yuan's suggestion (that the term explains the 2 × odd exception) was not adopted. The note does not give the reader this reason. | Add "(it matters only when sides of length 1 are admitted, [yuan, Remark 2.5])". |
| T9 | inaccuracy | README (Verification bullet; Artifacts links); page status table, row "Example 9, Remark 11"; page Limitations, item on Yuan's computations; `NOTES.md` lines 49 and 79; `revision_v3`, item "New:" | Statements about Yuan's files and about our check of them are written as facts. At the time of review they cannot be checked, and none of them is marked. | `publish/001/yuan_checks/`, `code/check_yuan_data.py` and `logs/check_yuan_data.log` do not exist yet, so the README links "files of J. Yuan" and "check of his data" are dead. The unmarked places are: (1) `NOTES.md` line 49 adds that the four counts of Remark 11 were "also reported by J. Yuan from his own enumeration (`yuan_checks/`)". (2) The status table says "J. Yuan reports that his own enumeration gives the same four counts of optimal orderings as Remark 11" (Remark 11 gives 8, 28, 464 and 48 for 2 × 3, 2 × 4, 3 × 3 and 2 × 2 × 2). (3) `NOTES.md` line 79 and the page Limitations say "his programs were not run, only his data files were checked against the results of this experiment". (4) `revision_v3` lists the directory and the check as new. | Mark these places DRAFT-RECHECK until the files are at hand, then check every value against the files. If the sentence on the four counts rests on his message rather than on his files, say so. |
| T10 | inaccuracy | Note, Section 9 (paragraph on version 3, Versions paragraph, acknowledgement); `revision_v3`, third item | A paragraph is announced that does not exist, and nothing marks this. | Section 9 says "It adds the module Consecutive, the account of his independent computations …". The list of version-3 changes names "in Section 8 … the paragraph on independent computations", and `revision_v3` names "a paragraph on the independent computations of J. Yuan". Section 8 of `paper/gridhp.tex` has no such paragraph. The brief expects this, but neither the note nor `revision_v3` marks these places, and no check scans the note (T15). | Mark them now. If the paragraph is not written, remove the announcements. |
| T11 | suggestion | README Limitations ("No human has reviewed the proofs, the formal statements or the account of prior work"); `NOTES.md` line 67 ("No human has checked the mathematics"); page Unresolved problems ("No human expert has checked the proofs, the formal statements or the account of prior work") | Read literally, these sentences are now contradicted by the documents themselves. | The acknowledgement and `NOTES.md` line 147 say that J. Yuan commented on the formal statement of Theorem 10 (a) and on the account of his own work in Section 1. He also recomputed counts (pending). The sentences remain true in their intended sense, namely that the note has not been reviewed. That statement is kept, and not blurred, in the title footnote, the README header, the page header, the page Limitations and the section on independent computations. | For example: "No human expert has reviewed the note …; the comments of J. Yuan on single points and his consistency check are not a review." Keep the not-reviewed statements as they are. |
| T12 | suggestion | Page, AI contribution, version 3 (`publish/fragments/ai.html`) | Jiang is missing from the sources said to have been read again. | The paragraph says the model "read the passages of the preprints of Yuan and Fried and of Fried's published paper on which the new sentences of Section 1 rest". But the new sentence "Compared with Jiang's theorem this adds …" rests on Jiang's Theorem 3.1, and `NOTES.md` line 147 lists Jiang's Theorem 3.1 among the passages read again. | Add Jiang's preprint. |
| T13 | suggestion | `revision_v3`, second item | The summary of the version-2 sentence comes close to the formulation that Yuan asked the note to avoid. | It reads "… the sentence of version 2, which said only that the ladders 2 × n were added and that the bound is valid for every multiplicity". Version 2 (archived tex, lines 110–113) actually said that Yuan gives a form of the bound valid for every multiplicity, and that Fried states the bound for multiplicities at least two. | "… and that Yuan's form of the bound is valid for every multiplicity (Fried's for multiplicities at least two)". |
| T14 | suggestion | Note, Section 9, Versions paragraph, first sentence | "Versions 1 (8 December 2026) and 2 (9 December 2026) remain available unchanged at the addresses given on the first page" is not exact for version 1. | The page of version 1 carries an archive notice and two adjusted links. README line 3, the page header and the revision history all say so ("Only the page of version 1 … received an archive notice and two adjusted links"). Version 2 had the same sentence for version 1 (archived tex, line 730). | "… remain available at the addresses given on the first page; the files of version 1 are as published, except its page, which carries an archive notice". If accepted, the Errors section ("found no error of version 2") should mention it, as R2 of the version-2 review did for version 1. |
| T15 | suggestion | `publish/build_index.py`, `check()` (lines 268–277); `publish/assemble.py` | The guard against DRAFT-RECHECK and private paths covers only `index.html` and `audit.html`. | `README.md` has 1 marker (Reproduce) and `NOTES.md` has 6 (lines 53, 71, 93, 96, 132, 147). These files and the note also contain the unmarked pending statements of T9 and T10. `assemble.py` checks only `SHA256SUMS` and that `v1/` and `v2/` are unchanged. | Before assembling, run the same scan over `README.md`, `NOTES.md`, `note.tex` and `audit/v3_review/`. |
| T16 | suggestion | `publish/build_index.py`, Revision history, entry for version 2 | The log names in this entry now point to the version-3 run. | The entry says "the script lean/verify.sh, run on 9 December 2026 … (logs/verify_fresh.log, logs/verify_fresh_time.txt)". On the version-3 page these paths hold the run of 10 December; the version-2 logs are in `v2/logs/`. | Write `v2/logs/verify_fresh.log` and `v2/logs/verify_fresh_time.txt` in that entry. |
| T17 | suggestion | README, Artifacts | The link "Lean build log" points to the build of version 1. | `logs/lake_build.log` begins "Tue Dec 8 08:51:45 CET 2026" and does not mention `Consecutive`. | Label it "Lean build log of version 1 (8 December 2026)", or point to `logs/verify_fresh.log`. |
| T18 | suggestion | `publish/fragments/code_intro.html` and `limitations.html` | "the ten definitions and the six statements displayed in Section 8": the count of definitions is off (carried over from version 2). | The listing has nine `def` (X, W, dist1, E, cls, S, excess, lengths, loss2) and one `variable` line. "Six statements" is right. | "nine definitions", or say what "ten" counts. |
| T19 | suggestion | `audit_6_v3`, 6.1, item Lean | "(14.9 GB in the run for version 2, with one module less; the reason for the difference was not investigated)" suggests that the extra module is the cause. | Every module imports all of Mathlib: `Upper.lean` and `ListModel.lean` import Mathlib, and the others import these. In both versions `leanchecker` runs once over all modules (`verify.sh` line 111). A 179-line module is therefore an unlikely cause of 7.5 GB more resident memory. | Drop "with one module less", or add that both runs load all of Mathlib. |

## What I checked

**Note**
- The v2 → v3 diff of the tex. All hunks lie in the title footnote, Section 1, Section 8 and Section 9; Sections 2 to 7 are identical.
- The new sentences of Section 1 against the saved texts of the sources:
  - Yuan, arXiv:2611.19908v1: Theorem 2.3, Remarks 2.4 and 2.5, Sections 1.3 and 3.1, and formula (6) in Section 6.1.
  - Fried's published paper: the standing assumption m, n ≥ 2 and Lemma 2.
  - Fried's arXiv version 4: Lemma 3, the same expression.
  - Jiang, arXiv:1401.6583: Theorem 3.1 (a, b > 2), Lemma 3.2 with its proof, and his remark on the ladders.
- Arithmetic:
  - Jiang's formula read for 2 × n gives n² + 2n − 3 for even n and M + 1 for odd n.
  - The three maxima (Jiang, Fried, Yuan) agree for μ ≥ 2, since 2⌊d/2⌋⌈d/2⌉ = ⌊d²/2⌋.
  - (eq:U) is formula (6) for r ≥ 2 and sides ≥ 2.
  - "One less" holds for μ = 1 and odd d ≥ 3 (P_3: 3 against 4).
- Section 8:
  - The W_ge remark, against the definition of central vertices (Section 3) and the first step of the proof of Proposition 5 (b).
  - "first form" and "last condition", against Theorem 10 (a) and the order (E1), (E3), (E4), (E2) in `optimal_iff_even`.
  - The module list, and the line count (15 files, 3,794 lines).
  - The run paragraph in its corrected form.
- Section 9: limitations, the version-3 paragraph, the Versions paragraph and the acknowledgement; also the title footnote and the date.
- A Tectonic build of the reviewed tex: 10 pages, no overfull or underfull boxes. Earlier in the review: 23 labels and 16 references, as in version 2.

**Lean**
- Compared with `publish/archive/v2/001/lean`: only `Consecutive.lean` is new, and only `GridHP.lean` and `verify.sh` changed.
- `Consecutive.lean` (179 lines): read in full.
- A scratch test file, appended to a copy of the module and compiled in the provided project copy:
  - `#print axioms` for `card_classes_eq`, `changes_eq_iff_consecutive`, `optimal_iff_even_consecutive`, `run_start`, `card_image_eq_iff`, `image_cls_comp`, `W_ge`, `W_eq_card_iff`, `cls_eq_iff`, `loss2_eq_zero_iff`, `loss2_eq_two_iff` and `card_classes`. All depend only on `propext`, `Classical.choice` and `Quot.sound`.
  - A proof that the formal condition ("s ≤ t ≤ u and equal classes at s and u imply the same class at t") is equivalent to "for every class, its positions form an interval".
  - The instance 2 × 4, where `card_classes_eq` gives 2 classes.
- Hypotheses, against Theorem 10 (a): an even side i0 (so k ≥ 1), all sides ≥ 2, D not 2 × odd, and a bijective ordering. Bijectivity is needed so that every class occurs.
- The partition into classes does not depend on the choice of i0. By hand: the patterns for another even side i1 are those for i0 xor-ed with their i1-component.
- `optimal_iff_even_consecutive` is closed by `rw` with `optimal_iff_even` and `changes_eq_iff_consecutive`, so its statement is exactly the one the note describes.
- `GridHP.lean` and `verify.sh` agree: 13 `#print axioms` lines, 13 names in MAIN, a count check of 13, and 15 modules found by `find`.
- `code/lean_ascii.py --check` on the reviewed note reports "all blocks identical to the Lean sources". Its diff to version 2 only adds the block "cons".

**Fresh run** (`logs/verify_fresh.log`, `logs/verify_fresh_time.txt`)
- Durations from the step times: download 72 s; build and axiom check 59 s; kernel replay 476 s (7.9 min); in total 607.08 s (10.1 min).
- 9 packages at the pinned commits, 8,690 prebuilt files, 13 axiom lines, and "leanchecker: OK (15 modules)".
- Maximum resident set size 22,355,574,784 bytes (22.4 GB). The last three lines of the time file are the shell's own figures (peak memory footprint 1.7 MB), as `NOTES.md` says.
- The 20 source checksums that the script prints agree with the current files.
- The version-2 figures quoted for comparison agree with the archived logs: 566.78 s, 14,921,285,632 bytes, replay 7.4 min.
- The disk figures (8.17 GB + 0.46 GB, about 8.6 GB) agree with `du -sk` of the directories of that run.

**Page, README, NOTES**
- All changed fragments and the generator, read in full.
- Both pages regenerated from the current fragments in a scratch copy (DRYRUN=1) and compared with the staged pages.
- Checksums of the staged note files against version 2.
- The links to the new files.
- The credit form "Jiajun Yuan (arXiv:2611.19908)": it is used in the section on independent computations, which comes before the status table on the page, and in README and NOTES.
- The material size: 155 files and 1,376,542 bytes before Yuan's files and the version-3 note, so "about 1.4 MB" is right for now.

## What I did not check

- Sections 2 to 7 of the note, and the Lean modules other than `Consecutive`. Both are unchanged since version 2.
- J. Yuan's files, `code/check_yuan_data.py`, the note's paragraph and the page section on his computations, and the DRAFT-RECHECK places that wait for them. None of these existed yet.
- I did not run `verify.sh`, `lake build` or `leanchecker` myself, as this was not permitted. The kernel replay rests on the log.
- Anything that needs the network: the arXiv status of Yuan's preprint, the certXiv record, repository commit 4c5c464, and the live site.
- The private correspondence, which I did not open. Whether J. Yuan's comments and conditions are reported correctly rests on the brief.
- I cite source passages by theorem, lemma or section number and paraphrase them. The only direct quotation is the one from Yuan's abstract in T8.
