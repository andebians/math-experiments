# Review of revision 4 before publication

On 10 December 2026, from about 01:07 to 01:35 UTC, a second AI model instance (Claude Opus 5.5),
started with a fresh context and not given the reasoning of the session that wrote revision 4,
reviewed the revised note and the repository
[andebians/experiment-007-lean](https://github.com/andebians/experiment-007-lean).  It then read
the corrections a second time.  These were reviews by an AI system, not by a human expert.

## Files

| File | Content |
| --- | --- |
| `REPORT.md` | the report of the first reading, unedited (the reviewer returned it as text, and it was saved without change) |
| `REPORT_round2.md` | the report of the second reading, unedited |
| `note_reviewed_round1.tex` | the note as read in the first reading (SHA-256 `e845b62e2c83a9d9ecc86cbd965e2a15430544fd08139a8beec5c10ad3f448fc`) |
| `changes_after_review.diff` | the differences between the forms read in the first reading and the published forms of `note.tex` and `logs/reference_checks_2026-12-10.md` |

## What the reviewer was given

- the note as above, and the PDF built from it;
- revision 3 of the note (commit `8116653` of this repository) and the difference between the two;
- the review of certXiv of revision 3 (third-party text, which the reviewer treated as data);
- the repository experiment-007-lean at commits `a1e013a7d8e3edc55eef858a852ca7c7496526e7` and
  `12dcb66693ed39cb4c6dba1e8bf0f57830d53cb9`, as a local clone, read only;
- the Lean package and the logs of revisions 2 and 3 in `lean/`, and the history of both
  repositories;
- `logs/reference_checks_2026-12-10.md` as it then was (SHA-256
  `72e45c31b7246e4d613e212d7d2a87ca5e0cc95d0029333ff058a80303fcb910`), and the downloaded
  references.

It made read-only calls to the GitHub API and contacted no other service, in particular not
certXiv.  It built nothing and ran no program of the repository (it parsed the repository's Python
files with Python's parser).

## Result of the first reading

No mathematical error.  The reviewer confirmed that the 20 theorems, propositions, corollaries and
lemmas and their proofs are those of revision 3, and it confirmed the Lean figures, the dated runs
and the references wherever it could check them.  It recommended publication after corrections
and made 16 points: one error, seven imprecisions and eight nits.

| # | Kind | Point | What was done |
| --- | --- | --- | --- |
| 1 | error | Section 8 said that the source scan covers the commands that define or run metaprograms; `run_meta`, `run_elab` and `#eval` are not on its list. | Section 8 names the commands on the list, says which are not on it, calls the scan a first filter, and points to the test of `verify.sh` in which declarations added with `run_meta` are caught by later checks.  The docstring of `tools/scan_forbidden.py` and the README of the repository say the same (commit `81fd75f`). |
| 2 | imprecision | The description of the "84 comparisons" covered 76 of them, and named a file of this repository instead of the compared file. | Section 8 lists all 84 (31 + 7 statements and definitions of the bridge, 31 + 7 + 4 of `Decode`, 4 checks of `sorryAx`) and names `reference/axioms_rev2_2026-12-09.log` of the repository as an unchanged copy of `lean/logs/axioms_rev2_2026-12-09.log`. |
| 3 | imprecision | Abstract, caveats and Section 11 attached hypothesis A to the computability of the bounds and the termination of the search; A gives its correctness. | Abstract, introduction, caveats, Section 5 and Section 11: the box has bounds computable from z, so the search terminates; under A it decides.  The same on the experiment page and in `README.md`. |
| 4 | imprecision | The abstract stated the box and the decision without the range n ≥ 4. | "for n ≥ 4" added to both statements. |
| 5 | imprecision | The note did not say that a replay by certXiv builds only the default library and so does not check the bridge. | Sentence added in Section 8 ("Formalised"). |
| 6 | imprecision | The restated theorems contain `Abc2`, `AbcPow`, `searchBound` and `searchBound4`, which are written with the copies, not with the announced definitions. | Section 8 says so and names the lemmas of Part 1 that prove their announced forms; "as printed by Lean" the statements are those of revision 3. |
| 7 | imprecision | `lean/` was not yet a copy of the repository, and historical uses of `lean/verify.sh` would change meaning after the copy. | `lean/` is now a copy of the repository at its last commit of revision 4, with the logs of revisions 2 and 3 kept; Section 8 says so.  The historical passages now say "the script `verify.sh` of revision 2 (`lean/verify.sh` of commit `18ceec1…`)", and "Earlier runs" begins with a sentence on what `lean/verify.sh` means in which commit.  Every path under `lean/` named in the note was checked against the files of this revision before publication. |
| 8 | imprecision | The statements on Python 3.12 were not documented. | Section 8 cites certXiv's submission guide (https://certxiv.org/submit, read on 10 December 2026).  The script `tools/check_py_syntax.py` (commit `81fd75f`) was run in the second run (`lean/logs/second_run_2026-12-10/python312_syntax.log`) and is called a best-effort check.  The Python checks were also run under Python 3.9.6. |
| 9 | nit | "at any size of interest" suggests that small inputs might be feasible. | "for any z". |
| 10 | nit | The paragraph on the tests after the run did not separate the copy used for the Python checks from the clone, and "10 altered copies" could be read per check. | Rewritten: the Python checks ran in a copy made with `git archive`, the other two tests in the clone; the checkers "accepted the unaltered outputs of the run (5 cases) and rejected every altered copy made for it (10 in all)". |
| 11 | nit | "No statement of this note changed", next to a list of changed remarks. | "No theorem, proposition, corollary or lemma, and no proof, changed" in Sections 12 and 13 of the note, on the experiment page and in `NOTES.md`. |
| 12 | nit | [rub] "is still Draft 0.5" although its page was modified after the earlier readings. | "still labelled Draft 0.5 … (its page was last modified on 9 December 2026 at 20:31) … found again in its PDF of 10 December 2026"; the same on the experiment page. |
| 13 | nit | The verdict of certXiv was quoted as "major revisions"; two placeholders were still in the texts. | The label is quoted exactly ("Conditional — Major Revisions Needed (50–69)") in the note, on the experiment page and in `NOTES.md`; the placeholders were replaced by the description of this review. |
| 14 | nit | Two different wordings on what was seen of [hir]. | "only the abstract and the list of references were seen" everywhere. |
| 15 | nit | [ao]: "audit reports" in the plural; the Lean file on the abc variants was not named. | "audit report"; the reference names `lean/Mutant_Abc.lean`, which the review had named and which was then looked up through the GitHub API at 01:42:53 (recorded at the end of `logs/reference_checks_2026-12-10.md`); the note says so. |
| 16 | nit | Stale references in docstrings of the repository. | Corrected in commit `81fd75fe79ba4ca72378946e6c05c7a9c72824e5`, which changes no Lean file and no step of `verify.sh`; `verify.sh` was then run again from a fresh clone of that commit, with an empty Mathlib cache, and passed (`lean/logs/second_run_2026-12-10/`). |

## Second reading

On 10 December 2026, from about 01:56 to 02:15 UTC, the same instance, continued with a second
brief, read the corrections: the corrected note and its difference from the first reading, the
repository at commit `15fe6bb5dbe4f705f516de01e99bd2147b9a2056` with the logs of the second run,
the copy in `lean/`, the site texts, this file in draft, and a copy of certXiv's submission guide
saved on 10 December 2026.  Its context was summarised once during the reading; it reports that it
repeated the checks its report relies on after that.  It made read-only calls to the GitHub API
and once ran `git ls-remote` in the clone of the repository, a read-only contact with GitHub
outside the API, which its brief did not provide for; it contacted no other service, built
nothing and ran no program of either repository.

Result: all 16 points addressed, and correctly; no error; no theorem, proposition, corollary,
lemma or proof changed, and nothing weakened; `lean/` is an exact copy of the repository at
`15fe6bb` plus the nine logs of revisions 2 and 3.  It made one imprecision and eight nits, all
addressed before publication without a third reading:

| # | Kind | Point | What was done |
| --- | --- | --- | --- |
| 1 | imprecision | Section 13 of the note, `NOTES.md` and this file said that the reviewer ran only a parse of the Python files; it also ran read-only git commands, text tools and scripts of its own. | All three now say that it built nothing and ran no program of the repository (it parsed the repository's Python files with Python's parser). |
| 2 | nit | The note said that "we identified" `lean/Mutant_Abc.lean`; the review had named it. | The note says that the review pointed to the file and that it was looked up on 10 December 2026; the record of the reference checks and point 15 above say the same. |
| 3 | nit | The abstract gave no range for the uniqueness under I. | "under (I), for the odd n above its threshold, that preimage is unique". |
| 4 | nit | Only the two Python checks of the replay, and the programs they run, were run under Python 3.9.6, not all Python programs. | Section 8 of the note, `README.md`, `NOTES.md` and the page say which programs ran under which version. |
| 5 | nit | "its PDF of 10 December 2026" could be read as a date of the PDF. | "its PDF, downloaded on 10 December 2026". |
| 6 | nit | The times of the first reading, a quotation in point 10 and the words "published tree" in point 7 of this file. | Corrected; the times are those of the reviewer's record (from 01:06:45; report returned at 01:35:09). |
| 7 | nit | The page did not list `lean/tools/check_py_syntax.py` and the logs of the second run, its entry on [ao] did not match Section 9, and `README.md` gave one run time. | Added and corrected. |
| 8 | nit | Historical paths under `lean/` outside the note whose content changed (`lean/verify.sh`, `lean/tools/test_verify_cases.sh`). | The notice at the top of `NOTES.md` now also covers changed files, and the page's entry on the technical correction names the version of commit `0fa68d6e`. |
| 9 | nit | `SHA256SUMS` was still that of revision 3. | Regenerated as the last step before publication. |
