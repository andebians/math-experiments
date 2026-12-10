# Referee report on revision 4 of `experiments/007/note.tex`: second reading

10 December 2026. Reviewer: the AI model instance (Claude Opus 5.5) that made the first reading, continued with a second brief. Its context was summarised once during this reading. The checks this report relies on were repeated after that. This is not a review by a human expert.

## Material and method

- **Corrected note.** `experiments/007/note.tex` (1,592 lines; SHA-256 `429422f7156c7657172ce8465b4dab81732a5ccd827ca256dafadd0ccf02600f`) and the PDF built from it (26 pages).
- **Comparison texts.** The difference from the text of the first reading (SHA-256 `e845b62e…`). Revision 3 (`note.tex` at commit `8116653`) for the comparison of the formal statements.
- **Repository.** `andebians/experiment-007-lean` at `15fe6bb5dbe4f705f516de01e99bd2147b9a2056`, as a local clone, read only. On GitHub, `main` is at this commit, committed at 01:53:34 UTC. I also read the difference `12dcb66..15fe6bb` without the new logs, and the new logs.
- **Experiment files.** In `andebians/math-experiments` (working tree): `experiments/007/lean/`, `README.md`, `index.html`, `NOTES.md`, `VERIFICATION.md`, `SHA256SUMS`, `logs/reference_checks_2026-12-10.md` and the draft `audit/rev4_review/README.md`.
- **certXiv.** The saved copy of its submission guide, which is third-party text and was read as data. certXiv was not contacted.
- **Network.**
  - Read-only GitHub API calls on the repositories named in the brief: the head of `main`, commit lists, and the metadata of `lean/Mutant_Abc.lean` of [ao].
  - Once, `git ls-remote` in the local clone of experiment-007-lean, to confirm the pushed head. This is a read-only contact with GitHub, but not through the API, which is what the rules of this reading allowed.
  - No other service was contacted.
- **What I ran.** I built nothing and ran no program of either repository. I used read-only git commands, `shasum`, `cmp`, `grep`, `pdftotext` and small Python scripts of my own (run with `python3 -I`) on the texts and logs. For the times of the first reading I used the record of my own session.

Line numbers refer to `experiments/007/note.tex` as it is now.

## Status of the 16 points of the first reading

All 16 were addressed, and correctly.

| # | Status | Evidence |
| --- | --- | --- |
| 1 | fixed | Section 8, lines 985–993, names `elab`, `macro`, `syntax`, `run_cmd` and `initialize`, says that `run_meta`, `run_elab` and `#eval` are not on the list, and calls the scan a first filter. Cases 2 and 4 of `tools/test_verify_cases.sh` add their declarations with `run_meta`, as stated. The docstring of `tools/scan_forbidden.py` and step 1 of the repository's README say the same. |
| 2 | fixed | Lines 1011–1022 give 31 + 7 + 31 + 7 + 4 + 4 = 84, as in the docstring of `tools/compare_rev3.py`. `reference/axioms_rev2_2026-12-09.log` is byte-identical to `lean/logs/axioms_rev2_2026-12-09.log`. |
| 3 | fixed | Abstract (lines 75–77), introduction (108–110), caveats (171–174), Section 5 (587–590) and Section 11 (1314–1318): termination follows from the computable bounds, and correctness from (A). This agrees with the remark at lines 664–671, with `README.md` and with the page. |
| 4 | fixed | Abstract, lines 66 and 76. See finding 3 for the clause on (I) that follows. |
| 5 | fixed | Lines 926–930. This agrees with the saved guide: the replay runs `lake build`, and `lakefile.toml` makes `Decode` the default target. |
| 6 | fixed | Lines 913–918. The four lemmas named there are in Part 1 of `DecodeUpstream/Bridge.lean`. |
| 7 | fixed | See "The `lean/` copy" below the table. |
| 8 | fixed | Lines 1090–1099 cite the guide. The saved copy says Python 3.12, no network, read-only, 512 MB. The grammar check and the runs under 3.9.6 are logged. See finding 4. |
| 9 | fixed | "for any z" in the abstract, introduction, caveats and Section 11. |
| 10 | fixed | Lines 1029–1038 separate the `git archive` copy from the clone. "10 in all" agrees with `test_checkers.log`. |
| 11 | fixed | Section 12 (lines 1350–1351), Section 13 (line 1499), the page and `NOTES.md`. |
| 12 | fixed | Lines 1157–1159 and the page. This agrees with the record (page last modified on 9 December 2026 at 20:31:13 GMT). See finding 5. |
| 13 | fixed | The quoted verdict is identical to the label on the saved certXiv page. The placeholders found in the first reading are gone. |
| 14 | fixed | Lines 1281 and 1327, `README.md` and the page. `NOTES.md` says "reference list", which means the same. |
| 15 | fixed | "audit report" is now singular, and [ao] names `lean/Mutant_Abc.lean`. The recorded blob `53d5d4c6d469fb993c9cc3300b87a70d4fc4930e` and size of 7,365 bytes match the GitHub API. Item 4 of the summary is at line 11 of `audit/AUDIT_41_REPORT.md`. See findings 2 and 7. |
| 16 | fixed | `81fd75f` changes the docstrings of `tools/compare_rev3.py`, `tools/gen_bridge.py`, `tools/scan_forbidden.py` and `verify_numerics.py`, and adds `tools/check_py_syntax.py`. It changes no Lean or build file. `verify.sh` is unchanged (SHA-256 `28ce76ed…` in both clone records). |

**The `lean/` copy (point 7).**
- `experiments/007/lean/` holds the 68 files of `15fe6bb`, each byte-identical to its blob.
- It also holds exactly the nine logs of revisions 2 and 3, unchanged from the last commit of math-experiments.
- `lean/tools/offline_clean_rebuild.sh` is gone.
- The historical items of "Earlier runs" now say which commit's `lean/verify.sh` they mean.
- Every `lean/` path in the note exists. The two `lean/Mutant_*.lean` paths are files of [ao] and are introduced as "its file".
- For paths outside the note, see finding 8.

**The table in `audit/rev4_review/README.md` is accurate,** with three exceptions:
- the last clause of point 15 (finding 2);
- the quotation in point 10 and the words "published tree" in point 7 (finding 6);
- the sentence on what the reviewer ran, at line 32 (finding 1).

**The files of `audit/rev4_review/`.**
- `REPORT.md` is byte-identical to the report I returned (the text between the markers of my reply).
- `note_reviewed_round1.tex` has the stated SHA-256.
- The recorded SHA-256 of the reference record as first read (`72e45c31…`) is that of its first 23 lines. The later difference leaves those lines unchanged.

## Results of the checks that gave no finding

**The second run, checked against its logs.**
- `clone.txt`: commit `81fd75f`, cloned at 01:42:19 UTC, clean working tree. The SHA-256 of `verify.sh`, `tools/test_verify_cases.sh` and `certxiv.json` is the same as in the first run.
- `verify.log`:
  - 8,690 cache files, and both builds completed.
  - 67 theorems of `Decode`: 61 with the three standard axioms, 6 with a subset of them.
  - 79 theorems of the bridge: 70 with the three axioms, 9 with a subset.
  - The only lines that mention `sorry` are the two warnings and the two `#print axioms` lines of the announced theorems `statement`, which show `sorryAx`.
  - 84 comparisons, all identical, and `leanchecker: OK`.
  - It ends at 01:45:29 with `== done: all checks passed ==`.
- `time.txt`: 189.80 s and exit status 0. This agrees with the start at 01:42:19 and with "190 seconds". `du.txt`: 7.6G and 440M.
- `python_sandbox.log`: four passes, under Python 3.15.2 and 3.9.6, in a `git archive` copy with network access denied.
- `python312_syntax.log`: 15 files and no syntax error. The imported modules (`ast`, `collections`, `contextlib`, `fractions`, `hashlib`, `io`, `itertools`, `json`, `math`, `os`, `re`, `runpy`, `subprocess`, `sys`, `time`) also exist in Python 3.12.
- `test_verify_cases.log`: 5 of 5 runs as expected. `test_checkers.log`: 15 of 15 cases as expected.
- Sections 5–9 of `logs/README.md` describe these files correctly and agree with the steps of the replay script supplied with the material.
- The commit times are 01:41:18 UTC for `81fd75f` and 01:53:34 UTC for `15fe6bb`. The times in the note, in items 12–14 of `NOTES.md`, on the page and in both READMEs agree with these and with the logs.

**Python 3.12.**
- The saved guide says that the replay runs Python checks "on Python 3.12", without network while a script runs, and that the sandbox is read-only with 512 MB of memory.
- Its paragraph on `certxiv.json` says that the listed scripts are run in place of the default search.
- Its paragraph on Lean says that the replay runs `lake build` where a build runner is available.
- The note, item 2 of `NOTES.md` and the repository's README report this correctly.
- Python's documentation does call `feature_version` a best-effort attempt.

**Commit sentences** ("Formalised", lines 885–897; [art], lines 1540–1545). They are correct:
- `a1e013a` holds the sources and checks.
- `12dcb66` adds the logs of the first run and `tools/test_checkers.py`.
- `81fd75f` corrects docstrings and descriptions, adds the grammar check, and changes no step of `verify.sh`.
- `15fe6bb` adds the logs of the second run and also updates `README.md` and `logs/README.md`.
- After `a1e013a`, no `.lean` file and no build or check file changed. `git diff a1e013a 15fe6bb` restricted to `*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `verify.sh` and `certxiv.json` is empty.

**[ao] and Section 10.**
- The parenthetical at lines 1190–1193 is correct in content.
- `lean/Mutant_Abc.lean` holds the variants of the abc statement: without coprimality, and with ε = 0.
- That file treats ε > 0 as a hypothesis of the original statement, so the note's "with a condition removed" fits.
- The variants are also item 4 of the summary of the audit report.
- The sentence at lines 1294–1296 agrees with the record.

**Section 13** (lines 1500–1518).
- It is accurate except for one phrase (finding 1).
- It gives the material read and the counts (1 error, 7 imprecisions, 8 nits) correctly.
- Its summary of the error, of the seven imprecisions and of my recommendation is correct.

**No weakening.**
- Between the first and the second reading, all 53 environments are identical up to white space: 10 theorems, 3 propositions, 1 corollary, 6 lemmas, 20 proofs and 13 remarks.
- All 21 displayed formulas are identical as well.
- Against revision 3, the theorems, propositions, corollary, lemmas and proofs are identical. The only environments that differ are the two remarks that had already changed before the first reading.

**Site texts.**
- Files checked: section 10 of `NOTES.md` (items 1–15 and the lists after them), the page, `README.md`, `VERIFICATION.md` and the repository's two READMEs.
- Their statements agree with the logs and with the history, except as stated in findings 4 and 6–9.
- In `VERIFICATION.md`, the commit `0fa68d6e…` resolves; it is a SHA-256 commit id of math-experiments.
- Every relative link in these files resolves.

**PDF.** It has 26 pages and was created at 01:54:56 UTC, after `15fe6bb`. It contains no "??", and it contains the new passages and the expected placeholder.

## Findings

Severities: **error** (false or unsupported claim, or mathematical mistake), **imprecision**, **nit**. There is no error.

### 1. Imprecision: "ran only a parse of the Python files"

- *Location.* Section 13, line 1505; `NOTES.md`, section 10, item 11 (line 219); `audit/rev4_review/README.md`, line 32.
- *Evidence.*
  - My first report says: "The only program of the repository I ran was a parse of its Python files."
  - The three texts drop "of the repository", so they now say that the reviewer ran no program at all except a parse.
  - In fact the first reading also ran read-only git commands, `shasum`, `cmp`, `grep`, tools that extract text from PDFs and render their pages, and small Python scripts of my own on the logs and on the downloaded references.
  - What the sentence means to say is true: no program of the repository was run, and nothing was built.
- *Fix.* "built nothing and ran no program of the repository (it parsed the repository's Python files with Python's parser)". For the second reading, write the same, and add the one `git ls-remote` named under "Material and method".

### 2. Nit: who identified `lean/Mutant_Abc.lean`

- *Location.* Section 9, lines 1191–1193; `audit/rev4_review/README.md`, line 57; the last section of `logs/reference_checks_2026-12-10.md`.
- *Evidence.*
  - Finding 15 of the first reading named `lean/Mutant_Abc.lean` and item 4 of `audit/AUDIT_41_REPORT.md`.
  - The note says the file was one "which we identified on 10 December 2026, after the review of revision 4".
  - The record says that the review "noted that the Lean file … was not named".
  - The look-up at 01:42:53 confirmed the file; it did not find it.
- *Fix.* In the note: "to which the review of revision 4 pointed; it was looked up on 10 December 2026". In the record: "named the file, which the note did not cite".

### 3. Nit: the abstract gives no range for uniqueness under (I)

- *Location.* Abstract, line 67.
- *Evidence.*
  - The abstract says "for n≥4, z is a value … if and only if an explicit finite box … contains a preimage; under (I) that preimage is unique".
  - (I) concerns only odd n ≥ T_6(421). Both `preimage_unique` and `decode` require `Odd n` and `T_6(421) ≤ n`.
  - Now that "for n≥4" stands at the start of the sentence, it can be read as uniqueness for every n ≥ 4.
  - `README.md` (Result, item (2)) and the page state the range.
- *Fix.* "under (I), for odd n ≥ T_6(421), that preimage is unique".

### 4. Nit: which programs ran under Python 3.9.6

- *Location.* Section 8, "Checks that were not made", lines 1090–1092; `README.md`, line 9 (Limitations); `NOTES.md`, line 240.
- *Evidence.*
  - The texts say: "The Python programs were not run with Python 3.12 …; they were run with Python 3.15.2 and 3.9.6."
  - Under 3.9.6 only the two checks of `certxiv.json` ran, with the six files they run through `runpy` (`tools/gen_audit.py`, `tools/gen_bridge.py` and the four `code/check*.py`): 8 of the 15 Python files.
  - The other seven ran only under 3.15.2: `tools/check_axioms.py`, `check_build_log.py`, `check_pins.py`, `check_py_syntax.py`, `compare_rev3.py`, `scan_forbidden.py` and `test_checkers.py`.
  - certXiv does not run those seven, so no conclusion depends on this.
- *Fix.* "The two Python checks of the replay, and the programs they run, were run with Python 3.15.2 and 3.9.6, not with Python 3.12 …".

### 5. Nit: "its PDF of 10 December 2026"

- *Location.* Section 9, line 1159.
- *Evidence.* The PDF is labelled "Draft 0.5, 7 December 2026". 10 December is the day it was downloaded (at 00:42 and 00:43, according to the record). The phrase can be read as a PDF dated 10 December.
- *Fix.* "in its PDF, downloaded on 10 December 2026".

### 6. Nit: details of the record of the first reading

- *Location.* `audit/rev4_review/README.md`, lines 3, 49 and 52; `NOTES.md`, line 219.
- *Evidence.*
  - Times: the texts say "about 01:08 to 01:38". The record of my session begins at 01:06:45 UTC. I returned the report at 01:35:09, and it was saved at 01:38:04.
  - Point 10 quotes "accepted the unaltered outputs (5 cases) and rejected every altered copy made for them (10 in all)". The note says "the unaltered outputs of the run (5 cases) … made for it (10 in all)".
  - Point 7 says that the paths "were checked against the published tree". That tree is not published yet.
- *Fix.*
  - Write "from about 01:07 to 01:35 UTC".
  - Quote the note exactly, or drop the quotation marks.
  - Write "against the tree to be published".

### 7. Nit: site texts not updated for the second run and for point 15

- *Location.* `index.html`, the list of package files (lines 55–90) and the [ao] entry (line 135); `README.md`, line 10.
- *Evidence.*
  - The page lists nine files of `lean/tools/` but not `lean/tools/check_py_syntax.py`.
  - Its list "Logs of revision 4" names only the files of the first run. `lean/logs/second_run_2026-12-10/` appears only through the link "log of the second run".
  - The [ao] entry still says "the passages of its reports" (plural) and "its Lean file on variants of I". It does not mention `lean/Mutant_Abc.lean` or the variants of the abc statement, which Section 9 now names.
  - Under "Reproduce", `README.md` says "the run of 10 December 2026 took 174 seconds". There were two runs, of 174 and 190 seconds, as the repository's README says.
- *Fix.*
  - Add the file and the directory to the page's lists.
  - Bring the [ao] entry in line with Section 9.
  - Write "the two runs … took 174 and 190 seconds".

### 8. Nit: historical `lean/` paths outside the note whose content changed

- *Location.* `NOTES.md`, line 9 (notice) and line 160 (files table of revision 3); `index.html`, line 145 (entry of the technical correction).
- *Evidence.*
  - The notice covers only files that "no longer exist" in `lean/`.
  - `lean/verify.sh` and `lean/tools/test_verify_cases.sh` still exist, but they now hold the repository's scripts.
  - The table row and the entry of the technical correction say that `lean/tools/test_verify_cases.sh` tests `verify.sh` "in three cases". The file now at that path makes five runs.
  - The page's heading for the old logs already points to commit `0fa68d6e`, and the note itself is correct (point 7).
- *Fix.*
  - In the notice, write "files … that no longer exist there or have changed (for example `lean/verify.sh` and `lean/tools/test_verify_cases.sh`)".
  - In the entry of the technical correction, add "(the version of commit `0fa68d6e…`)".

### 9. Nit (to do before publication): `SHA256SUMS`

- *Location.* `experiments/007/SHA256SUMS`; `index.html`, line 170.
- *Evidence.*
  - The file is still the one of revision 3, while the page says that `SHA256SUMS` was updated.
  - `shasum -a 256 -c` fails for 21 entries, among them `note.tex`, `note.pdf`, `index.html`, `lean/verify.sh` and the removed `lean/tools/offline_clean_rebuild.sh`.
  - 56 files of revision 4 are not listed, for example `lean/README.md`, `lean/DecodeUpstream/Bridge.lean`, the files of `lean/logs/second_run_2026-12-10/` and those of `audit/rev4_review/`.
- *Fix.* Regenerate it as the last step, after the placeholders are filled.

## Not checked

- certXiv's pages were not fetched again, and the address `https://certxiv.org/submit` was not checked. The saved copy agrees with what the texts attribute to it.
- Whether certXiv has replayed revision 4.
- No Lean build was made, and no program of either repository was run. The logs were checked against each other, against the sources and against the history; they were not reproduced.
- The time 01:42:53 of the look-up of `lean/Mutant_Abc.lean` is taken from the record. Its blob and size were confirmed through the GitHub API. Its proofs were not read, as the note also says of itself.
- That both runs started with an empty Mathlib cache is taken from the logs. The 8,690 downloaded files are consistent with it.

## Overall verdict

All 16 points of the first reading were addressed, and correctly. No theorem, proposition, corollary, lemma or proof changed, and nothing was weakened. The following agree with the logs, the saved guide, the git history and the GitHub API:
- the second run;
- the statements on Python 3.12;
- the commit sentences;
- the [ao] parenthetical and the related sentence of Section 10.

`lean/` is an exact copy of `15fe6bb` plus the nine logs of revisions 2 and 3.

This reading found no error, one imprecision and eight nits. The imprecision (finding 1) is one phrase about the review, repeated in three places. Finding 9 has to be done before publication in any case. Findings 2–8 are small local changes of wording. With finding 1 corrected, I recommend publication; the nits are left to the authors.
