<!-- Second reading by the same instance (Claude Opus 5.5), 10 December 2026: the corrections made after
its report REPORT.md and the parts on the files of J. Yuan, which arrived after that report. The
instance had read access only; the main session saved the reading from its final message. The text
below is unchanged. The note source in the state read is note_second_reading_version.tex in this
directory. It read the first archive of J. Yuan (10 December 2026), which on 11 December was replaced
at his request by a corrected one (audit.html, Sections 6.1 and 6.3). What was done about the new
findings S1-S7: audit.html, Section 6.3. -->

# Second reading of the corrections of version 3 of experiment 001

I am the separate instance of Claude Opus 5.5 that wrote `REPORT.md` in this directory. On 10 December 2026 I read two things: the corrections made in response to that report (T1–T19), and the new parts on the files of J. Yuan, which arrived after it. I had read access only. I did not run his programs, `build_index.py` or `assemble.py`. I did not open the correspondence and had no network access. The files were read in their state of 14:41 CET; at 14:50 they were unchanged. Paths are relative to the alpha-research directory.

SHA-256 prefixes of the files read:
- `paper/gridhp.tex` (= `publish/001/note.tex`): fd4dd4ee0f69
- `paper/gridhp.pdf` (= `publish/001/note.pdf`): 424feb05eab7
- `publish/001/README.md`: 09af4d23e667
- `publish/001/NOTES.md`: 33aa61804a65
- `publish/build_index.py`: c43a3b3d579b
- `publish/assemble.py`: b573f225fb92
- `publish/001/code/check_yuan_data.py`: d092f71549df
- `publish/001/logs/check_yuan_data.log`: a3f226269fb8
- `publish/001/yuan_checks/yuan-checks.zip`: 2e127e8f6074
- `publish/001/yuan_checks/README.md`: 8acd70bb65bf
- `publish/fragments/audit_6_v3.html`: 3107e75d88c1
- `publish/fragments/independent.html`: b207990a8585
- The Lean files still have the prefixes listed in `REPORT.md`.

## Verdict

- **Corrections: all 19 findings are fixed.**
  - Two corrections leave a small residue: T1 (the PDF freshness test uses modification times) and T14 (see S7).
  - Two corrections exposed new problems: T10 leads to S1, and T11 to S2.
  - The mathematics is unchanged, and so are the Lean files.
- **Yuan's files: one error (S1).**
  - Every number stated about his files is right, and `code/check_yuan_data.py` checks what the texts say it checks.
  - But the eight files `ord_*.txt` are byte-identical to the output of this experiment's own `code/construct_v2.py`.
  - The note, the README, the page and our `yuan_checks/README.md` nevertheless count them among what he "recomputed … with his own programs", and among "all nine orderings". This must be corrected before publication.
- **"Not reviewed":**
  - No text presents his computations as a review.
  - The statement that the note has not been reviewed by a human expert stands in the title footnote, in Sections 8 and 9 of the note, in the README header and on the page.
  - However:
    - S1 overstates the independent support.
    - Two descriptions rest on his message or his README rather than on his files (S3, S4).
    - The Role-of-AI paragraph of the note still says that no human check of the mathematics is recorded, which its new Section 8 contradicts (S2).
- **Privacy:** his files contain his name, his arXiv number and references to his reply, and nothing else personal. The archive has no comments and no extra fields.
- **Not marked:** some places need updating after this reading but carry no DRAFT-RECHECK marker (S6).

## Corrections of T1–T19

| Finding | Status | Comment |
|---|---|---|
| T1 (staged release was not version 3) | fixed | `note.tex` and `note.pdf` are byte-identical to `paper/gridhp.tex` and `.pdf`. A fresh Tectonic build of the tex has 10 pages, no overfull or underfull box, and the same text as the staged PDF. The staged pages contain every current fragment, and `SHA256SUMS` verifies (180 files). `assemble.py` now does three things: it compares `note.*` with `paper/`, it requires `\date{Version 3,`, and it refuses a PDF older than the tex. That last test compares modification times only. Comparing with the text of a fresh build would also catch a PDF compiled from an earlier source and touched later. |
| T2 (NOTES header) | fixed | Line 5 gives version 3, its permanent address and the addresses of versions 2 and 1. |
| T3 (Unresolved problems) | fixed | It now says that the author commented on single points of versions 1 and 2, and that the revision history lists what versions 2 and 3 changed in response. |
| T4 (Related discussions) | fixed | The correspondence entry has a sentence on the exchange about version 2, within what the Privacy item lists. The dated arXiv statement (10 December 2026) could not be checked without network access. |
| T5 (correction term, r = 1) | fixed | It now reads "for boxes of dimension at least 2 with all sides at least 2 (it matters only when sides of length 1 are admitted)". |
| T6 (Jiang's Lemma 3.2) | fixed | `paper/gridhp.tex`, lines 113–118, names the upper bounds of Jiang, Fried and Yuan and credits Jiang's Lemma 3.2 for d, μ ≥ 3. The gap of version 2 is listed under Errors. Audit 6.1 describes the lemma as in the evidence of `REPORT.md`. |
| T7 (d ≥ 2) | fixed | Added. |
| T8 (correction term and Yuan's summary) | fixed | The parenthesis after (eq:U) ends with the reference to Remark 2.5. In the build, (eq:U) is equation (1), as the audit table says. |
| T9 (unverified statements on his files) | fixed | Every number now agrees with the files and with the checker's log: status table, README, NOTES lines 49, 53 and 79, limitations and revision history. The counts are attributed to his README. Separately, the description of the `ord_*.txt` files is wrong in a new way: see S1. |
| T10 (announced paragraph missing) | fixed | The paragraph exists (`paper/gridhp.tex`, lines 707–718), so the announcements in Section 9 and in `revision_v3` are now true. The paragraph contains S1 and the attribution problem of S3. |
| T11 (literal "no human has checked") | fixed | README, NOTES line 67 and Unresolved problems now say that no human expert has reviewed the note and that his comments and computations are not a review. T11 did not name the note's own sentence of this kind: see S2. |
| T12 (Jiang missing in the AI paragraph) | fixed | Added. |
| T13 (summary of the version-2 sentence) | fixed | Changed as proposed. |
| T14 (version 1 "unchanged") | fixed | Corrected in the note and listed under Errors. A residue remains: S7. |
| T15 (scan covered only two pages) | fixed | `check_tree` scans every file except the two pages and `SHA256SUMS`, which `check()` covers. It looks for the private strings and, unless DRYRUN is set, for the marker. The two review reports are exempt from the marker test only. `build()` runs it. `assemble.py` runs it and `check()` before touching the clone, and refuses to run with DRYRUN. A read-only re-implementation of the scan on `publish/001` flags only the marker in `NOTES.md` (and in `REPORT.md`, which is exempt). The scan reads raw bytes, so it does not see inside compressed streams. The archive's members are, however, also present uncompressed in `yuan_checks/files/`, and the PDF's metadata and text contain no private path. |
| T16 (log paths of the version-2 entry) | fixed | The entry links `v2/logs/verify_fresh.log` and `v2/logs/verify_fresh_time.txt`, with the prefix `../` on the frozen page. Both resolve. |
| T17 (Lean build log label) | fixed | It now reads "Lean build log of version 1 (8 December 2026)". |
| T18 (ten definitions) | fixed | `code_intro` and `limitations` now say "nine". The Errors claim holds: the Section 8 listings of versions 1 and 2 (`publish/archive/v1/001/note.tex`, `publish/archive/v2/001/note.tex`) also show nine `def` and one `variable` line. |
| T19 (memory comparison) | fixed | Rephrased: in both runs leanchecker checks all modules in one process, which loads all of Mathlib. |

## New findings

| No. | Kind | Location | Finding | Evidence | Proposed fix |
|---|---|---|---|---|---|
| S1 | error | `paper/gridhp.tex`, lines 707–718; `publish/001/README.md`, Verification; `publish/fragments/independent.html`, lines 1, 5 and 9; `publish/001/yuan_checks/README.md`, line 27; `publish/001/NOTES.md`, lines 53 and 147; `publish/001/code/check_yuan_data.py`, docstring line 19 | The eight files `ord_*.txt` are not computations of J. Yuan; they are the output of this experiment's `code/construct_v2.py`. The texts present them as part of what he "recomputed … with his own programs". The note also counts them in "all nine orderings satisfy the conditions of Theorem 10"; for eight of the nine, that check only repeats the check of the note's own construction. | I ran a copy of `publish/001/code/construct_v2.py` (unchanged since version 2) outside the repository, with `--box` and the sides in each file name. It reproduces each of the eight files byte for byte (153 to 4,376 bytes). This includes the second line, which is that program's output format (`box (6, 6): length 213, formula 213, ok=True`). His archive contains no program that writes these files. His README lists them under constructions, together with `checkord.py` and `checkord2.py`, which only check permutation and length. `path235.txt` is different: it is not the construction's ordering of 2 × 3 × 5, even after reflections or reversal (at most 10 of 30 positions agree). All eight boxes lie in the range already checked by `code/ext_of_construction.py` (sorted boxes with at most 3,000 points, `logs/ext_of_construction.log`). | Say what the files are, without assuming how he made them. For the note, for example: "His files also contain the output of `code/construct_v2.py` for eight boxes up to 2 × 3 × 4 × 5 × 6, which his programs check for length." Replace "all nine orderings …" with "his ordering of 2 × 3 × 5 lists every vertex exactly once and satisfies the conditions of Theorem 10". Make the same change in the README, `independent.html`, `yuan_checks/README.md`, NOTES (lines 53 and 147, "files of independent computations"), the checker's docstring and the Data item of audit Section 6.1. Let the checker compare each `ord_*.txt` with the output of `construct_v2.py`, so that the log records the identity. |
| S2 | inaccuracy | `paper/gridhp.tex`, Section 9, Role of AI, lines 761–762: "no human check of the mathematics is recorded" | Read literally, the note now contradicts itself. Section 8 records that J. Yuan recomputed parts of the results, and the acknowledgement thanks him for comments on the formal statement of Theorem 10 (a). T11 raised this point for README, NOTES and the page; the first review missed this sentence of the note. | `paper/gridhp.tex`, lines 707–718 and 801–804. | "… no review of the mathematics by a human expert is recorded (the comments and computations of J. Yuan described in Section 8 are not a review)". Add this paragraph to the list in the Versions paragraph. |
| S3 | suggestion | `paper/gridhp.tex`, lines 717–718; README, Verification; `independent.html`, line 1; `yuan_checks/README.md`, lines 5–7; `limitations.html`, line 11; NOTES, line 79 | Several texts describe his checks as a consistency check by an interested reader, not refereeing (or not a review). This description stands next to his files, but his files do not contain it. It presumably comes from his message, which this reading did not see. | None of the 19 files in `yuan_checks/files/` contains "referee", "review", "reader" or "consistency". | Attribute it ("In his message he describes …"). Check that the Privacy item of audit Section 6.1, which lists what is taken from his message, covers it. |
| S4 | suggestion | `independent.html`, line 4 ("found by simulated annealing"); `paper/gridhp.tex`, line 710 ("from his own dynamic programme over subsets"); README and Section 8 ("with his own programs") | Two statements about how his results were obtained rest on his README alone. (a) `hunt235.py` was not run. It stops as soon as it reaches the built-in length 141 and prints 0-based tuples, which is not the format of `path235.txt`. That file itself says it is the ordering printed in version 2 of his preprint. Nothing contradicts his README, but nothing here confirms it. (b) `hk.c` matches `code/heldkarp.c` (published since version 1) statement by statement, up to renamed variables, in four parts: the coordinate loop, the distance table, the loop of the dynamic programme and the final maximum. It also shares most variable names: `dp`, `mask`, `row`, `m`, `last`, `q`, `nx`, `cell`, `dl`, `full`, `best`. His README says all his code was written independently of this experiment's. | The files cannot settle (b), and no value depends on it: the 47 values were also computed by `code/heldkarp.c` and by the referee's `audit/referee/hk.c`, which differs more. | Attribute both. For (a): "according to his README found by simulated annealing (`hunt235.py`, not run here)". For (b): write "his programme `hk.c`" without "own", or "which according to his README was written independently of the code of this experiment". |
| S5 | suggestion | `publish/001/yuan_checks/README.md` | His README is published unchanged but differs from his files in several places, and our description does not say so. The scope is given as 47 boxes with at most 24 points; the 47 lines are 44 boxes with up to 27 points, 2D boxes go up to 27 points, and paths go up to 13. It says `verify235.py` reads `path235.txt`, but the ordering is written into its source. It describes the ord files as separated by x; they are separated by spaces. It bases the claim about the ladders on `jiang.py`, which checks only a, b ≥ 3; the ladders are checked by check 3 of `code/check_r2_formulas.py`. Its memory estimate is 2^N·N bytes, but `hk.c` allocates 2^N·N entries of two bytes. Our README gives the correct figures for the first two points without saying that his README differs. | `yuan_checks/files/README.md`, lines 17, 21, 23, 32, 54, 83–89; `results_upto24.txt`; `verify235.py`; `hk.c`, line 24; `jiang.py`. | Add a short factual list "Where his README differs from his files" to `yuan_checks/README.md`. |
| S6 | suggestion | `publish/001/README.md`, Artifacts; `publish/fragments/limitations.html`, line 10; `publish/fragments/revision_v3.html`, line 7 | These places will be incomplete once this second reading is added, and they carry no marker, so `check_tree` will not stop them. (1) The README links the second reading of version 2 but has no link for this one. (2) The limitation on who checked what covers the review of version 2, including that the changes after its second reading were checked by the main session only; there is nothing for version 3. (3) The revision history lists `REPORT.md` and the reviewed note source but not `SECOND_READING.md`. | NOTES line 96 already names `SECOND_READING.md`. | Add the version-3 counterparts, with a reference to audit Section 6.2. |
| S7 | suggestion | `paper/gridhp.tex`, line 780 ("their files are as published, except the page of version 1 …"); `publish/fragments/errors.html`, line 12 ("its other files are as published") | The line of that page in `v1/SHA256SUMS` differs too. My T14 proposal had the same omission. | README line 3, NOTES line 5 and the page header mention it ("and the checksum of that page"). | "… except the page of version 1, which carries an archive notice and two adjusted links, and its line in `SHA256SUMS`". |

## DRAFT-RECHECK places (not counted as findings)

- **`publish/fragments/ai.html`, version 3:**
  - The account of the review stops at "reviewed them (audit.html, Section 6)".
  - The version-2 paragraph also says that the instance read the corrections, and that the changes after its second reading were checked by the main session only. Version 3 needs the same.
  - The rest of the paragraph is accurate.
- **`publish/fragments/errors.html`, version 3:**
  - The three statements are right: Jiang's Lemma 3.2; "unchanged" for version 1; ten definitions (see T18).
  - S7 applies to "(its other files are as published)".
  - S1 concerns drafts of version 3, so it belongs in audit Section 6, not in this section.
- **`publish/fragments/audit_6_v3.html`, last paragraph:** a placeholder. Above it, the counts (two errors, six inaccuracies, eleven points) and the description of the review agree with `REPORT.md`.
- **`publish/001/NOTES.md`:**
  - Line 71 (AI paragraph): same as `ai.html`.
  - Line 96 (entry for `audit/v3_review/`): names `SECOND_READING.md`, so it is correct once that file exists.
  - Line 147 (research log): the data check and this reading are not yet described, and "files of independent computations" is affected by S1.

## What was checked

- **His archive and files**, read as text only.
  - 19 regular files, with no directories, links, comments or extra fields, and uniform timestamps.
  - Identical to `yuan_checks/files/`; size and checksum as pinned in the checker.
  - A search for addresses, paths, URLs and similar data found only his name, his arXiv number and references to his reply.
- **`code/check_yuan_data.py`**, read in full and run as permitted.
  - Its output is identical to `logs/check_yuan_data.log`, ending in ALL OK.
  - On altered copies outside the repository it reported each of five changes:
    - a value in `results_upto24.txt`;
    - a duplicated vertex in `ord_6x6.txt`;
    - two swapped vertices in `path235.txt`;
    - two swapped vertices in `ord_7x7.txt`;
    - a count in `files/README.md`.
  - Each change also failed the identity check against the archive.
  - It does not itself assert the counts 47, 27 and 8. The pinned checksum and the identity check fix the data, so the counts in its log are those of the published files.
  - It does not detect S1.
- **An own script, independent of the checker**:
  - the 47 values against the formula and the heldkarp logs;
  - the nine orderings: permutation, length, (E1)–(E4) including the consecutive form of (E2), and the cost identity;
  - the counts against `logs/char_check.log`;
  - the lengths in his README table against S − c.
- **Provenance:**
  - `construct_v2.py --box`, run on a copy outside the repository, for the eight boxes and for 2 × 3 × 5;
  - `path235.txt` compared with the construction under reflections and reversal;
  - `hk.c` read against `code/heldkarp.c` and `audit/referee/hk.c`.
- **Every statement on his files** in:
  - the note (Sections 8 and 9);
  - README and NOTES;
  - `independent.html`, `status_table.html`, `limitations.html`, `unresolved.html`, `related.html`, `revision_v3.html`;
  - `audit_6_v3.html` (6.1 Data and Privacy, 6.2 table);
  - `yuan_checks/README.md`;
  - `code_intro.html` and the reproduction section of NOTES.
- **The note:**
  - a fresh Tectonic build: 10 pages, no overfull or underfull boxes, text identical to the staged PDF;
  - against the build of version 2: the same 23 labels with the same numbers, and the same 16 citations;
  - (eq:U) is (1), and Section 2 starts on page 3 (page 2 in version 2);
  - no private path in the PDF's metadata or text;
  - the source diff against version 2 consists of the passages listed in the Versions paragraph, with no change in Sections 2–7 or in the bibliography.
- **The file tree:**
  - a diff of `publish/001` against `publish/archive/v2/001`: 26 files added, 12 changed, none removed. This matches the revision history, including its "Unchanged" item.
  - `SHA256SUMS` verifies: 180 files, 1.53 MB, so "about 1.5 MB" holds.
  - The staged pages contain every current fragment (substring comparison).
  - Their local links resolve, except those to `v1/`, `v2/` and `v3/`, which exist only in the clone.
- **The page generator and assembler:** the diff of `build_index.py` since the first review and `assemble.py` in full were read, and the scan of `check_tree` was re-implemented read-only.
- **`audit/v3_review/`:** `REPORT.md` is my first report unchanged, apart from the header comment and a final newline. `note_reviewed_version.tex` has the SHA-256 prefix 19718135d932 given there.

## What was not checked

- **His programs were not run**, as instructed. Their outputs as reported in his README were therefore taken as reported: `ordcount.py`, `cmp2d.py`, `jiang.py`, `verify235.py` and the search of `hunt235.py`. Only the numbers were compared with this experiment's own results.
- **`build_index.py` and `assemble.py` were not run**, because they write files. Their new checks were read and the scan was simulated, not executed, and the pages were not regenerated.
- **No network access**, so three things were not checked: the arXiv listing of 10 December (in `related.html`, `yuan_checks/README.md` and audit 6.1), the live site, and the certXiv line.
- **His message was not seen**, so these were not checked:
  - the checksum it states;
  - his permission and its conditions;
  - the description in S3;
  - whether the Privacy item lists everything taken from the message.
- **The saved texts of Jiang, Fried and Yuan were not read again.** The corrected sentences of Section 1 were compared with the evidence of the first report.
- **The Lean development was not compiled again.**
- **The account in audit 6.1 (Data) of how the archive was unpacked and read** describes a process and cannot be checked from the files.
