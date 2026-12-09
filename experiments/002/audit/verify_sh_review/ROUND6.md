# Report of the reviewer: correction of `lean/verify.sh`, sixth round (9 December 2026)

The reviewer's answer after reading the corrections made after its fifth report: the version of the programs published in `lean/`, the logs of their runs and drafts of the documentation. The report names the programs within the package `lean/`, and the reports and the versions read before within `audit/verify_sh_review/`. Of the files it read in the coordinator's scratch directory, `verify_fresh7.log` and `verify_fresh7_time.txt` are published as `lean/logs/verify_fresh_checkout_2026-12-09.log` and `lean/logs/verify_fresh_checkout_2026-12-09_time.txt`, `fresh7_clone.txt` as `lean/logs/verify_fresh_checkout_2026-12-09_clone.txt`, `test_new6.log` as `lean/logs/test_verify_cases_2026-12-09.log`, and `test_prev6.log` as `lean/logs/test_verify_cases_previous_2026-12-09.log`. The case directories and stub results it mentions and its own packages are kept locally and are not published. Line numbers refer to the published programs, to the source of the experiment page and the drafts, which are not published, and, for `ROUND3.md` and `ROUND5.md`, to the reports without the header added there. Two local paths were replaced by descriptions in square brackets, the two at signs that mark the placeholders of the drafts were written as [two at signs] where the report names them, and the report's title was made a second-level heading; nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Sixth round: reading of the corrections after the fifth report (experiment 002, `lean/verify.sh`), 9 December 2026

Paths are relative to [a local directory] (published as `experiments/002/`). The package is `lean/`.

I read:
- `verify.sh` (bda3e9a9), against `reviewed5/verify.sh` (430d24c7);
- `tools/offline_clean_rebuild.sh` (b6d85553), against `reviewed3/` (271a669a);
- the four unchanged programs (038dbaac, fa64c921, 423f8fc2, 79b87a56);
- §6 of `AUDIT.md` (against the round-5 draft), the Reproduce section of `NOTES.md`, lines 94 and 110 of the page source, `ABOUT.md`, `ROUND5.md` and `ROUND3.md`;
- the runs in the coordinator's scratch directory (`runs002/`, `cases_prev6/`, `cases_new6/`) and `lean/logs/` as it stood after the coordinator's last message.

## Verdict

- **N16 is closed.** `-I` is in all four Python calls, and there is no other Python call. No new error.
- **D17 to D21 and the optional rewording** are made correctly. One new small omission on the page (D22), and three optional wordings.
- **Runs and logs** are sound. `lean/logs/` is byte-identical to the sixth-round runs.
- **ROUND5.md and ROUND3.md** differ from my reports only by their declared edits.
- **No new route** defeats the checks for a run in a fresh clone of the published repository.

## Code

**verify.sh.** The diff against 430d24c7 contains only these changes:
- `python3 -I` at lines 112, 128 and 179;
- the header sentence on `-I` (lines 31–32). It is accurate: in isolated mode Python puts neither the script's directory nor the working directory on the path, and it ignores the PYTHON* variables and the user's site directory;
- the general opening of the Limits block (lines 34–37);
- the per-limit advice to compare hashes, removed;
- "module of the library" in item 3, in the stop message and in the ok message.

The test script does not check these messages.

**offline_clean_rebuild.sh.** Only line 38 changed, to `python3 -I -c`.

**My runs of bda3e9a9 on six core-only packages:**

| Package | What it tests | Result |
|---|---|---|
| pkgE | N16: an added `tools/re.py` and `sorryAx` | stops at the axiom check, exit 1 |
| pkgB, pkgC | N12 | stop with the new message |
| pkgD | N13 (`Extra.LEAN`) | stops at the name check |
| pkgF | a correct package | exit 0, done line; so `-I` does not disturb the scan, the dependency check or the axiom check |
| pkgA | N11 (an `#eval` during the build) | still passes, as documented |

**Coordinator's stub tests** (`ut5/out6_*.txt`): 56 scenarios ok in each of the four shells.

## Runs and logs

**Fresh run** (`verify_fresh7.log`):
- started 18:51:04Z, real 202.75 s, exit 0;
- programs as in `fresh7_clone.txt`;
- 8690 cache files downloaded;
- the printed SHA-256 sums equal the published SHA256SUMS;
- no warning;
- apart from the build-progress lines, it differs from the round-5 run only in the reworded ok line.

**Test of the 8 December version** (`test_prev6.log`, started 18:54:27Z):
- exit 0 and the done line in all 7 runs;
- verdicts: case 1 as expected, cases 2–6 NOT as expected;
- harness exit 1.

**Test of the final version** (`test_new6.log`, started 19:04:03Z):
- all 7 runs as expected;
- the last lines of the case logs agree with the verdicts;
- the case-4 and case-6 markers hold in both case directories;
- harness exit 0.

**Copies used by the tests.** They come from the fresh checkout after its run: their formal-conjectures oleans carry its build time, 18:53:33Z.

**Logs.**
- `lean/logs/` is byte-identical to the sixth-round runs (1f9a077d, 11c03e44, 33bf2e4c, 48b2644e).
- `reviewed5/logs/` is byte-identical to the round-5 runs.

**Rewritten paragraphs of §6.** "Results of the tests" (with the optional rewording), "Run from a fresh checkout" (with the D20 wording) and the provenance paragraph (18:51, 18:54, 19:04) are accurate.

## Documentation

**Now accurate:**
- the Limits intro and the three adjusted limits;
- the `-I` sentence in §6;
- rows N11 and N12;
- the fifth-round paragraph and table (N16, D17–D21, the optional wording);
- the review paragraph (six rounds, "from the fourth round on");
- NOTES Reproduce, page line 94, and the ROUND5 and reviewed5 entries in ABOUT.

**D22 (minor, new).** Page line 110 lists among the updated files only "the usage line of `lean/tools/offline_clean_rebuild.sh`". Its Python call has changed too (`python3 -I -c`). §6 of the AUDIT says so; the page should as well.

**Optional:**
- **"all gaps but two were closed"** (page line 110) leaves out the third stated limit, changes to `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`. "Conclusive only for a fresh clone" covers it, but naming it avoids the reading that the two are the only ones.
- **The account a fresh clone runs in.** A fresh-clone run is conclusive only if the toolchain under `~/.elan`, and other files that later runs reuse (such as the Mathlib cache directory), were not changed by code run earlier in the same account. That code could come from another copy of this package or from any other Lean project. The advice "an account or container of its own" is what protects later runs; it does not make the last line of that copy's own run conclusive. One clause could say this.
- **Row N16, "`offline_clean_rebuild.sh` likewise loaded a module `json.py`".** I tested the same `python3 -c` command, not the script itself. "would likewise have loaded" is more exact.

## ROUND5.md and ROUND3.md

**ROUND5.md**: the root path (line 3) and the scratch path (line 169) are replaced, the title is a second-level heading and the header is added. Nothing else differs except a final line feed.

**ROUND3.md**: the declared edits are the only differences:
- two local paths (lines 3 and 240);
- one reference to a local file (line 21);
- [placeholder REVIEW3] (line 175);
- the title and the header.

Since my round-4 check, only line 175 changed. No report contains [two at signs], and ABOUT holds only the ROUND6 placeholder.

## New routes for a fresh clone of the published repository

None found. I considered:
- **elan**: takes `lean/lean-toolchain` first.
- **Lake**: has no upward configuration search.
- **git**: the dependencies are checkouts of their own; `git clone` reads no configuration of an enclosing repository; `.gitattributes` cannot run filters without local configuration.
- **Python**: now runs with `-I`.
- **sh, find, sed and shasum.**
- **Code that runs during the build**: only formal-conjectures at its pinned revision, plus the Mathlib cache and the toolchain, which are trusted as stated.

## Summary sentence (for the placeholders REVIEW6 and ROUND6)

In its reading of the corrections made after its fifth report, the reviewer found N16 closed (its prepared package now stops at the axiom check) and D17 to D21 addressed without new errors, the runs of the final version and their logs sound, and the documentation accurate apart from one omission on the experiment page; it found no way to defeat the checks for a run in a fresh clone of the published repository.

## Local files (not published)

[A local scratch directory; not published] contains:
- `pkgF/`, the correct package;
- `run6_pkgA.log` to `run6_pkgF.log`;
- the extracted texts of my fifth and third reports used for the comparisons.

pkgE and the planted module are in `r5/`; pkgA–pkgD are in `r4/`.
