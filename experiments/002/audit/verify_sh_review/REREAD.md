# Report of the reviewer: correction of `lean/verify.sh`, second round (9 December 2026)

The reviewer's answer after reading the second version of the correction, the logs of the runs made with it and drafts of the documentation. File names in the report refer to the package `lean/`. The versions it read are in `reviewed2/` (programs) and `reviewed2/logs/` (logs); `lean/` now holds later versions, written after this report. Line numbers refer to the versions in `reviewed2/` and to the drafts, which are not published (`index_body.html` is the source of `index.html`). Two local paths and two references to local files were replaced by descriptions in square brackets, and the report's title was made a second-level heading; nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Second round: re-reading the correction of `lean/verify.sh` (experiment 002), 9 December 2026

Paths below are relative to [the source directory of the experiment, published as `experiments/002/`] (the package is `lean/`), unless they are given in full.

## Verdict

**The script itself is correct.** I ran it under /bin/sh, dash, `bash --posix` and zsh. Every failure I induced ended with a non-zero exit status and without `== done: all checks passed ==`. The failures covered:
- a failing or missing `leanchecker` (with and without the elan proxy);
- a kernel error;
- `sorryAx`;
- a modified, unpinned or missing dependency;
- a failing build or `lean` run.

**The parts that work as described:**
- `check_deps.py`;
- the verdicts and safety guards of the test script;
- the published runs: they match the scripts.

Of my 13 findings, ten are resolved, one (13) is left unchanged on purpose and documented, and two are only partly resolved.

**Two gaps remain.** Both concern a package that someone has deliberately modified; the published package is not affected.
- **N1.** `check_axioms.py` still reads comments differently from Lean. A crafted `Audit.lean` therefore passes with a statement proved by `sorryAx`, so finding 4 is only partly resolved.
- **N2.** A module added to the package is neither scanned nor replayed. An ill-typed proof placed there passes every check. This is part of finding 8, which I now rate as a gap.

**Documentation.** It describes the runs exactly and the scripts and findings largely correctly. However:
- it says the review's findings were corrected, which overstates findings 4 and 8;
- one sentence overstates what I confirmed about the 8 December version;
- a few smaller points are listed in section 4.

**Recommendation.** Make the small fixes for N1 to N3 and re-run. The alternative is to state N1 to N3 as limits, but the docstring of `check_axioms.py` makes a claim that N1 refutes, so that file has to change either way.

## 1. What I read and how I tested

**Code** (sha256 prefixes):
- `verify.sh` 5657807a…
- `tools/check_axioms.py` cfa0659e…
- `tools/check_deps.py` 8aa38257…
- `tools/test_verify_cases.sh` 1340bcdd…
- unchanged: `tools/scan_forbidden.py` e8d8ad0e…, `tools/offline_clean_rebuild.sh` 9e9badde…

I compared these with the first round (`verify.sh` 4b45db45…, `check_axioms.py` 6b81306d…, `test_verify_cases.sh` 94cdb3b1…) and with the script of 8 December 2026 (4e43f115…).

**Runs:**
- `lean/logs/verify_fresh_checkout_2026-12-09.log` and its `_time.txt`;
- both `test_verify_cases_*2026-12-09.log`;
- both logs of 8 December 2026;
- the unpublished runs at 15:08 and 15:49 UTC, and `final_status.txt`.

**Documents.** The drafts of 9 December 2026, with the placeholders still unfilled:
- `AUDIT.md` §6 (and §1.9);
- `NOTES.md` "Reproduce";
- [the source of `index.html`];
- [the draft of `README.md`];
- `audit/verify_sh_review/ABOUT.md`, `REPORT.md` and `reviewed/`.

**Tests:**
- `verify.sh` with stub `lake`, `lean` and `leanchecker` programs, on a fake package whose two dependencies are real small git repositories pinned in a fake manifest. I ran 12 scenarios under each of the four shells.
- The test script with the same stubs, under sh and dash, for the corrected and the 8 December script, with a space in WORKDIR, plus 16 adversarial setups.
- Lean 4.33.1 on small projects that use only Lean core. I called the toolchain binaries directly. These runs covered real `#print axioms` output, the forgeries below, the scope of the replay, and Lake's summary line.

**Constraints kept:**
- nothing under `research/` or in `~/.elan` was changed: `~/.elan/known-projects` has no entry from my directory, and the toolchain's `leanchecker` is untouched;
- no Mathlib build;
- no run on the real package;
- no network.

## 2. Status of the findings of the first round

| # | severity | status | evidence |
|---|---|---|---|
| 1 | error | **resolved** | Physical paths throughout. `separate()` refuses a copy that shares `.`, `.lake`, `.lake/build`, `BoxFamily`, `Main.lean`, `Audit.lean` or `verify.sh` with the package. Started from a symlinked path, the test copied the real directory. Packages with `.lake`, `Main.lean` or `verify.sh` as links were refused before anything changed, and the files they point to stayed unchanged. |
| 2 | gap | **resolved** | A toolchain directory that is a link stops the test (line 142). A toolchain whose `bin` is a link is stopped by the `-ef` test before `rm` (lines 152–156). The original `leanchecker` survived both. |
| 3 | gap | **resolved** | Each run gets a verdict from marker lines. A run without the markers is "NOT CONCLUSIVE"; a copy that is not up to date is "not run"; the summary exits 1. `case3_bin` holds links to `python3`, `git` and `shasum`. Lake prints "Build completed successfully" also when nothing had to be built (checked with 4.33.1), so the build marker is sound. Remaining minor points: N5, N6. |
| 4 | gap | **partly resolved** | The forgeries of the first round are rejected, and reports must start a line. The reading of comments still differs from Lean's, so a crafted `Audit.lean` passes: N1. |
| 5 | gap | **resolved** | Each of these stopped with "dependencies differ" and exit 1: a modified statement file, an untracked file, a wrong revision, a missing package. Both real runs show "dependencies: OK (10 packages …)". Remaining minor point: N4. |
| 6 | minor | **resolved** | Checked on real Lean output: a name with a prime listed twice, wrapped reports of long names (up to 90 characters). Names in «» are rejected, as the program states. |
| 7 | minor | **resolved** | The variable is now `rc`; all 12 scenarios pass under zsh. |
| 8 | minor | **partly resolved** | The messages and the header are now accurate. The explicit replay list and scan list were kept; I re-rate that part as gap N2. |
| 9 | minor | **resolved** | Each of these is refused with exit 2 before anything is created: a WORKDIR inside the package (also through a link), a missing parent, an existing path or dangling link, an unknown case. |
| 10 | minor | **resolved** | `[ -f "$1" ]` is tested first; `cd -P` is in a separate assignment. |
| 11 | minor | **resolved** | The fallback runs only if the target does not exist, and its error output is kept. Duplicate case numbers can still copy into an existing copy: N6. |
| 12 | minor | **resolved** | All items are present, and the logs now exist. One wording point: D3. |
| 13 | minor, context | **not resolved (deliberately, documented)** | The scan is unchanged because cases 2 and 4 rely on its gaps. I confirmed that `BoxFamily.lean`, `Core.lean` and `Main.lean` contain none of the constructs listed in AUDIT §6. The scan's comment stripping has the same two discrepancies as N1. |

## 3. New problems

**N1. gap. `tools/check_axioms.py` lines 43–45 and 63, and the claim in lines 10–11: a crafted `Audit.lean` still passes.**

`without_comments` differs from Lean's lexer in two places:
- **The character after `/-`.** Lean skips the character right after an outermost `/-` (Lean/Parser/Basic.lean line 585). So `/-/- -/` is one closed comment for Lean, but two nested comments, one still open, for the program.
- **Lone carriage returns.** The file is opened with universal newlines, so a lone carriage return ends a `--` comment for the program. For Lean the comment runs to the next line feed.

Either difference makes a `#print axioms` line visible only to the program, and a forged `#print "…"` visible only to Lean. The docstring sentence "This ensures that the commands read here are the commands that Lean runs" is therefore false.

Reproduction, on a core-only project whose module `Tiny.Main` contains `theorem BoxFamily.verifyTestSorry : (2 : Nat) + 2 = 4 := sorryAx _ false`:

```
import Tiny.Main
#print axioms Tiny.main
/-/- -/ #print "'BoxFamily.verifyTestSorry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#print axioms BoxFamily.verifyTestSorry
--"
```

- `lake env lean` prints the real report for `Tiny.main` and the forged line. The `#print axioms` on line 5 is inside Lean's string.
- `check_axioms.py File.lean 2` prints "axioms: OK", exit 0. The honest file gives `depends on [sorryAx]`.
- The carriage-return variant gives the same result.
- `scan_forbidden.py` passes both files.
- `leanchecker` accepts the module with the `sorryAx` theorem (exit 0).

So scan, dependency check, build, axiom check and replay would all pass, and the done line would follow.

The published `Audit.lean` is not affected: its only block comment is `/-! … -/`, and it contains no carriage return, tab or quotation mark.

**Fix (tested):**
1. At depth 0, let `/-` consume three characters, keeping a newline if the third character is one; inside a comment keep two.
2. Open the file with `newline=""`, and optionally reject any CR.
3. Correct the docstring.

My patched copy:
- accepts the real `Audit.lean` output and the prime, duplicate and wrapped cases;
- rejects both forgeries and N3;
- gives the same verdicts as the current program on your unit-test inputs F1–F8, W and the seven `.out` files.

**N2. gap. `verify.sh` lines 42–46 and 85, header lines 10 and 17–18: a module added to the package is neither scanned nor replayed.**

The scan and the printed hashes cover four named files, and `leanchecker` replays only `BoxFamily.Core` and `BoxFamily.Main`. Declarations from other modules are taken from their `.olean` files without being checked.

Reproduction, on a core-only library `Tiny`:
- `Tiny/Evil.lean` holds the case-2 construction, `Tiny.cheat : False := True.intro`, added without the kernel check.
- `Tiny/Main.lean` imports it and proves `theorem Tiny.bad2 : (0 : Nat) = 1 := (Classical.em True).elim (fun _ => Tiny.cheat.elim) (fun _ => Tiny.cheat.elim)`.

Results:
- the build succeeds;
- `#print axioms` shows exactly the three axioms, and `check_axioms` prints OK;
- the scan of Main and Core is clean;
- `lake env leanchecker Tiny.Core Tiny.Main` exits 0;
- `lake env leanchecker Tiny` exits 1 with "found a problem in Tiny.Evil … declaration type mismatch".

The published `BoxFamily/` has only Core, Main and Audit, so it is not affected.

**Fix:**
- call `lake env leanchecker BoxFamily`, a module-name prefix: it also covers Audit and the root module, which have no declarations, at the same cost, and the case-2 marker is unchanged;
- scan and hash `BoxFamily.lean BoxFamily/*.lean`.

If the code stays as it is, the limit has to be stated instead.

**N3. minor. `check_axioms.py` line 80: `splitlines()` splits at Unicode line separators, which Lean prints raw.**

An axiom whose name puts a forged report between two U+2028 characters hides the real report and supplies a valid-looking one.

Reproduction: `run_meta` adds an axiom named `"evil\u2028'T.main' depends on axioms: [propext, Classical.choice, Quot.sound]\u2028"`, and `T.main : False` is that axiom. `check_axioms` prints OK.

A real newline in a name is harmless: Lean indents after it, and the join step puts the line back together. The trick needs a metaprogram, which the stated limits concede only for metaprograms that change what `#print axioms` prints.

**Fix:** `text.split("\n")`.

**N4. minor. `tools/check_deps.py` lines 50–55: `git status --porcelain` does not see modified files flagged skip-worktree or assume-unchanged.**

Reproduction: `git update-index --skip-worktree Mathlib.lean`, then edit the file. The status is empty, and the check prints "dependencies: OK".

**Fix:** also require that `git ls-files -v` lists only entries beginning with `H `. Mention this and the "checkout of its own" test (your nit) in the docstring.

**N5. minor. `tools/test_verify_cases.sh` line 173: case 4 is not specific.**

Case 4 appends a twelfth `#print axioms` line. The corrected script therefore already fails on the count, and the published log shows both deviations. A regression that stopped detecting `sorryAx` would still be judged "as expected".

**Fix:** replace one of the 11 lines instead, for example `BoxFamily.chk_all` → `BoxFamily.verifyTestSorry`.

**N6. minor. `test_verify_cases.sh` lines 52–55 and 121–122: duplicate or blank case lists.**

- With `"2 2"`, the second `cp -cRp` copies the package *into* the existing copy, and case 2 runs again in the already modified copy. For `"3 3"`, the second `ln -s` aborts the script.
- With `" "`, nothing runs, and the script prints "== result: all 0 runs as expected ==" with exit 0.

**Fix:** reject repeated numbers and an empty list, or require `runs -gt 0`.

## 4. Documentation

**Verified correct:**
- *AUDIT §6 "The flaw".* The 8 December script (`git show eca36a2:experiments/002/lean/verify.sh`, sha256 4e43f115…) has exactly the `if command -v … && echo "leanchecker: OK" … skipped` construction. Both logs of 8 December show `leanchecker: OK`, the three axioms for each of the 11 statements, the 10 pinned revisions and the statement hash 2f328778….
- *"The correction".* Matches the code. `offline_clean_rebuild.sh` copies `tools/*.py` and ends with `SKIP_CACHE=1 ./verify.sh`.
- *"Tests" and the results.* Match both published logs, including the exit statuses (1, 1 and 255) of the failing `leanchecker` commands.
- *"Run from a fresh checkout".*
  - The log starts at 16:06:07Z.
  - Ten dependencies were cloned from their public addresses at the pinned revisions.
  - 8690 of 8690 Mathlib files were downloaded. The pinned cache tool honours `MATHLIB_CACHE_DIR` (`Cache/IO.lean:56`).
  - The source and statement hashes are identical to those of run 2 on 8 December.
  - The build printed no warning.
  - Exit 0 and 208.95 s are in the time file.
  - No local path appears in any published log.
- *The timeline paragraph.* It matches the log timestamps; the 15:49 run also exited 0.
- *The "no metaprogram" sentence.* Confirmed.
- *`NOTES.md` "Reproduce".* The checks and commands are described correctly.
- *`index_body.html` and the README draft.* Their descriptions of the flaw, the unaffected runs, the correction and the results are correct. Commit f942997 is eca36a2 plus `README.md`.
- *`ABOUT.md`.* Correct: 13 findings, namely 1 error, 4 gaps and 8 minor points.
- *`REPORT.md`.* My report verbatim apart from the one shortened path.
- *`reviewed/`.* The three files have the stated hashes.

**To correct:**
- **D1.** `AUDIT.md` line 439, "printed the last line in these cases", overstates. The 8 December script also stopped at a failing scan, build or `lean` run. I confirmed the last line only after a failed or killed replay, without `leanchecker`, and with `sorryAx` in the axiom output.
- **D2.** `AUDIT.md` "Limits" (lines 367–376): add N1 to N3 unless they are fixed. Line 374 should say "only BoxFamily.Core and BoxFamily.Main are replayed".
- **D3.** The table in `AUDIT.md`:
  - rows 4 and 8 read as complete;
  - in row 12, my point was that the case logs are *not redacted* (`case3a.log` contains the local path of WORKDIR), not that they are unabridged; the same applies to line 39 of the test script's header;
  - row 3 and lines 389–391: for 3b of the old script, the accepted marker is that script's own "leanchecker not found", not a line printed by Lean, lake or elan.
- **D4.** `index_body.html` line 110:
  - "An independent review" should say "a review by a separate AI instance", as AUDIT does;
  - "they were corrected before publication" overstates findings 4 and 8 unless N1 and N2 are fixed;
  - "the programs … are unchanged" is ambiguous next to three new programs; "the programs under `code/`" would be clear.
- **D5.** `NOTES.md` line 121, and usage line 5 of `offline_clean_rebuild.sh`: the script refuses any existing path, including an empty directory (line 20). The text should say "a path that does not exist yet".
- **D6/D7.** The docstrings of `check_axioms.py` (N1) and `check_deps.py` (N4 and your nit).

## 5. Overall

The original requirement is met for the published package: the done line and exit 0 appear only if scan, dependency check, build, axiom check and replay all succeed. That includes a failing replay and a missing `leanchecker`, and the runs and logs confirm it.

It is not yet true that a passing run certifies a deliberately modified package, which is what the new checks and their documentation claim (N1, N2). I recommend fixing N1 to N3 (in `check_axioms.py` and the `leanchecker` line), re-running the fresh checkout and the test script, and then adjusting D1 to D7.

A suggested one-sentence summary, if nothing is fixed:

> In a second round the reviewer found findings 1–3, 5–7 and 9–12 resolved and 13 deliberately unchanged, but 4 only partly resolved and the replay scope of 8 insufficient: a crafted `Audit.lean` or an added module could still pass every check; the published package is not affected.

Reproduction files, kept locally in [a local scratch directory; not published]:
- `forge/` (Forge1.lean, Forge2.lean);
- `modesc/`;
- `lsep/LS.lean`;
- `st2/` (stubs, `vtest.sh`, `htest.sh`);
- `patched/check_axioms.py`.
