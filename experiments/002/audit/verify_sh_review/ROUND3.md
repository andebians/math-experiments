# Report of the reviewer: correction of `lean/verify.sh`, third round (9 December 2026)

The reviewer's answer after reading the third version of the correction, the logs of the runs made with it and drafts of the documentation. File names in the report refer to the package `lean/`. The versions it read are in `reviewed3/` (programs) and `reviewed3/logs/` (logs); `lean/` now holds later versions, written after this report. Line numbers refer to the versions in `reviewed3/` and to the drafts, which are not published (`index_body.html` is the source of `index.html`). Two local paths and one reference to a local file were replaced by descriptions in square brackets, and one placeholder of the drafts that the report names (written there between two pairs of at signs) by [placeholder REVIEW3]; the report's title was made a second-level heading. Nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Final check (third round): correction of `lean/verify.sh` in experiment 002, 9 December 2026

Paths are relative to [a local directory], the experiment's source directory, published as `experiments/002/`. The package is `lean/`.

**What I read** (sha256 prefixes):
- Programs:
  - `verify.sh` 57dc5e1b
  - `tools/check_axioms.py` dfff7497
  - `tools/check_deps.py` 79b87a56
  - `tools/test_verify_cases.sh` 86e9b0f0
  - `tools/offline_clean_rebuild.sh` 271a669a (only the usage text changed against 9e9badde)
  - `tools/scan_forbidden.py` e8d8ad0e (unchanged)
- Logs in `lean/logs/`:
  - `verify_fresh_checkout_2026-12-09.log` 8dad164b
  - `verify_fresh_checkout_2026-12-09_time.txt` 05805821
  - `test_verify_cases_2026-12-09.log` aa4832a5
  - `test_verify_cases_previous_2026-12-09.log` c5a4aa2a
- Drafts:
  - `AUDIT.md` §6, with the paragraphs "Result", "Run from a fresh checkout" and provenance filled in
  - `NOTES.md` Reproduce
  - [the source of `index.html`], lines 94 and 110
  - the README draft
  - `audit/verify_sh_review/ABOUT.md`
  - the header of `REREAD.md`

## Verdict

**The requirement is met.** The final `verify.sh` prints `== done: all checks passed ==` with exit status 0 only after all of these have succeeded:
- the source scan;
- the dependency check;
- the build;
- the axiom check;
- the replay.

Each of the following ends with a non-zero exit status and no done line:
- a failing replay;
- a toolchain without `leanchecker`, with or without the elan proxy;
- a kernel error;
- `sorryAx`;
- an added defective module;
- a Lean file outside the library;
- a missing `BoxFamily.lean`.

I tested this with stubs under `/bin/sh`, dash, `bash --posix` and zsh: 12 scenarios per shell, identical results in all four, also when the script is started from another directory. The published test shows the same.

**The published runs are sound, and the logs match the scripts and the new paragraphs.** The four logs are byte-identical to the run outputs (I compared hashes with the run directory). The clone at c5a1845 tracks no `.lake` files, and the fresh log shows the four library modules compiled from source.

**Two gaps remain.** Both need a deliberately prepared package. Neither affects the published package or its runs.
- **N7.** A crafted `Audit.lean` still defeats the axiom check, because Lean reads whitespace and comments after `/-!` before the module doc begins.
- **N8.** Compiled files already present in `.lake` are used without any check. A compiled module that has no source escapes the hash list, the scan and the replay.

There is also one minor point about the file list (N9) and a few points in the documentation. Until N7 is fixed or stated as a limit, the drafts must not say that comments are read "as Lean reads them" or that the gaps were corrected.

## Status of the second-round findings

| # | Status | Basis |
|---|---|---|
| N1 | partly resolved | Both mechanisms are fixed: the character after an outermost `/-` is skipped, the file is opened with `newline=""`, and any CR is a deviation. Forge1 and Forge2, run through Lean 4.33.1, are now rejected. But the reading still differs from Lean's after `/-!` and `/--` (N7), and a third forgery passes. |
| N2 | resolved | Prefix replay (LeanChecker.lean `main`: every `.olean` in the search path whose module name begins with the target). Every `*.lean` that `find` lists outside `.lake` is hashed and scanned, and a file outside the library stops the script. The published case 5 shows "scanned 5 file(s)" and "leanchecker found a problem in BoxFamily.VerifyTestExtra". Edge cases: N8, N9. |
| N3 | resolved | `split("\n")` (lines 81, 92). My U+2028 forgery is rejected. |
| N4 | resolved | `check_deps.py` lines 58–65. Tested: a modified file flagged skip-worktree (`git status` prints 0 lines) is reported, and so is an assume-unchanged flag. |
| N5 | resolved | `test_verify_cases.sh` lines 186–194. In the published case 4 the only axiom deviation is the `sorryAx`; there is no count deviation. |
| N6 | resolved | Lines 58–65 and 214. Tested under sh and dash: "2 2", " ", "3 3", "1 5 1", "6" and "3a" each exit with status 2 and nothing is created; an empty third argument gives the default. |
| D1 | resolved | AUDIT lines 466–471. |
| D2 | resolved | The limits were rewritten (378–394) and the scope of the replay is stated exactly. New limits are needed for N7–N9 and D8. |
| D3 | resolved | Rows 3, 4, 8 and 12, and the test script's header lines 44–45. Rows 4 and 8 need adjusting again after this round (D11). |
| D4 | partly resolved | The wording is fixed ("a separate AI instance", "the programs under code/"). But "The error and the gaps were corrected before publication" (index line 110) is again too strong while N7 is open. |
| D5 | resolved | `offline_clean_rebuild.sh` lines 5–8 and NOTES line 120 match the script's `[ -e "$DEST" ]` test. |
| D6 | partly resolved | The docstring (lines 10–13) states the skip rule correctly, but still says comments are removed "as Lean's scanner reads them", which N7 contradicts. |
| D7 | resolved | `check_deps.py` lines 6–11 match the code. |

## New findings

### N7 (gap): Lean reads comments after `/-!` that `check_axioms.py` treats as part of the doc

Where: `tools/check_axioms.py` lines 47–51; docstring lines 10–13; AUDIT line 363.

In Lean every token is followed by whitespace, and `/-!` is a token (Parser/Basic.lean line 584; Command.lean lines 60–61; `commentBody` in Term.lean). After `/-!`, Lean first consumes:
- blanks;
- `--` comments, up to the end of the line;
- `/- -/` comments, with the skip rule.

Only then does the body of the module doc begin. `check_axioms.py` enters the body directly after the three characters `/-!`. The two readers can therefore disagree in both directions.

**Forgery (Forge3).** Core-only project in which `BoxFamily.verifyTestSorry` is proved by `sorryAx`:
```
import Tiny.Main
#print axioms Tiny.main
/-! -- -/
#print axioms BoxFamily.verifyTestSorry
--/
/-! -- /-
-/
#print "'BoxFamily.verifyTestSorry' depends on axioms: [propext, Classical.choice, Quot.sound]"
--/
```
- `lake env lean`: exit status 0. The output is the report for `Tiny.main` and the forged line. Line 4 is inside a module doc; line 8 is a command.
- `check_axioms.py` dfff7497 with count 2: `axioms: OK (2 statements, ...)`. cfa0659e also accepts it.

The rest of the chain is already established:
- the scan does not recognise `sorryAx` (case 4);
- the replay accepts a proof by `sorryAx`.

So a package whose `main_theorem` is proved by `sorryAx _ false`, with an `Audit.lean` written like this, ends with the done line.

**Differential test against Lean itself.** I generated 1,800 random files from comment fragments and `#print axioms` lines. Lean accepted 738 of them. For dfff7497 on those 738:
- 730 agree exactly with the commands Lean ran;
- 7 are stricter rejections (several commands on one line);
- 1 disagrees in the unsafe direction: `/-!/-\n-/--/\n#print axioms Classical.em\n/--/\n-/`. The checker keeps the `#print axioms` command; Lean does not run it.

**Fix, preferred.** Stop checking the output of `Audit.lean` itself.
- `verify.sh` writes its own file, for example under `.lake/`, containing `import BoxFamily` and one `#print axioms NAME` line for each of the 11 names. The names can be kept in `verify.sh` or taken from the `#print axioms` lines of `Audit.lean`.
- It runs `lake env lean` on that file and passes the output to `check_axioms.py`, keeping the count, repetition and name checks.
- No text chosen by the package then reaches the checked output, except through a metaprogram, which is already a stated limit. The comment reader is no longer needed.

**Fix, alternative.** After `/--` or `/-!` at depth 0, apply Lean's whitespace rules before entering the body at depth 1: blanks, `--` to the end of the line, and `/- -/` with the skip rule but stopping at `/--` and `/-!`.
- A patched reader that does this (kept locally) rejects Forge1, Forge2 and Forge3, and accepts the real output of `Audit.lean` and my P1 file.
- On the same 1,800 inputs it agreed with Lean on 735 of the 738 accepted files; the other 3 are the same stricter rejections.
- It still leaves the check dependent on matching Lean's lexer.

In either case, add Forge3 to the tests, and correct the docstring and AUDIT line 363.

### N8 (gap): compiled files already present in `.lake` are used without a check

Where: `verify.sh` lines 10–12, 19–21, 87 and 103–105; AUDIT lines 388–391.

The checks are made on the compiled files that the build leaves in `.lake`. The only link from these to the hashed and scanned sources is Lake's trace files. `verify.sh` neither removes nor inspects compiled files that exist before the run, whether left from an earlier build or committed with the repository. Two reproductions in core-only projects:

1. **A compiled module without source, outside the library's name prefix.**
   - Setup: in a separate project I compiled module `Evil` with the case-2 construction (`Evil.cheat : False`, value `True.intro`, added with `debug.skipKernelTC`). I put its `Evil.olean` and `.ilean` into the project's `.lake/build/lib/lean/`. The library imports it and proves `theorem Tiny.bad : (0 : Nat) = 1 := (Classical.em True).elim (fun _ => Evil.cheat.elim) (fun _ => Evil.cheat.elim)`.
   - Result: `lake build` succeeds. `#print axioms Tiny.bad` reports exactly `propext`, `Classical.choice` and `Quot.sound`. `lake env leanchecker Tiny` replays only Tiny.Core and Tiny, and exits 0.
   - Without the planted file the build fails. So a fresh clone that contains no `.lake` files is safe.

2. **A replaced library module.**
   - Setup: the source says `theorem Tiny.t : 2 + 2 = 4 := rfl`. I replaced `Core.olean` with one compiled from `theorem Tiny.t : True := trivial` and left the trace files as they were.
   - Result: `lake build` rebuilds nothing, `#check @Tiny.t` shows `True`, and `leanchecker` exits 0. The checks then concern a statement that is not in the sources.

Routes through `.lake/packages` are blocked in a fresh clone by `check_deps.py`'s "checkout of its own" test. With `SKIP_CACHE=1` in a reused directory, however, the compiled files of the dependencies are whatever is there.

**Fix.**
- Before the build, remove the package's own `.lake/build`. The library is then always compiled from the scanned sources. This costs about a minute (Core.lean 30 s and Main.lean 16 s in the fresh log), and the dependencies are untouched.
- After the build, stop if `.lake/build/lib/lean` contains any compiled module other than `BoxFamily.olean` and files under `BoxFamily/`. In the fresh clone it contains only these.
- State in the limits that the checks concern the compiled files: they come from the checked sources and from the Mathlib cache only in a fresh clone, and compiled files of the dependencies that are already present are used as they are.

### N9 (minor): the list of Lean files is incomplete

Where: `verify.sh` lines 40–41, 51, 58 and 66; header lines 10–12; AUDIT lines 352–355; NOTES lines 109–111.

- **Symbolic links to directories.** `find` without `-L` does not descend into a link to a directory. With a link `BoxFamily/Sub -> ../.lake/hid`, Lake compiles the files behind it (in my core-only test `leanchecker` replays `Tiny.Sub.Y`), but they are neither hashed nor scanned.
- **Bracket expressions in names.** `$LEAN_FILES` is expanded unquoted with pathname expansion on. A file `BoxFamily/[C]ore.lean` is a valid module (`BoxFamily.«[C]ore»`), and Lake compiles it and the replay covers it. But in the script the pattern expands to `BoxFamily/Core.lean`: Core.lean is hashed and scanned twice, and the bracket file not at all.
- Stub runs in all four shells: in both cases a file containing `sorry` gives the done line with "scanned 4 file(s)" or "scanned 5 file(s)".
- A name with a space stops the script at `shasum` ("No such file or directory"). That is fail-safe, but without an explanation.
- Only the hash list and the scan, a first filter, are affected; the replay and the axiom check still cover these modules.

**Fix.**
- Use `set -f` while `$LEAN_FILES` is used (lines 51–66), and `set +f` before line 74, whose glob is needed.
- Stop if `find . -path ./.lake -prune -o -type l -print` prints anything.
- Stop on names with characters other than letters, digits, `_`, `.`, `-` and `/`.

### Minor points in the test script

- **`separate()`** (lines 75–83) checks only the listed paths. A link further down, such as `.lake/build/lib`, is copied as a link by `cp -R` and passes the check (tested). The copy's build would then write the package's compiled files. A build directory made by Lake does not contain such links, so this is not realistic. A `find "$1/.lake/build" "$1/BoxFamily" -type l` check would close it.
- **The header** (lines 34–36) does not mention exit status 2 for refused arguments.

### Documentation

- **D8 (minor).** The prefix replay also replays compiled library modules left from earlier builds whose source no longer exists (point b below). Such a module can only make the replay fail. This is not stated. Add one sentence, with the remedy: remove `.lake/build` and run again.
- **D9 (minor).** AUDIT lines 514–519 say "tested at 15:52 and 15:59" and "tested at 16:45 and 16:53". In each pair, the first test is of the version of 8 December 2026. Also, "All runs from a fresh checkout passed" includes the 15:08 and 15:49 runs, whose logs are not published.
- **D10 (nit).** AUDIT lines 383–385 speak of "the three Lean files with the definitions and proofs". Name them: `BoxFamily.lean`, `BoxFamily/Core.lean`, `BoxFamily/Main.lean`. `BoxFamily.lean` has no definitions. I confirmed again that none of the three contains those constructs.
- **D11.** These statements overstate as long as N7–N9 stand:
  - "reads them as Lean reads them": AUDIT line 363 and the `check_axioms.py` docstring (N7).
  - AUDIT table: row 4 ("completed in the second round (N1)"), the N1 row ("comments are read as Lean reads them"), row 8 ("the replay and the scan now cover the whole library") and the N2 row ("all Lean files of the package are hashed and scanned").
  - AUDIT lines 388–391 ("Every other module is used in compiled form: Mathlib as prebuilt in the Mathlib cache, … formal-conjectures … as compiled from their checked sources"): true only for a clone with no `.lake` files (N8).
  - "Every Lean file is hashed and scanned": AUDIT lines 352–355, `verify.sh` lines 10–12, NOTES lines 109–111 (N9).
  - index line 110, "The error and the gaps were corrected before publication": [placeholder REVIEW3] must say what remains open.

**Accurate as drafted:**
- the AUDIT "Result" paragraph: dates, exit statuses, the statuses 1, 1, 255, 1, the messages quoted, and that case 5's replay did not include the new module;
- the AUDIT "Run from a fresh checkout" paragraph:
  - hashes identical to run 2 of 8 December 2026 and to the 16:06 run;
  - ten clones and 8690/8690 cache files;
  - no warnings, and only FormalConjectures and BoxFamily modules built;
  - 204.41 s, exit status 0;
- the descriptions of the cases and markers in "Tests";
- the sentence on zsh (lines 373–375);
- the first-round and second-round paragraphs;
- `ABOUT.md`;
- the README;
- NOTES Reproduce, apart from lines 109–111.

The REREAD.md body equals my second-round report except for the declared edits:
- the title made a second-level heading;
- two local paths and two file references replaced by descriptions in brackets.

REPORT.md likewise differs only by one replaced path. The hashes in reviewed2/ match ABOUT.md.

## The points you asked about

**(a) `emulate sh` before `set -eu`.** Correct. `emulate` without `-R` changes only options that affect portability. It turns on sh-style word splitting, keeps `$0` (tested, including a start from another directory), and is not undone by the `set -eu` that follows. With zsh, four files are hashed and scanned, and all 12 scenarios give the same results as in sh. In sh, dash and bash the line does nothing. If someone exported `ZSH_VERSION`, sh or dash print one "emulate: not found" line and continue; that is harmless.

**(b) The prefix replay and stale `.olean` files.** Your reading is correct: they can only make a run fail.
- In `LeanChecker.lean`, every module whose name has the prefix is replayed in its own task against its own imports. The result is the conjunction of all of them.
- Tested: a stale `Tiny.Extra.olean` whose source had been deleted is replayed. It passes while it is consistent. After a constant it uses is renamed, it fails with exit status 1 ("unknown constant 'Tiny.f'").
- A stale module can also be imported by a file elaborated with `lake env lean` (tested). Because it is replayed as well, kernel defects in it are still found.
- Outside the prefix see N8, and for the documentation see D8.

**(c) The case-5 marker.**
- The design is sound. The marker comes only from `case5_defect.log` (lines 102–103). It proves the defect independently of the script, so the old script's run is correctly "NOT as expected" with exit status 0, not "not conclusive".
- The build marker is still required from the script's own log (line 94). A variant script that stops before the build gets "NOT CONCLUSIVE" (tested).
- The only window in which an unrelated failure would still count as "as expected" is between the build and the replay. That covers the elaboration of `Audit.lean` and the axiom check, which the added module does not affect.
- For the final script, the published log shows its own replay error.
- Optional tightening: when the exit status is not 0, also require "leanchecker found a problem in BoxFamily.VerifyTestExtra" in the script's log.
- Prepending the import is valid, because `BoxFamily.lean` starts with its imports and has no `module` header. The build counts 8994 jobs, one more than the 8993 of the other runs. `separate()` covers `BoxFamily.lean`.

**(d) The limits in AUDIT §6.** Present and accurate:
- metaprograms;
- the scan as a first filter;
- only the library is replayed;
- the Mathlib cache and the compiled files of the dependencies are trusted;
- `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` are not covered;
- no second kernel (stated in the fresh-run paragraph and §1.9).

Missing: N7 (or its fix), N8, N9 and D8. Overstatements: D11.

## What I checked and found correct

- **`verify.sh`:**
  - the order of the steps, and a stop with a non-zero status at each failing step;
  - `rc` handling, also for exit status 255 and for missing tools;
  - the `BoxFamily.lean` check and the location check;
  - the header, apart from lines 10–12.
- **`check_axioms.py`:** the skip rule, CR handling, `newline=""`, the joining of wrapped reports, and the line-feed split. It accepts the real output, P1 (prime, repeated and wrapped names) and the long-name case. The Honest file and the U+2028 case are rejected.
- **`check_deps.py`:** N4 and the docstring.
- **Test script, full stub runs:**
  - final script: all 6 runs as expected;
  - version of 8 December 2026: case 1 as expected, the other five "NOT as expected" with exit status 0.
- **`offline_clean_rebuild.sh`:** only the usage text changed.
- **The published logs:** contents and hashes. The only path in them is printed as WORKDIR.

Reproduction files are kept locally and not published: [a local scratch directory; not published], in `r3/` (Forge3, differential tests, patched reader, and the stale, planted, trace and names projects) and `st3/` (stubs, `vtest3.sh`, `htest3.sh`). I wrote nothing under `research/` or `~/.elan`.

## Suggested one-sentence summary

In its third round the reviewer found that the final `verify.sh` meets the requirement and that the published runs and logs match it, but showed that a deliberately crafted `Audit.lean` can still hide a proof by `sorryAx` from the axiom check (Lean reads comments after `/-!` that the checker takes as part of the module doc) and that compiled files already present in `.lake` before a run are used without a check; neither affects the published package or its runs.