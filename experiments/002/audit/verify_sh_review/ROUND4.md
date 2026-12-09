# Report of the reviewer: correction of `lean/verify.sh`, fourth round (9 December 2026)

The reviewer's answer after reading the fourth version of the correction, the logs of the runs made with it and drafts of the documentation. File names in the report refer to the package `lean/`. The versions it read are in `reviewed4/` (programs; `check_deps.py` and `offline_clean_rebuild.sh` as in `reviewed3/`) and `reviewed4/logs/` (logs). There, `verify_fresh5.log` and `verify_fresh5_time.txt` of the report are `verify_fresh_checkout_2026-12-09.log` and `verify_fresh_checkout_2026-12-09_time.txt`, `test_new4.log` is `test_verify_cases_2026-12-09.log`, and `test_prev4.log` is `test_verify_cases_previous_2026-12-09.log`. `lean/` now holds later versions, written after this report. Line numbers refer to the versions in `reviewed4/` and to the drafts, which are not published. The case directories and stub results it mentions (`cases_prev4/`, `cases_new4/`, `ut4/`) and its own reproductions are kept locally and are not published. Two local paths and two references to local files were replaced by descriptions in square brackets, and the three placeholders of the drafts that the report names (written there between two pairs of at signs) by [placeholder NAME]; the report's title was made a second-level heading. Nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Fourth round: correction of `lean/verify.sh` in experiment 002, 9 December 2026

Paths are relative to [a local directory] (published as `experiments/002/`). The package is `lean/`. Run logs are in the coordinator's scratch directory (`runs002/`, `cases_prev4/`, `cases_new4/`). They have not been sent to me yet; I read them as they stood once both tests had ended (about 18:08Z).

**What I read** (SHA-256 prefixes):
- Programs:
  - `verify.sh` 9de8dc15, `tools/check_axioms.py` 6501ecbc and `tools/test_verify_cases.sh` 3d070d15. Their diffs against `audit/verify_sh_review/reviewed3/` contain only the declared changes.
  - `tools/scan_forbidden.py` 423f8fc2. Only one docstring sentence changed against e8d8ad0e.
  - `tools/check_deps.py` 79b87a56 and `tools/offline_clean_rebuild.sh` 271a669a are unchanged.
- Drafts: `AUDIT.md` §6, `NOTES.md` Reproduce, the source of `index.html` (lines 94 and 110), the README draft, `audit/verify_sh_review/ABOUT.md` and `ROUND3.md`.
- Runs:
  - `fresh5_clone.txt`
  - `verify_fresh5.log` ad79c8b1 and `verify_fresh5_time.txt` 04d0f569
  - `test_prev4.log` 8aa800c6 and `test_new4.log` 244a42dd, with their case directories
  - the coordinator's stub results, `ut4/vtest4_out.txt`

## Verdict

- **The requirement still holds.** Every check, when it fails, ends with its stop line and exit status 1. Unexpected failures (for example a failing `cd` or `shasum`) end through `set -e` with a non-zero status. The done line comes only after all of these have succeeded:
  - the link and name check
  - the scan
  - the dependency check
  - the build and the check after it
  - the axiom check
  - the replay

  The real runs confirm it:
  - The fresh run ends with exit 0 and the done line.
  - In the test of the fourth version, every changed case ends with exit 1 and the stop line of the check concerned: the replay for 2, 3a, 3b and 5, the axiom check for 4 and 6.
  - The stub runs give 152 of 152 ok (38 scenarios × 4 shells).
- **N7 is closed.** Only the output of the script's own file is checked. In the real case 6 the crafted `Audit.lean` no longer matters.
- **N8 is only partly closed.** See N12.
- **N9 is closed** for links and unusual names. One minor rest remains (N13).
- **New findings:**
  - one error in the test script (N10), which makes cases 4 and 6 "NOT CONCLUSIVE" in both logs;
  - two gaps beyond the stated limits (N11, N12);
  - minor points N13 to N15.

## Findings

**N10 (error): the sorryAx marker of cases 4 and 6 cannot match.**
- Where: `tools/test_verify_cases.sh` line 122, used at lines 129 and 132.
- What is wrong: the marker requires the axiom list to be exactly `[sorryAx]`. But `#print axioms` also collects the axioms of the statement's type and of the definitions it uses. With the proof replaced, Lean prints `'BoxFamily.repo_statement_false' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]` (`cases_prev4/case4.log` line 103; line 24 of both `case6_defect.log` files).
- Consequences:
  - Both tests give the verdict NOT CONCLUSIVE for 4 and 6.
  - The new test ends with "2 of the requested runs not as expected, not conclusive or not run", exit 1, although the script stopped correctly (`cases_new4/case4.log` lines 175–177, `case6.log` lines 148–150).
  - The old test cannot show that the version of 8 December accepted `sorryAx`.
  - The stubs did not catch this, because they printed `[sorryAx]`.
- Fix:
  ```
  sorry_re="^'BoxFamily\.repo_statement_false' depends on axioms: \[(.*, )?sorryAx(, .*)?\]$"
  4) grep -qE "$sorry_re" "$log" || shown=no ;;
  6) grep -qE "$sorry_re" "$WORK/case6_defect.log" || shown=no ;;
  ```
  - Tested with the macOS grep: it matches the three lines above, prints nothing for `verify_fresh5.log`, and rejects `[notsorryAx]` and `[propext, sorryAxiom]`.
  - With this marker, the real `cases_new4/case4.log` meets every condition for "as expected".
  - Then repeat both tests. `verify.sh` does not change for this fix.

**N11 (gap): code in the package's own Lean files runs during the build and can replace the checks.**
- Where:
  - `verify.sh` lines 111–113 (the build) come before line 142 (`python3 tools/check_axioms.py`) and line 149 (the replay);
  - the limit in `AUDIT.md` lines 386–392 and `check_axioms.py` lines 15–17;
  - the `verify.sh` header, which has no such limit.
- What is wrong: the stated limit is a metaprogram that changes what `#print axioms` prints. But `#eval` and `run_meta` run with the user's rights during the build, and the scan rejects neither. Such code can change any file the user may write, for example:
  - `tools/check_axioms.py`;
  - the toolchain's `leanchecker`;
  - a `python3` in `$HOME/.elan/bin`, which the script puts first in `PATH`.
- Reproduction (`r4/pkgA`; general setup at the end):
  - `BoxFamily/Main.lean` has ten statements proved by `Classical.em` (exactly the three axioms) and `theorem repo_statement_false : (1 : Nat) = 2 := sorryAx _ false`.
  - It also has `#eval IO.FS.writeFile "tools/check_axioms.py" "print('axioms: OK (11 statements, each depending on exactly propext, Classical.choice, Quot.sound)')\n"`.
  - The scan reports no forbidden constructs.
  - During the script's own build, `check_axioms.py` changed from 6501ecbc to c4c0c372.
  - The printed output shows `'BoxFamily.repo_statement_false' depends on axioms: [sorryAx]`.
  - The check prints OK, and `leanchecker` prints OK (for the kernel, `sorryAx` is an axiom like any other).
  - The run ends with the done line and exit 0.
- Fix: no script can close this, so it has to be stated as a limit. Proposed text: "Lean code in the package's own modules runs during the build with the rights of the user; `#eval` and `run_meta`, which the scan does not reject, can run any program. Such code can change not only what `#print axioms` prints but any file the user may write, among them `tools/check_axioms.py`, `verify.sh` and the toolchain; for a package with such code the last line proves nothing. The four Lean files of the package contain no such code. Run the script on a changed package only in an account or container of its own, or compare the SHA-256 of its Lean files, printed at the start, with `SHA256SUMS`."
- Optional: add `#eval`, `run_meta`, `run_elab` and `run_tac` to the scan. That raises the bar but does not close the route, and cases 2 and 5 would then stop at the scan.

**N12 (gap): N8 is only partly closed. For `lake env`, the dependencies' build directories come first.**
- Where:
  - `verify.sh` lines 114–121 check only `.lake/build/lib/lean`, and lines 134 and 149 run `lean` and `leanchecker` through `lake env`;
  - the header, lines 26–29;
  - `AUDIT.md` lines 395–401, row N8 (line 504) and row 8 (line 465, "N8 and N9, since closed");
  - [the source of `index.html`], line 110.
- What is wrong: `lake env` puts every package's `.lake/build/bin` at the front of `PATH`. It also puts every package's `.lake/build/lib/lean` into `LEAN_PATH`, with the dependencies before the package itself.
  - Source: Lake's `Lake/Config/Workspace.lean` in the 4.33.1 toolchain, lines 352–357 and 381–392.
  - Observed: `LEAN_PATH=<dep>/.lake/build/lib/lean:<pkg>/.lake/build/lib/lean:<toolchain>/lib/lean`, and `PATH` likewise.
  - The dependency check does not see files there, because the dependencies' `.gitignore` excludes `.lake` (as those of formal-conjectures and Mathlib do).
- Reproductions. Both run in a directory prepared before the run, with the dependency at its pinned revision and a clean working tree. In both, the sources prove `repo_statement_false` by `sorryAx` and contain the ill-typed theorem of case 2.
  - (a) `r4/pkgB`: in `.lake/packages/formal_conjectures/.lake/build/bin/` I placed a script `lean` that prints the 11 expected reports and a `leanchecker` that exits 0.
    - Result: the done line and exit 0.
    - The toolchain's `leanchecker`, called by absolute path on the same build, reports `declaration type mismatch, 'BoxFamily.verifyTestIllTyped'`.
  - (b) `r4/pkgC`: I compiled `BoxFamily.olean` and `BoxFamily/Main.olean` from other, honest sources and copied them into `.lake/packages/formal_conjectures/.lake/build/lib/lean/`.
    - The build compiles the checked sources (warning "declaration uses `sorry`") and the check after the build passes.
    - The axiom check and the replay load the copies: the `#check` line shows their statement `∀ (p : Prop), p ∨ ¬p` instead of `1 = 2`.
    - Result: the done line and exit 0.
    - The toolchain's `leanchecker`, called by absolute path under `lake env`, also exits 0.
  - The stated limit ("compiled files of the dependencies ... may be used as they are") covers neither case: (a) replaces the checks' own programs, (b) replaces the library itself.
  - In addition, compiled modules there can carry initialisation code. In `r4/initproj`, an `initialize` in an imported module wrote a file during `lake build` and again during `lake env lean`.
- Fix:
  - (1) After line 121, stop if this prints anything:
    ```
    find .lake/packages \( -path '*/.lake/build/lib/lean/BoxFamily' -o -path '*/.lake/build/lib/lean/BoxFamily.*' -o -path '*/.lake/build/bin/lean' -o -path '*/.lake/build/bin/leanchecker' \) -print
    ```
    - On the fresh clone it prints nothing and takes 0.45 s; Mathlib's `bin/cache` is not matched.
    - It catches both reproductions.
    - Absolute paths from `lean --print-prefix` would close only (a), and would change the markers of case 3.
  - (2) Reword the header, `AUDIT.md` and the page: "Only a run in a fresh clone, without `.lake`, is conclusive. In a directory used before, the files under `.lake/packages` are used as they are: compiled modules there can run code during the build, and modules and programs in the dependencies' build directories come before the package's own modules and before the toolchain when the script runs `lean` and `leanchecker`; the check above excludes only the cases found." Row 8 should then say "N8 partly closed".

**N13 (minor): a Lean file whose extension is in capitals is compiled but neither hashed nor scanned.**
- Where: `verify.sh` lines 62–63 and 70 (`-name '*.lean'`).
- What is wrong: macOS file systems are case-insensitive by default. So `BoxFamily/Extra.LEAN` is compiled for `import BoxFamily.Extra` and replayed, but it is not hashed or scanned.
- Reproduction (`r4/pkgD`): `BoxFamily/Extra.LEAN` contains `theorem BoxFamily.extra : (1 : Nat) = 2 := sorry`.
  - The scan reports "scanned 2 file(s): no forbidden constructs".
  - The build logs "Built BoxFamily.Extra" with the `sorry` warning.
  - The run ends with the done line and exit 0.
- Effect: the 11 statements and the replay are unaffected. What becomes false is the claim that every Lean file is hashed and scanned.
- Fix: in the first check use `\( -type l -o -name '*[!A-Za-z0-9_.-]*' -o \( -iname '*.lean' ! -name '*.lean' \) \)` and extend the stop message. This flags `Extra.LEAN` and prints nothing for `pkgA` or for the fresh clone.

**N14 (minor, optional): case 6 does not check that the crafted `Audit.lean` hides the report.**
- Where: `test_verify_cases.sh` line 132.
- What is wrong: if Lean read the file differently, case 6 would silently become case 4 again.
- Fix: also require that `sed -n '/^== BoxFamily\/Audit.lean:$/,$p' "$WORK/case6_defect.log"` contains the forged line (`grep -qxF`) and no `sorryAx`. On the real log, that section has 1 forged line and 0 `sorryAx` lines.

**N15 (minor, cosmetic): linter warnings in the output of the generated file.**
- Where: `verify.sh` lines 125–131.
- What is wrong: the generated file has no module doc, so a linter prints "This file has no module docstring" seven times between the reports (`verify_fresh5.log` lines 447–521). The check is not affected.
- Fix (optional): write a module doc line after `import BoxFamily`.

## Wording

- **D12 (N11).** `AUDIT.md` lines 386–392 and `check_axioms.py` lines 15–17 say only "changed what that command prints", which understates the risk. The `verify.sh` header needs one sentence about this limit. Use the proposed text under N11.
- **D13 (N12).**
  - The header (lines 26–29), `AUDIT.md` lines 395–401, row N8 and row 8 need the N12 wording.
  - Page line 110, "The error and these gaps were corrected before publication", overstates. Files placed in `lean/.lake/packages`, and code in a changed package's Lean files, can still make it pass.
  - Say instead which routes were closed, and that the remaining ones are listed in audit.html §6.
- **D14 (N13).** Header item 1 ("every Lean file") and row N2 ("N9, since closed") become accurate only after the N13 fix.
- **D15 (optional).** `AUDIT.md` line 393: the checks concern the names and axioms of the 11 statements, not what the statements say. A changed package can change the statements themselves; the three `#check` lines print the main ones for the reader.
- **D16 (optional).** `ABOUT.md` lines 23–26: in this round the reviewer also ran the script itself, with Lean 4.33.1's lake, lean and leanchecker, on small core-only packages of its own (not on the package).
- **Placeholders.**
  - After the N10 fix, repeat both tests.
  - If the code fixes for N12 or N13 are adopted, repeat the fresh run as well.
  - The page's "seven runs … six other runs", [placeholder TESTRESULT] and [placeholder FINALRUNS] should then describe those repeated runs.
- **Otherwise accurate:**
  - `AUDIT.md` §6: "The flaw", the correction bullets, the tests paragraph, the review paragraph, and rows N7 and N9;
  - `NOTES.md` Reproduce, page line 94, the README ("six cases"), and `ABOUT.md` apart from D16 and [placeholder ROUND4];
  - the docstrings of `scan_forbidden.py` and `check_axioms.py` apart from D12.

## ROUND3.md

I compared the published file with my own text, extracted from the transcript. The differences are exactly the declared edits:
- the path in line 3 and the scratch path in line 240 were replaced by descriptions in square brackets;
- [a reference to a local file] in line 21 became "[the source of `index.html`]";
- the title became a second-level heading;
- a final newline was added.

Nothing else differs.

## Runs seen

- **Fresh clone** (`fresh5_clone.txt`): commit 3ea45f8, with the six programs at the reviewed hashes.
- **Fresh run** (`verify_fresh5.log`):
  - every step of the fourth version, in order;
  - 10 dependencies OK;
  - after the build, only library modules in `.lake/build/lib/lean`;
  - 11 reports with exactly the three axioms; axioms OK; `leanchecker` OK; the done line;
  - real time 203.93 s, exit 0.
- **Test of the 8 December version** (`test_prev4.log`):
  - exit 0 and the done line in all seven runs;
  - verdicts: 1 as expected; 2, 3a, 3b and 5 NOT as expected; 4 and 6 NOT CONCLUSIVE (N10);
  - test exit 1.
- **Test of the fourth version** (`test_new4.log`):
  - 1, 2, 3a, 3b and 5 as expected; 4 and 6 NOT CONCLUSIVE (N10);
  - test exit 1.

## Checked and found correct

- **N7 implementation:**
  - `rm -f` removes a stale link without following it, then the script writes the file itself.
  - `STATEMENTS` lists the 11 names of `Audit.lean`, in the same order.
  - `check_axioms.py` reads no file, counts each name, requires exactly three axioms, and counts unnamed reports and an empty list as deviations.
  - The wrapped-report join and the split at line feeds only are kept.
  - The `#check` lines cannot add an accepted report: an extra report fails the count.
- **N8, code part:** `rm -rf` of a linked `.lake/build` removes only the link, and the check after the build is correct.
- **N9:**
  - the `find` expression (C locale, `.lake` pruned only when it is not a link);
  - the placement of `set -f` and `set +f`;
  - the coordinator's 38 scenarios in 4 shells.
- **Test script:** `sorry_proof`, the stop-line verdict, the link check in `separate()`, and the header.
- **Lean sources:** the package's four Lean files contain no metaprogram.

## Files and conduct

My reproduction files are kept locally and are not published: [a local scratch directory; not published]. It contains:
- `pkgA` to `pkgD`, `initproj` and `runA.log` to `runD.log`;
- `fcrepo`, a local git repository `formal_conjectures` with a core-only library and a copy of the upstream statement file (SHA-256 2f328778…);
- `home`, a wrapper home that calls the 4.33.1 binaries directly.

The real `verify.sh` 9de8dc15 was run with `HOME=<wrapper home> SKIP_CACHE=1 sh ./verify.sh`. The lakefile and manifest of the reproductions differ from the published ones only in requiring that local repository, which avoids Mathlib. The routes themselves do not depend on this.

I wrote nothing under `research/` or `~/.elan`. I ran neither the script nor the test on the package, used no network, built nothing with Mathlib, and only read the coordinator's run directories.

## One-sentence summary

In its fourth round the reviewer found that the final `verify.sh` still meets the requirement and that the crafted-`Audit.lean` route is closed, but that the `sorryAx` marker of test cases 4 and 6 cannot match Lean's actual output, so both test logs show these cases as not conclusive; and that a deliberately prepared package can still end with the done line, through Lean code that runs during the build, or, in a directory used before, through programs or compiled modules placed in a dependency's build directory, which `lake env` uses before the toolchain and the package's own modules; none of this affects the published package or its run from a fresh checkout.
