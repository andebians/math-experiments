# Report of the reviewer: correction of `lean/verify.sh`, first round (9 December 2026)

The report as the reviewer wrote it, about the first version of the correction: the files in `reviewed/` (file names and line numbers in the report refer to them; `verify.sh` and `test_verify_cases.sh` are in `lean/` and `lean/tools/` of the package). One local path was shortened; nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Referee report: correction of verify.sh for experiment 002

**Verdict.** The corrected `verify.sh` meets the requirement. In every failure scenario I tried, under every shell tested, it ended with a non-zero exit status and without `== done: all checks passed ==`. That includes (a) a failing kernel replay and (b) a toolchain without `leanchecker`. The test harness is the weak part. It can modify the package it claims to leave alone (finding 1, an error). It also never checks *why* a case failed (finding 3). `check_axioms.py` never accepted a wrong genuine Lean output, but it can be fooled by a deliberately crafted Audit.lean (finding 4).

**Versions reviewed** (sha256 prefixes):
- `verify.sh` 4b45db45…
- `check_axioms.py` 6b81306d…
- `test_verify_cases.sh` 94cdb3b1…. This file changed twice while I was reviewing it (16:12 added cases 3a/3b and the selected-line output; 16:25 only added the WORKDIR redaction). Line numbers below refer to 94cdb3b1.

I changed nothing under research/ and nothing in ~/.elan; `~/.elan/known-projects` has no entries from my scratch directory.

### Findings

**1. error — test_verify_cases.sh lines 31 and 62 (effects at lines 45, 69–77, 94–99)**
- **What is wrong:** the claim "the package itself is not changed" (line 10) is false when the package directory is reached through a symlink, for example after `cd ~/link-to-pkg`.
  - `PKG` is the logical `pwd`.
  - BSD `cp -R` copies a symlink given on the command line as a symlink, so `$WORK/caseN` becomes a link to the real package.
  - Line 45 then overwrites the package's own `verify.sh` with SCRIPT. When the old version is being tested, that silently puts the old script back.
  - Case 2 appends the ill-typed `run_meta` declaration to the real `Main.lean`.
  - Case 4 appends the `sorryAx` theorem to `Main.lean` and a `#print axioms` line to `Audit.lean`.
  - The `lake build` inside verify.sh writes the faulty build into the package's own `.lake`.
- **Reproduced** with a stub package: after `sh tools/test_verify_cases.sh <old verify.sh> W 4`, run from inside the symlinked path, `W/case4` was a symlink. `Main.lean`, `Audit.lean` and `verify.sh` of the package had all changed, and no warning was printed.
- **Fix:**
  - Use `cd -P … && pwd -P` for PKG, for the directory of SCRIPT and for WORK, and use these physical paths in the containment test at line 35.
  - After line 62, add `[ -d "$WORK/case$n" ] && [ ! -L "$WORK/case$n" ] && ! [ "$WORK/case$n/verify.sh" -ef "$PKG/verify.sh" ] || { echo "copy failed"; exit 1; }`.

**2. gap — test_verify_cases.sh lines 82–83**
- **What is wrong:** the same mechanism applies to the toolchain. If `$ELAN_DIR/toolchains/$TC` is a symlink (a linked or relocated toolchain), the "copy" is a symlink, and `rm …/bin/leanchecker` deletes leanchecker from the user's real toolchain.
- **Reproduced** with a fake toolchain directory. It does not apply on this machine: the toolchain is a real directory with no symlinks inside.
- **Fix:** refuse to run if `[ -L "$ELAN_DIR/toolchains/$TC" ]`, or copy with `cp -cRpH`. Before the `rm`, also assert that the copied `bin/leanchecker` is not the same file as the original (`-ef`).

**3. gap — test_verify_cases.sh lines 43–55 and the loop**
- **What is wrong:** the harness gives no verdict and always exits 0. "Exit ≠ 0 and no final line" looks the same whichever stage stopped the script, and an old script that stops early looks correct. Concrete risks:
  - Cases 3a and 3b run under `env -i` with PATH=/usr/bin:/bin. On a Mac without the Command Line Tools, /usr/bin/python3 and /usr/bin/git are only stubs. Both scripts would then stop at the source scan, and the old script would appear to pass case 3.
  - The case-2 metaprogram needs `Lean.Meta.Basic` in the import closure. Mathlib provides it now, but it could stop compiling under another toolchain.
  - In my stub dry run, a plumbing error made cases 3a and 3b of the corrected script stop at the axiom check, and the summary line looked exactly like a correct result.
- **Current results are fine:** the real runs in `scratchpad/cases_new` and `cases_prev` reach the intended stage for both versions (I read their logs). So this is a weakness of the harness as a published, reusable test, not of today's results.
- **Fix:**
  - Require precondition markers in each caseN.log, independent of SCRIPT:
    - all cases: `Build completed successfully`;
    - case 2: `(kernel) declaration type mismatch, 'BoxFamily.verifyTestIllTyped'`;
    - case 3a: `does not have the binary`;
    - case 3b: `could not execute external process 'leanchecker'` or `leanchecker not found`;
    - case 4: `'BoxFamily.verifyTestSorry' depends on axioms: [sorryAx]`.
  - Print "as expected" or "NOT as expected" for each run, and exit non-zero on any deviation.
  - For case 3, put a WORK/bin directory containing links to only python3, git and shasum on the PATH, instead of relying on /usr/bin.

**4. gap — check_axioms.py lines 17–18 and 21–25**
- **What is wrong:** the check can be fooled by a crafted Audit.lean. It takes statement names from the raw file text, including comments, and counts any output line of the right shape as a report.
  - Lean's `#print "…"` prints an arbitrary string as an info message (Lean/Elab/Print.lean:227).
  - The source scan strips strings and comments, so it does not see this.
- **Reproduced** on a project that uses only Lean core: the real `#print axioms X` placed inside `/- … -/`, plus `#print "'X' depends on axioms: [propext, Classical.choice, Quot.sound]"`, passed both scan_forbidden and check_axioms (exit 0). This needs deliberate crafting, so it limits the guarantee rather than affecting the current file.
- **Fix:**
  - Take the names from the source after stripping comments and strings (reuse `strip()` from scan_forbidden.py). Every listed name then gets a real report, so any forged extra report makes its count 2.
  - Better: run `lean --json` and require each report's `pos.line` to be the line of its `#print axioms` command.
  - Optionally, reject anything in Audit.lean other than `import`, `#print axioms`, `#check` and comments.

**5. gap — verify.sh lines 42–47 and the header at lines 8–13**
This is outside the four required checks, but it changes what "all checks passed" certifies.
- **What is wrong:** the pinned dependency revisions and the sha256 of the upstream statement file are printed but never compared with expected values. Lake only *warns* about local changes in a dependency (Lake/Load/Materialize.lean:37–38). So an edited `.lake/packages/formal_conjectures/…/IntegralBoxUniqueness.lean` still ends with the "done" line, for example with SKIP_CACHE=1.
- **Fix:**
  - Compare each `git -C "$p" rev-parse HEAD` with the revision in lake-manifest.json.
  - Require an empty `git status --porcelain` in each dependency.
  - Compare the statement file's sha256 with 2f328778…0f01.
  - Alternatively, say in the header that these values must be checked by hand.

**6. minor — check_axioms.py lines 15, 18 and 30–33: false rejections**
These fail in the safe direction, but with misleading messages. Each was reproduced with Lean 4.33.1:
- Names with a prime: `'T.good'' …` does not match the pattern `'([^']+)' `.
- Full names of 60 or more characters: Lean then wraps the axiom list over three lines at width 120. Lines of 120 characters fit and longer ones wrap; the longest current name has 42 characters.
- Names in «» that contain a space: line 18 requires `\S+\s*$`, and the message then says "reported, but not listed".
- A `#print axioms` line written twice: rejected as "reported 2 times".

Fix:
- Join wrapped continuation lines, or better use the `data` field from `lean --json`.
- Match reports with `^'(.*)' (depends on axioms: \[(.*)\]|does not depend on any axioms)$`.
- Compare `len(got)` with `names.count(name)`.
- Read stdin explicitly as UTF-8.
- Document any limits that remain.

**7. minor — verify.sh lines 67–70**
- **What is wrong:** `status` is a read-only parameter in zsh, so `zsh verify.sh` aborts at line 67 even for a correct package. This was reproduced. It is safe but needless, since zsh is the default shell on macOS. Running it as `./verify.sh` or under sh, dash, bash or `zsh --emulate sh` works.
- **Fix:** rename the variable to `rc`.

**8. minor — verify.sh messages and the scope of the replay**
- Line 62 says "the axioms differ from the expected ones" for *any* failure of check_axioms, including a statement reported 0 times, a duplicate, an unlisted report, or python3 missing (exit 127). Suggested wording: "the axiom check failed (see above)".
- Line 52 says "rebuild of BoxFamily.Audit", but `lake env lean` only re-elaborates the file and writes no .olean.
- Line 66 and the header (lines 11–12) should say that only BoxFamily.Core and BoxFamily.Main are replayed. Mathlib and the formal-conjectures module with the definitions are trusted from their .olean files.
- For future-proofing:
  - line 68 could pass `BoxFamily`, since leanchecker treats each argument as a module-name prefix (LeanChecker.lean:93);
  - line 35 could scan `BoxFamily.lean BoxFamily/*.lean`, so that a new module is not skipped silently.

**9. minor — test_verify_cases.sh lines 32–35**
- **What is wrong:** `mkdir -p` runs before the check that WORKDIR lies outside the package. A refused WORKDIR such as `./work/sub` therefore leaves empty directories inside the package (reproduced). The check also compares logical paths.
- **Fix:** resolve the parent directory with `cd -P` and test before calling mkdir, or remove the created directories on refusal.

**10. minor — test_verify_cases.sh line 30**
- **What is wrong:** an assignment containing two command substitutions takes the status of the last one (`basename`). A non-existent directory therefore gives `SCRIPT=/verify.sh` without stopping (reproduced in sh and dash). The harness then prints an empty sha256, clones the package and runs the pre-check before failing at line 45.
- **Fix:** add `[ -f "$1" ] || exit 2`, and do the `cd -P` in a separate assignment.

**11. minor — test_verify_cases.sh line 41**
- **What is wrong:** if `cp -c` fails after it has created `$2`, the fallback `cp -Rp "$1" "$2"` copies *into* `$2/<basename>`, and `2>/dev/null` hides the reason. On macOS, `cp -c` already falls back to an ordinary copy across file systems (man cp), so this fallback only matters elsewhere. Note that GNU cp reads `-c` as `--preserve=context`.
- **Fix:** `… || { [ ! -e "$2" ] && cp -Rp "$1" "$2"; }`, and keep stderr.

**12. minor — documentation and publication**
- **verify.sh lines 15–17.** The sentence about 8 December is accurate (see below). It should add that the published 8 December run is *not* affected: `logs/clean_rebuild_2026-12-08.log` shows `leanchecker: OK`, which the old script printed only after a successful replay, and exactly the three axioms for all 11 statements. Without this, readers may doubt the earlier result.
- **"tests both versions".** This should point to the published harness logs for both versions.
- **Harness header.**
  - Cases 3a and 3b share the case3 copy.
  - On file systems without cloning, the 2.7 GB toolchain is also fully copied.
  - WORKDIR is never removed.
  - The pre-check registers every copy, including case 3, in ~/.elan/known-projects.
- **Redaction.** caseN.log files are not redacted: case3a.log contains the scratch path in elan's error message.
- **check_axioms.py line 4.** The usage pipeline hides lean's exit status; say that it must be checked separately, as verify.sh does.
- **Line 53.** `awk -v` interprets backslash escapes in the path; `ENVIRON` avoids that.

**13. minor, context only — scan_forbidden.py line 11 (not part of the correction)**
The source scan misses `run_meta`, `run_elab`, `#eval`, `#print "…"`, `sorryAx` and `builtin_initialize`; the regex does not match `initialize` after `_`. Cases 2 and 4 rely on these gaps, and the scan's docstring already says it is not authoritative. If the list is extended, cases 2 and 4 need another way to inject the defect.

### What I checked and found correct

**verify.sh shell semantics.** I replaced `lake` with a stub and ran the script under /bin/sh (bash 3.2 POSIX), `bash --posix`, bash, /bin/dash and `zsh --emulate sh`.
- Each of these ended with exit 1 and without the final line:
  - a failing source scan or build;
  - a failing `lake env lean`;
  - `sorryAx` in the axiom output, or empty output;
  - a failing replay, leanchecker missing (exit codes 1, 127, 255), or a replay killed by SIGSEGV.
- A run where everything passed gave exit 0 and the final line.
- `x=$(…) || {…}` uses the substitution's status, as POSIX requires.
- The status of `printf … | python3 …` is python's.
- `|| status=$?` captures the failing code.
- `lake env` passes exit codes through (3→3, SIGSEGV→139) and puts the toolchain's bin directory first on PATH (Lake/Config/Env.lean:237–241).
- leanchecker 4.33.1 accepts several modules and exits 1 on a kernel error or a missing .olean.
- The header at lines 8–13 matches the code.

**Header sentence about the 8 December version.** Accurate. Against the same stubs in all shells, the old script printed `== done: all checks passed ==` and exited 0 in each of these cases:
- a failed or killed replay;
- a missing leanchecker, both with the elan proxy (replay fails) and without it ("skipped");
- `sorryAx` in the axiom output.

The cause is that `set -e` is ignored for the failing first command of `… && echo OK` inside the `if`. It is also accurate that the old script did not check the axioms itself.

**check_axioms.py.** It rejected every wrong genuine output I tried: a missing statement, a duplicated report, an extra unlisted report, a duplicated axiom, a missing axiom, an added `Lean.ofReduceBool`, `sorryAx`, and empty input. It correctly accepts reordered axioms and lines prefixed with `info: file:line:col:`.

**Harness mechanisms**, tested on the real toolchain with a project that uses only Lean core:
- **Case 2:** the metaprogram compiles without any message (given `import Lean`), passes the scan, and makes leanchecker exit 1 with "(kernel) declaration type mismatch".
- **Case 4:** passes the scan, the build only warns, `#print axioms` shows `[sorryAx]`, and leanchecker accepts it.
- **Case 3:**
  - elan 4.5.0 installs a `leanchecker` proxy.
  - The cloned toolchain counts as up to date for `--no-build`.
  - 3a fails with "does not have the binary" (exit 1).
  - 3b fails with "could not execute external process 'leanchecker'" (exit 255).
- **Guards and portability:**
  - The guard against rebuilding Mathlib fails safe.
  - The harness runs under sh and dash and handles paths with spaces.
  - With a package directory that is not a symlink, the stub package was left unchanged.

**Real logs.** The new `logs/verify_fresh_checkout_2026-12-09.log` shows the corrected script completing on the real package: axioms OK, leanchecker OK, exit 0.

My stubs and the small Lean project are in a local scratch directory; I deleted the toolchain clone.
