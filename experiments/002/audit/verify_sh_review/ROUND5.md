# Report of the reviewer: correction of `lean/verify.sh`, fifth round (9 December 2026)

The reviewer's answer after reading the corrections made after its fourth report: the fifth version of `verify.sh`, the logs of the runs made with it and drafts of the documentation. File names in the report refer to the package `lean/`. Of the programs it read, `verify.sh` is in `reviewed5/` and `offline_clean_rebuild.sh` in `reviewed3/`; `lean/` now holds later versions of these two, written after this report. The other four are unchanged in `lean/tools/`. The logs it read are in `reviewed5/logs/`: there, `verify_fresh6.log` and `verify_fresh6_time.txt` of the report are `verify_fresh_checkout_2026-12-09.log` and `verify_fresh_checkout_2026-12-09_time.txt`, `test_new5.log` is `test_verify_cases_2026-12-09.log`, and `test_prev5.log` is `test_verify_cases_previous_2026-12-09.log`. Where the report says that `lean/logs/` matches the runs, it refers to these logs, which `lean/logs/` held at the time. Line numbers refer to the versions it read and to the drafts, which are not published. The case directories it mentions and its own reproductions are kept locally and are not published. Two local paths were replaced by descriptions in square brackets, and the report's title was made a second-level heading; nothing else was edited. What was done about each finding is listed in `../../audit.html`, section 6.

## Fifth round: reading of the corrections after the fourth report (experiment 002, `lean/verify.sh`), 9 December 2026

Paths are relative to [a local directory] (published as `experiments/002/`). The package is `lean/`.

What I read:
- the programs at the given hashes: `verify.sh` 430d24c7, `check_axioms.py` 038dbaac and `test_verify_cases.sh` fa64c921; `scan_forbidden.py` 423f8fc2, `check_deps.py` 79b87a56 and `offline_clean_rebuild.sh` 271a669a are unchanged;
- `AUDIT.md` §6 with the three paragraphs filled in after the runs;
- `NOTES.md` Reproduce, lines 94 and 110 of the page source, the README, `audit/verify_sh_review/ABOUT.md` and `ROUND4.md`;
- the runs in the coordinator's scratch directory (`runs002/`, `cases_prev5/`, `cases_new5/`), after `final_status5.txt` showed that both tests had ended (18:43Z).

## Verdict

- **Requirement:** the final version meets it.
- **Code:** N10, N12, N13, N14 and N15 are corrected correctly. I found no new error in 430d24c7 or fa64c921.
- **N11:** it is now stated as a limit. The statement is accurate apart from D17 and D18.
- **New route outside the stated limits (N16, a gap):** a Python module added to `lean/tools/`. The fix is `python3 -I`.
- **Documentation:** accurate apart from D17 to D21.
- **ROUND4.md:** it differs from my fourth report only by the declared edits.
- **Published package and runs:** none of this affects them.

## Code

**N10.** The new `sorry_re` is the anchored pattern I proposed. Inside double quotes, `\$` gives `$`, and `\[` and `\.` stay escaped.
- It matches `[sorryAx]` alone and `sorryAx` among other axioms. It does not match names such as `sorryAxFoo`.
- On the real logs, the markers of cases 4 and 6 are found in `cases_new4/`, `cases_prev5/` and `cases_new5/`.
- `test_prev5.log` now judges cases 4 and 6 "NOT as expected", where it used to say "NOT CONCLUSIVE".
- The change to `pat` only widens the lines that are displayed.
- Both scripts parse under sh, dash, bash and zsh (`-n`).

**N12.** The loop in `verify.sh` (lines 141–153) is correct.
- It runs with globbing on (after `set +f` at line 110).
- Because it tests `-e || -h`, it finds files, directories and dangling links, and targets reached through a linked `.lake` or `build` directory.
- It also finds other capitalisations (`LeanChecker`, `boxfamily.OLEAN`). I checked this in all four shells.
- With the final script, my round-4 packages now stop with the new message and exit status 1: pkgB (planted `lean` and `leanchecker`) and pkgC (planted `BoxFamily.olean` and `BoxFamily/`).
- The loop covers the default layout only. All ten pinned dependencies use that layout, and check_deps.py covers their lakefiles.

**N13.** pkgD (`BoxFamily/Extra.LEAN`) now stops at the name check.

**N14.** The rule in the test script (lines 135–138) checks three things:
- the `sorryAx` report from the test's own file;
- the forged report after `== BoxFamily/Audit.lean:`;
- no `sorryAx` after that header.

In `case6_defect.log`, the test's own file comes before the Audit section, which is what the `sed` range needs. The `audit_out=$(sed …)` line under `set -e` could only fail if that file were missing, and the test creates it before the run.

**N15.** The module doc line is written at line 159. `verify_fresh6.log` has no linter warning.

**check_axioms.py.** Only the docstring changed.

**pkgA** (the N11 route, an `#eval` during the build) still ends with the done line, as is now documented.

## Runs and logs

**Fresh run.** `verify_fresh6.log` and `verify_fresh6_time.txt`:
- clone at 3ea45f8, with the corrected programs copied in; the Lean files are as in that commit's SHA256SUMS;
- started 18:18:08Z, real 204.95 s, exit 0;
- dependencies cloned and 8690 cache files downloaded;
- every check line is present and the run ends with the done line.

**Test of the version of 8 December 2026** (`test_prev5.log`, started 18:21:33Z):
- exit status 0 and the done line in all 7 runs;
- verdicts: case 1 as expected, cases 2–6 "NOT as expected";
- harness exit 1.

**Test of the final version** (`test_new5.log`, started 18:31:06Z):
- all 7 runs as expected;
- cases 2, 3a, 3b and 5 stopped at the replay, cases 4 and 6 at the axiom check;
- the last lines of the case logs agree with the verdicts;
- harness exit 0.

**Copies used by the tests.** Their formal-conjectures oleans carry the build time of the fresh run (18:20:38Z), so the tests ran in copies of the fresh checkout after its run, as §6 says.

**Logs in the package.** `lean/logs/` now matches the runs byte for byte (e19b3e14, 106b9233, 617266d6, a5b3dba9). `reviewed4/logs/` matches the round-4 runs I read.

## Filled paragraphs of §6

- **"Results of the tests":** accurate. Optional: "Both tests of the final version" could be read as "two tests of the final script". "Both tests of the final round" would avoid that.
- **"Run from a fresh checkout":** accurate apart from D20.
- **Provenance paragraph:** accurate (18:18, 18:21, 18:31; logs in `lean/logs/`).

## New route outside the stated limits: N16 (gap)

**Cause.** `verify.sh` runs `python3 tools/scan_forbidden.py`, `python3 tools/check_deps.py` and `python3 tools/check_axioms.py` (lines 109, 125, 175).
- Python puts the script's own directory first on `sys.path`.
- `re`, imported by check_axioms.py and scan_forbidden.py, is not loaded at start-up.

So an added file `lean/tools/re.py` is imported in place of the standard module.

**Why no check notices it.**
- The name check lets it pass (an ASCII name, not a link, not a Lean file).
- The script prints no hash of it.
- `shasum -c SHA256SUMS` does not report files that are not listed.

No Lean code, no `.lake` file and no configuration file is involved, and every published file keeps its SHA-256.

**Reproduction 1: full run.** I used one of my core-only packages (a local stand-in for formal-conjectures):
- final `verify.sh` and the three Python programs byte-identical to the package's;
- `repo_statement_false` proved by `sorryAx`, and no metaprogram;
- plus a 15-line `tools/re.py` that loads the real `re` in its place and, for check_axioms.py only, rewrites the `sorryAx` report on standard input.

Run with `SKIP_CACHE=1` (Homebrew python3 3.15.2):
- the output shows `depends on axioms: [sorryAx]`;
- then `axioms: OK (11 statements, …)`, `leanchecker: OK` and `== done: all checks passed ==`;
- exit status 0.

**Reproduction 2: check_axioms.py alone.** I fed it the real axiom output of the fresh run, with `sorryAx` inserted. It reports OK under both 3.15.2 and /usr/bin/python3 3.9.6.

**With `python3 -I`** in a scratch copy of the script, the same package stops at the axiom check with exit status 1.

**Same weakness in the offline script.** `tools/offline_clean_rebuild.sh`:
- line 38 runs `python3 -c "import json,…"` in the caller's directory, which per NOTES is the experiment directory, so a `json.py` there is imported (checked with both Pythons);
- line 26 copies `tools/*.py`, so an added `re.py` goes into the new directory too.

**Fix.** Add `-I` to these four calls. In isolated mode Python adds neither the script's directory nor the working directory to the path, and ignores the PYTHON* variables and the user's site directory. The programs import only the standard library, and under `-I` the scratch run passed the scan and the dependency check as before.

The logs name the SHA-256 of the script, so after this change they would be of 430d24c7. Either repeat the runs or state the difference.

**Other programs.** I found no other program in the run that loads code from a file added outside `lean/.lake`. I considered:
- sh, find, sed and shasum (Perl does not search `.`);
- git, which runs only in the dependency checkouts;
- elan, which takes `lean-toolchain` first;
- lake (a `lakefile.lean` would be a Lean file outside the library, which stops the script);
- lean and leanchecker.

**Published package.** It is not affected: `lean/tools/` holds only the five programs, and the experiment directory has no Python file at its top.

## Documentation

Now accurate:
- the limits name build-time code, the reused directory, the three configuration files and the scope of the 11 statements;
- "every Lean file" holds since N13;
- the four Lean files contain no metaprogram (only imports, `#print axioms`, `#check` and one `set_option … in`);
- rows 8, N2 and N8, and the fourth-round table (N10–N15, D12–D16), match my report;
- ABOUT's summary of ROUND4 is correct.

**D17. The advice to compare hashes.** The advice "compare the SHA-256 of its files, printed first, with SHA256SUMS (in the directory above)" is in `verify.sh` lines 37–38 and 47–48, and in AUDIT limits 1 and 4. It falls short in two ways:
- **(a) Coverage.** The script prints hashes only for the three configuration files and the Lean files. It does not print them for `verify.sh`, `tools/` or added files, and N16 passes with all printed hashes unchanged.
- **(b) Timing.** After a run with build-time code, that code may have changed SHA256SUMS in the directory above or a saved log. A changed copy can also bring its own SHA256SUMS.

Suggested wording: "for a copy that is not a fresh clone of the published repository, compare all of it with the published files before the run (every file, and no file more), or run it only in an account or container of its own."

**D18. Two phrases say too much.** "no script can close this" (row N11) and "the gaps closed as far as a script can" (page, line 110). A script that refused, before the build, any file differing from the published ones, or that ran the build in a sandbox, would close N11 for the published package. What holds is that no check after the build can. Suggested wording: "checks after the build cannot close this" and "the gaps were closed, except two, which are stated as limits".

**D19. Review paragraph and ABOUT.**
- The AUDIT review paragraph says "in the fourth round it also ran the script on such projects", and ABOUT says the same. In this round I also ran the final version on five such packages.
- ABOUT's last paragraph: references to local files were replaced as well. Suggested: "local paths and references to local files".

**D20. "Run from a fresh checkout".** "no module outside the library and none in the build directories of the dependencies" reads as if those build directories held no module at all. Suggested: "no compiled module outside the library in its build directory, and no module of the library and no program `lean` or `leanchecker` in the build directories of the dependencies".

**D21 (optional).** "a module `BoxFamily`" appears in `verify.sh` item 3 and its stop message, the AUDIT bullet, row N12 and the third limit. The check covers every module of the library, so "a module of the library", as NOTES and the page already say, is more precise.

**If N16 is fixed with `-I`,** "Lean code in a changed package" (NOTES, page line 94, the limits) stays accurate. If it is not fixed, it should read "code in a changed package", and N16 needs its own limit.

## ROUND4.md

Compared with my fourth report, the only differences are the declared edits:
- the header, and the title made a second-level heading;
- two local paths (report lines 3 and 194) replaced by descriptions;
- two references to local files (lines 84 and 153) replaced by descriptions;
- three placeholders (lines 143 and 146) written as [placeholder NAME];
- a final line feed.

## Summary sentence (for the placeholders REVIEW5 and ROUND5)

In its reading of the corrections made after its fourth report, the reviewer found N10 and N12 to N15 corrected without new errors, the runs of the final version and their logs sound, and the limits stated accurately apart from the advice to compare SHA-256 sums after a run and some wording; outside those limits it found one further way for a prepared package to pass every check with all published files unchanged: a Python module added to `lean/tools/` was loaded by the checking programs in place of a standard module (N16).

## Local files (not published)

[A local scratch directory; not published] contains:
- `pyshadow/`: the planted module, the check of check_axioms.py alone, and the `-c` test;
- `pkgE/`: the package of the full run, with `runE.log` and `runE_I.log`;
- `verify_I.sh`: the scratch copy of the script with `-I`;
- `globt/`: the tests of the dependency check with links and capitalisations;
- `case6rule.sh`: the case 6 rule applied to the real logs.

The final script's runs on pkgA–pkgD are in `review002_scratch/r4/final_pkgA.log` to `final_pkgD.log`.
