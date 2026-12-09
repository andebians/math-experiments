# Review of the correction of `lean/verify.sh` (9 December 2026)

Before the correction of `lean/verify.sh` was published, a separate AI instance reviewed it:
Claude Opus 5.5 in Claude Code, with a context separate from the instance that wrote the
correction. It reviewed four versions of the correction, each written after its report on the
one before, and then read the corrections three times: those made after its fourth report
(fifth round), those made after that reading, in the version of the programs published in
`lean/` (sixth round), and the corrections of the descriptions made after that (seventh round).
It received:

- the published version of 8 December 2026;
- the version of the correction to be reviewed in each round, with the logs of the runs made with
  it once there were such logs;
- the sources of the package, a log of 8 December 2026 and, from the second round on, drafts of
  the documentation.

Its task was to check adversarially that:

- the script can report success only if every check succeeded;
- the axiom check accepts no wrong output;
- the test script tests what it claims and leaves the package unchanged;
- the comments, messages and documentation are accurate.

It was not allowed to change the package, to run builds that need Mathlib, to run the script or
the test on the real package, or to use the network. It tested the scripts with stub programs in
place of `lake`, `lean` and `leanchecker` under `/bin/sh` (bash 3.2 in POSIX mode), dash, bash and
zsh. It tested the mechanisms of the test cases, and its attacks on the checks, with Lean 4.33.1
on small projects that use only Lean core. From the fourth round on it also ran the script itself,
with the `lake`, `lean` and `leanchecker` of Lean 4.33.1, on small packages of its own that use
only Lean core and a local stand-in for formal-conjectures (not on the package). Its stubs and
projects are kept locally and are not published.

- `REPORT.md`: its report on the first version, with 13 findings: one error, four gaps and eight
  minor points.
- `REREAD.md`: its report on the second version. Ten findings of the first round resolved, one
  left unchanged on purpose, two only partly resolved; six new findings (two gaps and four minor
  points) and seven points in the documentation.
- `ROUND3.md`: its report on the third version. It found that this version met the requirement
  and that its runs and logs matched it. Of the second-round findings it rated ten as resolved and
  three as only partly resolved. Its new findings: two gaps, which only a deliberately prepared
  package could exploit (a crafted `Audit.lean` could hide a proof by `sorryAx` from the axiom
  check, and compiled files already in `.lake` were used without a check), one minor point about
  the list of Lean files, two minor points about the test script and four points in the
  documentation.
- `ROUND4.md`: its report on the fourth version. It found that this version met the requirement
  and that the route of the crafted `Audit.lean` was closed. Its new findings: one error in the
  test script (the marker of the two cases with `sorryAx` could not match Lean's output, so that
  the logs showed these cases as not conclusive); two gaps, which only a deliberately prepared
  package could exploit (Lean code in the package's own files runs during the build and can change
  the checks; in a directory used before, modules and programs in the build directories of the
  dependencies come first when the script runs `lean` and `leanchecker`); three minor points; and
  five points in the documentation.
- `ROUND5.md`: its reading of the corrections made after its fourth report. It found them made
  without new errors and the runs of the fifth version sound. It found one further gap, which
  only a deliberately prepared package could exploit: a Python module added to `lean/tools/` was
  loaded by the checking programs in place of a standard module (N16). It also found five points
  in the documentation, among them that the advice to compare the printed SHA-256 sums fell
  short.
- `ROUND6.md`: its reading of the corrections made after its fifth report, in the version of the
  programs published in `lean/`, with the logs of their runs (in `lean/logs/`). It found N16
  closed, the other corrections made without new errors, the runs and logs sound, and no way to
  defeat the checks for a run in a fresh clone of the published repository; it noted one
  omission on the experiment page (D22) and three optional wordings.
- `ROUND7.md`: its reading of the corrections of the descriptions made after its sixth report: it
  found them accurate apart from two points (the scope of the summary of its last readings on the
  experiment page, and this description's account of the edits, which did not cover the at signs
  in `ROUND6.md`), and `ROUND6.md` different from its report only by the declared edits.
- `reviewed/`: the files it reviewed in the first round: `verify.sh` (SHA-256 `4b45db45…`),
  `check_axioms.py` (`6b81306d…`) and `test_verify_cases.sh` (`94cdb3b1…`). In the package the
  last two are in `lean/tools/`. The test script changed twice while the reviewer was at work:
  first cases 3a and 3b and the selection of output lines were added, then the replacement of
  the working directory's path by `WORKDIR`. The report refers to the last of these versions, the
  one in `reviewed/`.
- `reviewed2/`: the files it reviewed in the second round: `verify.sh` (`5657807a…`),
  `check_axioms.py` (`cfa0659e…`), `check_deps.py` (`8aa38257…`), `test_verify_cases.sh`
  (`1340bcdd…`) and `offline_clean_rebuild.sh` (`9e9badde…`, the version of 8 December 2026);
  in `reviewed2/logs/`, the logs of the runs made with that version, which it also read.
- `reviewed3/`: the files it reviewed in the third round: `verify.sh` (`57dc5e1b…`),
  `check_axioms.py` (`dfff7497…`), `check_deps.py` (`79b87a56…`), `test_verify_cases.sh`
  (`86e9b0f0…`) and `offline_clean_rebuild.sh` (`271a669a…`); in `reviewed3/logs/`, the logs of
  the runs made with that version, which it also read.
- `reviewed4/`: the files it reviewed in the fourth round: `verify.sh` (`9de8dc15…`),
  `check_axioms.py` (`6501ecbc…`), `test_verify_cases.sh` (`3d070d15…`) and `scan_forbidden.py`
  (`423f8fc2…`, in which one sentence of the description had changed); `check_deps.py` and
  `offline_clean_rebuild.sh` as in `reviewed3/`. In `reviewed4/logs/`, the logs of the runs made
  with that version, which it also read.
- `reviewed5/`: the version of `verify.sh` that it read in the fifth round (`430d24c7…`). The
  other programs it read then are `offline_clean_rebuild.sh` as in `reviewed3/` and the four
  other programs as published in `lean/tools/`. In `reviewed5/logs/`, the logs of the runs made
  with that version, which it also read.

The drafts of the documentation that it read are not published.

What was done about each finding is listed in `../../audit.html`, section 6. In the reports, local
paths and references to local files were replaced by descriptions and a short header was added;
from `REREAD.md` on, the report's title was also made a second-level heading, and in `ROUND3.md`
and `ROUND4.md` the names of placeholders of the drafts were written as [placeholder NAME], and in
`ROUND6.md` and `ROUND7.md` the two at signs that mark the placeholders as [two at signs]. Nothing
else was edited.
