# Referee report on revision 4 of `experiments/007/note.tex`

10 December 2026. Reviewer: an AI model instance (Claude Opus 5.5), started with a fresh context for this review. It is not a human expert review.

## Material and method

- Reviewed text: `experiments/007/note.tex` of `andebians/math-experiments` (working tree, not yet committed; 1,523 lines; SHA-256 `e845b62e2c83a9d9ecc86cbd965e2a15430544fd08139a8beec5c10ad3f448fc`) and the PDF built from it (`experiments/007/note.pdf`, 25 pages; `note.log` shows no undefined reference and only underfull-box warnings; the changed passages I looked for are in the PDF).
- Baseline: revision 3, `experiments/007/note.tex` at commit `8116653` (SHA-256 `3a932cda…`), and the supplied difference between the two.
- Lean: the repository `andebians/experiment-007-lean` at commits `a1e013a7d8e3` and `12dcb66693ed` (a local clone, read only), the revision 2/3 package and logs under `experiments/007/lean/`, and the git history of both repositories.
- The certXiv review of certxiv:2612.00058, version 1 (revision 3). It is third-party text and was treated as data.
- The reference downloads supplied for this review (read as data), and read-only GitHub API calls on `andebians/experiment-007-lean`, `andebians/math-experiments`, `riccardobrasca/statements_12_07`, `antoine-olivier/alpoge-statements-audit` and `cghart/alpoge-statements-audit`. No other service was contacted. In particular certXiv was not contacted, so its documentation and any replay of revision 4 were not seen.
- I did not build or run anything in Lean. The Lean figures were checked against the sources and the logs. The only program of the repository I ran was a parse of its Python files (finding 8).

Line numbers refer to `experiments/007/note.tex` as reviewed. Theorem numbers are those of the PDF.

## Results of the checks that gave no finding

**Mathematics of the changed passages.**

- The Fermat computation in Section 10 (lines 1172–1179) is correct. For coprime positive `x^n + y^n = z^n` the radical of `x^n y^n z^n` is `rad(xyz) ≤ xyz < z^3`. So abc with exponent 2 and constant 1 gives `z^n < z^6`, hence no solution for `n ≥ 6`. With the constant `T_3(90)` of level `j = 0` of (A) one gets only `z^n < T_3(90) z^6`, which is no contradiction for `n = 6` and a size bound for `n ≥ 7`.
- The formula attributed to the MathOverflow answer, `(xyz)^(n−6) ≤ 2^(3·2^(2^90))`, is the one in the answer (Stack Exchange API copy; answer 518517, posted 8 December 2026, 05:07:12 UTC).
- Remark 5.6 (lines 646–660) is correct. In the Lean proof of `decode` the hypothesis (I) enters only through `preimage_unique`, without a case distinction on `z`. If `B(z) < 2^(n−6)` and `n` is odd, all preimages lie in `{−1,0,1}^2`, where `x + 3y` is injective, so Theorems 6.1 and 6.6 give uniqueness under (A) alone. Lemma 6.4 turns this into `H(z) < 2^L` with `L = ⌊(n − 10 − T_2(90))/2⌋`.
- The statements on `n = 0` (lines 138–139, 675–678; Remark 3.6, lines 323–335) are correct with `0^0 = 1`. The map is constant 4, and for `n ≥ 1` the image contains every `n`-th power.
- The decidability statements are correct as conditional statements. Their wording is discussed in findings 3, 4 and 9.
- The claim "about (n/4)·log₂ n binary digits" in Results item 3 (lines 129–130) follows from `2(9 T_3(90) H^2)^(2/(n−6)) ≤ n` for `n ≥ T_6(421)`.

**No weakening.**

- All 20 theorem, proposition, corollary and lemma environments and their 20 proofs are identical to revision 3 up to white space. Among the remarks, only Remarks 5.6 and 5.7 changed, besides the prose.
- The Lean proof files differ from those of `37ec772633a6` only in their imports, their `open` lines, the names and types of the hypotheses (`Decode007.HypA`, `Decode007.HypI`) and their header comments.
- I compared the 67 restated theorems of `experiment-007-lean/DecodeUpstream/Bridge.lean` with the revision-3 signatures; their statements are textually identical.
- The comparison log of the run reports "84 comparisons, all identical".

**Lean figures confirmed.**

- `Decode/Hypotheses.lean` has 77 lines. The five proof files have 1,583 lines and 67 theorems (14 + 25 + 4 + 11 + 13).
- In the run, 61 theorems show the three standard axioms and 6 show a subset (`one_le_tower3`, `one_le_tower_succ`, `prodA`, `prodB`, `prod_dvd_pow`, `tower_succ'`).
- The bridge has 79 theorems (67 restated and 12 lemmas of Part 1): 70 show all three axioms and 9 a subset.
- `leanchecker` ran on the seven modules named at lines 998–1002 and printed `leanchecker: OK`.
- The mirror's commit and the blob identifiers of the two announced files match `lake-manifest.json`.
- The run lasted from 00:42:05 to 00:44:59 UTC, with exit status 0 and 8,690 cache files.
- `test_verify_cases_2026-12-10.log` reports five runs as expected. `test_checkers_2026-12-10.log` reports 15 of 15 cases as expected. `python_sandbox_2026-12-10.log` records Python 3.15.2 and two passed checks.
- `code/*.py` and `expected/*_output.txt` of the repository are byte-identical to `experiments/007/code/*.py` and `experiments/007/logs/*_output.txt`. Those files were recorded in revision 2 (commit `18ceec1`) and, for `check_uniqueness`, in revision 3 (commit `8116653`).
- Commits `a1e013a` (00:31:53 UTC) and `12dcb66` (00:53:27 UTC) are on `main` of the public repository. `12dcb66` changes no Lean file.

**Timeline confirmed** (Section 8, "Earlier runs", lines 1013–1053).

- The run of 23:46–23:49 with 65 theorems is recorded in `experiments/007/NOTES.md`. So is the rejection of two altered axiom reports in revision 2; neither has a log.
- The clean rebuild of 00:34:10–00:36:07 was made with `tools/offline_clean_rebuild.sh`, as described.
- Revision 2 was published at 00:51:30 UTC.
- The two fresh-clone runs of 06:22–06:30 used a `verify.sh` identical to that of revision 2. The commit between revision 2 and these runs touched only experiment 003.
- The technical correction ran from 21:58:20 to 22:00:48. Its tests were made at 22:00 (previous script) and 22:05 (corrected script), and it was published at 22:10:33 UTC in `0fa68d6`.

**References confirmed.**

- [ann]: the archive has 69,913 bytes and the stated SHA-256. Branch `main` of the mirror is at `cf33598…`, last pushed on 8 December 2026 at 00:58:03 UTC. The mirror has no issue and no pull request in any state (GitHub API, today).
- [rub]: the PDF has the stated SHA-256. Its pages 1, 2, 21 and 24 contain the statements used, and page 29 the archive size and the checksum prefix.
- [cor]: Proposition 8, its side conditions and Remarque 10 (with the attribution to Zagier) match the scanned copy.
- [poo]: Remark 1.3 states a sufficient condition, and Remark 1.7 reads Cornelissen's remark as a four-term abc case.
- [hir]: the claim matches the abstract.
- [gt]: Crossref and OpenAlex have no DOI. The cover of the issue gives vol. 49, no. 10, p. 1224. The publisher's server returned a bot check (HTTP status 403).
- [ao]: commit `b97ae5f` exists, and the repository has 20 Lean files at that commit. Among them only `lean/Mutant_FueterPolya.lean` contains the polynomial. The cited lines of `audit/AUDIT_41_REPORT.md` say what the note says. The example `−58944` is correct.
- [cgh]: commit `56cbe4c` exists, and the repository has 77 Lean files at that commit. The theorem `fueterPolyaExplicit_of_effectiveSubspace` is at line 1513 of `Reductions/Diophantine/SubspaceToFueterPolya.lean`. The README and that file match the GitHub API copies.
- Crossref data for [cor], [elk], [fal], [hir] and [poo] match the bibliography.

## Findings

Severities: **error** (false or unsupported claim, or mathematical mistake), **imprecision**, **nit**. There is no mathematical mistake.

### 1. Error: the source scan is described as covering the metaprogram commands

- *Location.* Section 8, "Checks that were made", item "Source scan", lines 969–972.
- *Claim.* None of the listed words "and twelve others, among them the commands that define or run metaprograms", occurs in the sources.
- *Evidence.* `experiment-007-lean/tools/scan_forbidden.py` lists 20 tokens.
  - The list includes `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `run_cmd` and `initialize`.
  - It does not include `run_meta`, `run_elab` or `#eval`, which also run metaprograms.
  - The repository's own `experiment-007-lean/tools/test_verify_cases.sh` adds declarations with `run_meta`, "a metaprogram that the source scan does not recognise" (cases 2 and 4). The note itself reports those tests at lines 1006–1009.
  - So the sentence is false as a description of the list.
  - The consequence is limited. The axiom check and the kernel replay remain the authoritative checks, as the docstring of `scan_forbidden.py` says. The logged tests show that declarations added by `run_meta` are caught by the build-output check (`sorry`) and by `leanchecker` (ill-typed).
- *Fix.* Write "…and twelve others, among them several commands that define or run metaprograms (`elab`, `macro`, `syntax`, `run_cmd`, `initialize`, …)". Add that not all such commands are covered (for example `run_meta`), that the scan is a first filter, and that the test of `verify.sh` shows such additions caught by later checks.

### 2. Imprecision: the description of the "84 comparisons" covers 76 of them

- *Location.* Section 8, item "Axioms of the bridge, and comparison with revision 2", lines 990–997.
- *Evidence.* In `experiment-007-lean/tools/compare_rev3.py`, the note's description covers 31 + 7 + 31 + 7 = 76 comparisons:
  - the 31 main statements of the bridge;
  - the 7 announced definitions;
  - the 31 main statements of `Decode` after renaming;
  - the 7 copied definitions after renaming.
- The remaining 8 are:
  - the four definitions `Abc2`, `AbcPow`, `searchBound` and `searchBound4` of `Decode`, compared after renaming;
  - four checks that the two placeholders `statement` show `sorryAx`, once in the revision-2 report and once in the bridge report.
- The log line is "comparison with revision 2: 84 comparisons, all identical".
- *Fix.* Mention the four definitions and the four `sorryAx` checks, or say "76 comparisons of statements and definitions, and 8 further checks". Name the file actually compared, `reference/axioms_rev2_2026-12-09.log` of [art]. I checked with `cmp` that it is a byte-identical copy of `experiments/007/lean/logs/axioms_rev2_2026-12-09.log`.

### 3. Imprecision: (A) is attached to computability and termination instead of correctness

- *Location.* Abstract, line 75; Section 1, "Caveats", lines 171–172; Section 11, lines 1269–1270.
- *Claim.*
  - "Under (A) the box has computable bounds."
  - "Under (A) the box gives an exhaustive search that terminates."
  - "Under (A) the box … has bounds computable from z."
- *Evidence.*
  - `B(z)` and `B_4(z)` are explicit natural numbers computable from `z` without any hypothesis (lines 582–586; `searchBound` and `searchBound4` are plain definitions).
  - Enumerating a finite box with an exact rational test always terminates.
  - What (A) gives is that the answer is *correct*: under (A) every preimage lies in the box (Theorems 5.2(a) and 5.3).
  - Remark 5.7 (lines 667–669) words this correctly: "they give, under (A), an exhaustive search that decides…".
- *Fix.* For example, in the abstract: "The box has bounds computable from z, so an exhaustive search terminates; under (A) it decides in principle whether z is a value and finds its preimages." Change the caveats and Section 11 in the same way.

### 4. Imprecision: the abstract states the box and decision results without the range `n ≥ 4`

- *Location.* Abstract, lines 65–67 and 75–76.
- *Claim.* "z is a value of the polynomial if and only if an explicit finite box of integer triples contains a preimage", and "an exhaustive search decides in principle whether z is a value".
- *Evidence.*
  - Theorem 5.2 needs `n ≥ 7` and Theorem 5.3 needs `n ≥ 4` (Results item 2, line 121: "Let n ≥ 4"). For `n ≤ 3` nothing of the kind is proved.
  - For `n = 1` and `n = 2` every value has infinitely many preimages. For `n = 3` the question is about rational points on curves of genus 1.
  - The abstract gives the ranges of the height bounds in the preceding sentence, but not the ranges of these two statements.
  - The certXiv review asked for such boundary conditions to be stated.
- *Fix.* Write "for n ≥ 4, z is a value … if and only if …" and "decides in principle, for n ≥ 4, whether …".

### 5. Imprecision: the note does not say that a certXiv replay leaves out the bridge

- *Location.* Section 8, "Formalised", lines 909–915, and "Checks that were not made", lines 1055–1061.
- *Evidence.*
  - The default target is `Decode` (`defaultTargets` in `experiment-007-lean/lakefile.toml`), and `certxiv.json` declares only the two Python checks.
  - The repository's README says that "the bridge `DecodeUpstream` is not part of that replay; `verify.sh` builds and checks it".
  - So a replay by certXiv checks the theorems only with the copied hypotheses `HypA` and `HypI`. Only `verify.sh` (steps 7–9) checks that these copies equal the announced statements, and checks the restated theorems.
  - The note explains why the default target was changed, but not this consequence.
- *Fix.* Add one sentence, for example: "A replay by certXiv builds only the default library `Decode`, in which (A) and (I) are the copies `HypA` and `HypI`; their equality with the announced statements and the restated theorems are checked by `verify.sh`, not by that replay."

### 6. Imprecision: the bridge statements are not entirely "with the announced `tower` and `naturalRadical`"

- *Location.* Section 8, "Formalised", lines 903–907.
- *Evidence.*
  - In revision 4 the definitions `Decode007.Abc2`, `AbcPow`, `searchBound` and `searchBound4` are written with the copies `Decode007.Hyp.tower` and `naturalRadical` (`Decode/Height.lean:28`, `Decode/Sharp.lean:25`, `Decode/Decoding.lean:104` and `:190`).
  - The restated theorems in `DecodeUpstream/Bridge.lean` use these constants, and the header of `Bridge.lean` (lines 16–17) says so. Part 1 gives their announced forms (`abc2_iff`, `abcPow_iff`, `searchBound_eq`, `searchBound4_eq`).
  - As printed by Lean, the statements are equal to those of revision 3. But constants with the same names now have different bodies, so the restated theorems are provably equivalent to the revision-3 propositions, not literally the same terms.
- *Fix.* For example: "…with the announced statements as hypotheses; the definitions `Abc2`, `AbcPow`, `searchBound` and `searchBound4` that occur in them are written with the copies, and Part 1 proves that they equal their announced forms. As printed by Lean, the statements are those of revision 3."

### 7. Imprecision (before publication): `lean/` is not yet a copy of the repository, and some `lean/` paths will change meaning

- *Location.*
  - Section 2, "Source", lines 218–219.
  - Section 8, lines 884–885, the caption of Table 1 (lines 953–956), lines 965–967 and line 995.
  - The historical uses of `lean/verify.sh` at lines 1027, 1031, 1038, 1041, 1397, 1427 and 1444.
- *Evidence.*
  - In the reviewed working tree, `experiments/007/lean/` is still the revision-3 package. It has no `README.md`, `certxiv.json`, `DecodeUpstream/`, `Decode/Hypotheses.lean`, `logs/README.md` or `logs/run_2026-12-10/`, and it still has `tools/offline_clean_rebuild.sh`.
  - The draft `experiments/007/index.html` plans the copy and keeps the logs of revisions 2 and 3 in `lean/logs/`. After publication `lean/` will therefore be the repository *plus* older logs, not exactly "a copy of it".
  - After the copy, `lean/verify.sh` names the revision-4 script. The historical sentences, however, mean the scripts of revision 2 (`18ceec1`) and of the technical correction (`0fa68d6`). The commits named nearby make this recoverable, but not obvious.
- *Fix.*
  - Make the copy before publishing, and check every `lean/` path of the note against the published tree.
  - At lines 884–885, write "holds a copy of it, together with the logs of revisions 2 and 3".
  - In the history, write "the script `verify.sh` of revision 2 (`lean/verify.sh` at commit `18ceec1…`)", and likewise for the corrected script.
  - See also finding 2 for line 995.

### 8. Imprecision: the Python 3.12 statements are not documented

- *Location.* Section 8, "Checks that were not made", lines 1058–1060.
- *Claim.* "…not with the Python 3.12 of the replay of certXiv; their syntax was checked against the grammar of Python 3.12 with the parser of Python, and they use only its standard library."
- *Evidence.*
  - No supplied log records the grammar check.
  - The version 3.12 appears in `experiment-007-lean/logs/README.md` (§2) and `experiments/007/NOTES.md` (§10, item 2) as taken from certXiv's documentation. The note does not cite that documentation, and I could not consult it.
  - I reproduced the grammar check. Under Python 3.15.2, `ast.parse(..., feature_version=(3, 12))` accepts `verify_generated.py`, `verify_numerics.py`, `code/*.py`, `tools/gen_audit.py` and `tools/gen_bridge.py` (the last two are run by `verify_generated.py`).
  - Python's documentation calls `feature_version` a best-effort check, and it does not test the library.
  - The modules imported (`os`, `sys`, `re`, `io`, `json`, `time`, `hashlib`, `runpy`, `contextlib`, `subprocess`, `fractions`, `math`, `itertools`, `collections`) all exist in 3.12.
- *Fix.* Cite the certXiv documentation for the version (with the date it was read). Record the grammar check, with its command and output, in `logs/`. Call it a best-effort syntax check.

### 9. Nit: "at any size of interest"

- *Location.* Abstract line 77; Section 1, lines 109 and 172.
- *Evidence.* `B(z) ≥ 9·T_3(90)` for every `z` (Remark 5.7, line 665), so the search is infeasible for every input, including `z = 0`. "At any size of interest" suggests that small inputs might be feasible.
- *Fix.* "cannot be carried out for any z".

### 10. Nit: the paragraph on the tests after the run

- *Location.* Section 8, lines 1004–1011.
- *Evidence.*
  - (a) "Afterwards, in the same clone: the two Python checks … passed in a copy …". According to `experiment-007-lean/logs/README.md` §2, the Python checks ran in a `git archive` copy of the commit; the two other tests ran in the clone.
  - (b) "each accepts the outputs of the run and rejects each of 10 altered copies" can be read as 10 altered copies per check. The log has 15 cases: 5 unaltered outputs, all accepted, and 10 altered copies in all, all rejected (4 build logs, 4 axiom reports, 2 comparisons).
- *Fix.* Write "…each accepted the unaltered output (5 cases) and rejected every altered copy made for it (10 in all)", and separate the copy used for the Python checks from the clone.

### 11. Nit: "No statement of this note changed"

- *Location.* Section 12, line 1305; Section 13, line 1451.
- *Evidence.* The same bullet lists changed statements: the range `n ≥ 1`, and Remarks 5.6 and 5.7.
- *Fix.* "No theorem, proposition, corollary or lemma, and no proof, changed". I confirmed that this holds.

### 12. Nit: [rub] "is still Draft 0.5"

- *Location.* Section 9, lines 1119–1120.
- *Evidence.*
  - The page downloaded on 10 December carries the header `Last-Modified: Wed, 09 Dec 2026 20:31:13 GMT`, which is after the readings of 9 December at 00:05 and 00:18.
  - `experiments/007/logs/reference_checks_2026-12-10.md` records this date; the note does not.
  - The label "Draft 0.5" is unchanged, and the cited statements are on the stated pages of the PDF of 10 December.
- *Fix.* "is still labelled Draft 0.5 of 7 December 2026 (the page was last modified on 9 December at 20:31 UTC); the statements used here were found again in the PDF of 10 December".

### 13. Nit: the paragraph "Revision 4" of Section 13

- *Location.* Lines 1437 and 1452.
- *Evidence.*
  - The verdict is quoted as ``major revisions''. The review's label is "Conditional — Major Revisions Needed (50–69)".
  - Line 1452 is the comment `% REVIEW-REV4-PLACEHOLDER`. `experiments/007/NOTES.md` has `REVIEW-NOTES-PLACEHOLDER` in §10, item 11.
- *Fix.* Quote the label exactly or drop the quotation marks. Replace both placeholders before publication. The comment is invisible in the PDF, but it is published with the `.tex`.

### 14. Nit: what was seen of [hir]

- *Location.* Section 10, line 1238, against Section 11, line 1282 (and line 1207).
- *Evidence.* Line 1238 says "only the abstract and the list of references were seen"; line 1282 says "only the abstract was read".
- *Fix.* Use the same wording in both places.

### 15. Nit: the files of [ao]

- *Location.* Section 9, lines 1143–1150; bibliography, lines 1470–1472.
- *Evidence.*
  - The text speaks of "its audit reports", and says "Its Lean files … state that variants of the two statements … are false".
  - The reference names one report and only `lean/Mutant_FueterPolya.lean`.
  - The variants of the abc statement are in `lean/Mutant_Abc.lean`, which is not named. They are also summarised in item 4 of `audit/AUDIT_41_REPORT.md`, which is named.
- *Fix.* Add `lean/Mutant_Abc.lean` to [ao], or cite item 4 of the report for the abc variants. Write "audit report" in the singular.

### 16. Nit (outside the note): stale references in docstrings of [art]

- *Location.* `experiment-007-lean/tools/compare_rev3.py` lines 6–7, `experiment-007-lean/verify_numerics.py` line 7 and `experiment-007-lean/tools/gen_bridge.py` line 20.
- *Evidence.*
  - They refer to `reference/README.md` and `code/README.md`, which do not exist.
  - They refer to `logs/rev2/axioms_rev2_2026-12-09.log`, but the file is `reference/axioms_rev2_2026-12-09.log`.
  - This does not affect the checks.
- *Fix.* Correct them in the next commit of the repository.

## Points of the certXiv review

1. **[gt], normalisation with constant 1 missing:** adequately answered (lines 1172–1183). The computation is correct.
2. **[gt], DOI of an unrelated article:** adequately answered. No DOI is given, and the note says none was found (line 1496). Volume, number and first page were checked against the cover. The article itself was not reread, which the note says.
3. **[poo], Remark 1.3 read as necessary:** adequately answered (lines 1202–1204). This matches the arXiv text.
4. **Logs, `verify.sh`, axiom validator and Python checks missing from the artifact; counts not readable from a run:** adequately answered by [art] (scripts, logs, `certxiv.json`, README). I confirmed the counts from the logs. Minor stale docstrings remain (finding 16).
5. **`verify.sh` could report success after skipping `leanchecker`:** adequately answered. See `0fa68d6` and step 9 of the new script; test cases 3a and 3b are logged.
6. **Runs of `verify.sh` not reconciled by date and source revision:** adequately answered (lines 1013–1053). Every time and commit agrees with the logs and the git history. What `lean/verify.sh` means after the copy remains open (finding 7).
7. **Revision history and superseded artifacts in the abstract and conclusion:** adequately answered for the abstract. Partially answered otherwise: Sections 12–13 remain long, but they are clearly marked as record.
8. **Image infinite "for every n", false for n = 0:** adequately answered (lines 138–139, 675–678). The statements are correct.
9. **Infeasibility confused with absence of an algorithm:** largely answered (lines 75–78, 107–110, 157–161, 586–588, 662–670, 1269–1273). Residual wording problems: what (A) contributes (finding 3) and "at any size of interest" (finding 9).
10. **Boundary conditions omitted (clarity dimension):** partially answered. The case `n = 0` is fixed, but the abstract's box and decision statements still lack `n ≥ 4` (finding 4).
11. **The abstract presented (I) as needed for larger inputs:** adequately answered (lines 70–72, Results item 3, Remark 5.6). This agrees with the Lean proof of `decode`.
12. **Failed replay `job-6ca3c12003a6` (sorry warnings of the announced placeholders):** addressed by the restructuring. The default target imports only Mathlib, and the fresh-clone build output of `Decode` has no `sorry` line. No certXiv replay has confirmed this yet, as the note says (lines 1060–1061). That replay will not cover the bridge (finding 5).
13. **No Python check declared:** adequately answered. `certxiv.json` declares two checks that use only the standard library, and they were run read-only without network. The caveat on the Python version is finding 8.
14. **References "unverifiable" ([ann], [ao], [cgh], [cor], [hir], [mo], [rub]):** largely answered. The note now gives commits, file names, checksums, pages, timestamps and archive copies, and I confirmed everything I could check. [hir] (abstract only) and [gt] (not reread) remain limited, as the note says. The Internet Archive copies are listed as not opened. The [ao] file list is incomplete (finding 15).
15. **Evidence is source-level plus author-reported runs, not an independent replay:** cannot be resolved within the note, and the note discloses it (lines 1055–1061). Only a replay of `a1e013a`/`12dcb66` by certXiv or a third party would change this.

Apart from the verdict label (finding 13), the note's summary of the review (lines 1436–1450) overstates none of its points.

## Not checked

- certXiv's documentation (Python version, replay rules) and any replay of revision 4.
- The Internet Archive copies.
- The statements of Section 9 that rest on the research sub-agent of 8 December (announcement, Zulip, arXiv).
- The twelve MathOverflow comments that the note says were not read.
- A Lean build or kernel replay of my own.

## Overall verdict

The mathematics is correct. No theorem, proposition, corollary, lemma or proof was weakened or changed. Wherever I could check them, the Lean figures, the dated timeline and the references agree with the logs, the git history and the sources.

The certXiv points are answered fully or largely, with three exceptions: a boundary condition in the abstract (finding 4), wording on what (A) contributes (findings 3 and 9), and the scope of a future certXiv replay (finding 5).

The one error, the description of the source scan (finding 1), concerns a defence-in-depth check, not the soundness of the theorems. It and findings 2–8 need only local changes to the text, plus the copy of the repository into `lean/` before publication. With these corrections I recommend publication. The nits are left to the authors.
