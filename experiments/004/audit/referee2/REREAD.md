> The second-round referee's answer after reading the corrections, as delivered on 9 December 2026, with local
> paths shortened. `stage_as_read` is the package it had refereed, `stage` the corrected package it read; the
> further corrections it asked for are listed in `../../AUDIT.md`, section 3.

RE-READ OF THE CORRECTIONS (second-round referee, 9 December 2026)

Most corrections are right. Four things need fixing before publication: the new placeholder in AUDIT.md, one wrong claim in index.html about what I checked, the verify.sh caveat (exit status 0 also when leanchecker fails), and a few overstatements about the fresh-checkout run and my GAP checks. None of the changes introduces a mathematical error.

What I did:
- Read corrections.diff in full.
- `diff -rq stage_as_read stage`: only the announced files differ. In note.tex only lines 18, 109, 347, 459, 539, 630 and 650 changed. Among the programs only code/family_a_b.py changed.
- In stage, `shasum -c SHA256SUMS`: all 247 entries OK, and no file is unlisted.
- All 222 local links in index.html resolve.
- The pdftotext of the new note.pdf contains every corrected sentence.
- Re-ran the corrected code/family_a_b.py for B = 3, 5, 7, 9, 3 3, 15 (0.6 s). The output is byte-identical to logs/family_a_b.log. It is saved as audit/referee2/rerun_family_a_b.txt.
- Compared audit/referee2/ with my work files. The only differences are shortened paths in burnside.py, gap_iso_test.py and test_elab.py, and a header added to REPORT.md.
- To check AUDIT section 4, read: lean/verify.sh, Family.lean, Defs.lean, NotRelTwo.lean, code/two_exponents.py, code/verify_cert.g, code/invariant.g, the headers of code/family_a.py and code/explicit_bijections.py, and referee A's thmC_direct*.g.
- I modified nothing outside audit/referee2/, apart from temporary files in the session scratchpad.

1. MINOR-1 TO MINOR-5 AND THE SECTION 9 REMARK
- MINOR-1: correct. `Grp.pow_four_mul` exists (lean/PowerMaps/Family.lean:210, x^(4m) = 1), and `Grp.zpow_eq_pow` uses it (line 232).
- MINOR-2: correct. code/family_a_ids.g exists.
- MINOR-3: correct. The new wording matches referee A's thmC_direct.g, which takes representatives of the conjugacy classes of Aut(A) with order dividing b. It also matches referee A's report: 49 valid jobs and 292 bijections, with the jobs where b is not prime to |A| not counted, hence the gcd condition.
  - Optional: L459 still begins "The referee of this revision". Revision 2 now has two referees, so write "Referee A of this revision".
- MINOR-4: correct. The program, the log, L109, the NOTES row, the README and index.html agree.
- MINOR-5: (b) and (c) are correct, and (d) needs nothing. (a) is not finished: AUDIT.md line 116 holds a new placeholder, "REREAD_RESULT".
  - Fix: replace it with the result of this re-read (a draft is at the end), then regenerate SHA256SUMS, since the hash of AUDIT.md changes.
- Section 9 remark: correct, at L630 and in index.html.

2. CODE/FAMILY_A_B.PY: correct
- The change is right: u2 = 3·exp B, and the assert is dropped.
- The docstring is right. Both groups have exponent 4·exp B, which the program verifies. k·exp B is congruent to exp B (k ≡ 1 mod 4) or to 3·exp B (k ≡ 3 mod 4) modulo 4·exp B, negative k included.
- r is counted over all elements.
- The regenerated log is reproduced exactly. It differs from the old log only by the lines for u = 15 (Z/5) and u = 27 (Z/9).

3. AUDIT.MD
Section 3 is faithful to my report (tasks, inputs, result, the MINOR table, the remarks), with three exceptions:
- (a) The placeholder above.
- (b) "compared the copied definitions with the upstream file": I compared them with the local copy src/formal-papers/Defs.lean.
  - Fix: "with a local copy of the upstream file". Section 5 already says that the comparison with the current upstream file was run separately.
- (c) The "Not checked in the second round" list leaves out items from my report.
  - Fix: add Theorem 1(c), Lemma 8 and Proposition 6 (read, not re-verified in depth; Proposition 6 is used in Proposition 23(ii)), the content of Questions 22 and 25, agroup_search.py, and that I did not compile the LaTeX.
  - Theorem 1(c) matters most, because the paragraph before says I re-derived Theorem 1(a) and (b).

Section 4: the mathematics is correct. Specifically:
- The three cases cover Z. Lemma 10 holds for all n in Z. The counts (8,4,0,0) and the n(b;z) table are as in the note.
- Exponent 12 means that t = 0..11 covers every integer t.
- verify_cert.g checks Exponent = 12 for both groups, bijectivity, and f(x^t) = f(x)^t on all 288 elements for t = 0..11.
- family_a.py uses exact canonical forms.
- Rel₅ quantifies over t : ℤ.
- In the proof of Statement 2: 84, 12, |S| = 2, and 20 against 8 are all right, and Lemma 7(i) needs nothing beyond bijectivity.
- two_exponents.py really refines jointly on the disjoint union, with shared colour names, images and preimage multisets, and its log lists (2,3) for the pair of order 288.
- Φ in invariant.g is preserved by every bijection compatible with all powers (orders, r and s are defined by powers). The values are 24 and 0.
- not_rel₂ goes through Psi: commutation between elements of order dividing 4 and elements of order dividing m = 3.
- My numbers are quoted correctly: 52 colours after 7 rounds; −36 ≤ t ≤ 36; u = 3, 9, −3 in GAP.

Problems in section 4:
- (d) The intro says "the computations below were repeated from a fresh checkout". Item (v) of both lists (my programs) was not part of that run.
  - Fix: "computations (i) to (iv) below".
- (e) Statement 1, item (v): "the isomorphisms re-verified with GAP's own multiplication" holds only for the twelve isomorphisms between the library groups (lib_bij.g, verify_lib_bij.g). Those for the groups built from Section 3 were verified in Python.
  - Fix: "the twelve isomorphisms between the library groups were re-verified with GAP's own multiplication".
- (f) Optional: Statement 2, items (iii) and (iv), exclude only bijections that commute with all power maps (Φ needs orders; Rel₂ and Psi.of_rel₂ use all integer powers). So they support only the first half of Statement 2.
  - Fix: add one clause saying the two-exponent half rests on the proof and on (i), (ii) and (v).

Section 5: the parenthetical about verify.sh is incomplete.
- verify.sh runs `set -eu` and then `lake env leanchecker $MODULES && echo "leanchecker: OK"`. A failing command inside an && list does not stop the script.
- I tested this construction with /bin/sh: with a failing first command it still prints "== done: all checks passed ==" and exits 0.
- So the exit status is 0 also when leanchecker reports an error, not only when it is missing. The stated criterion (the line "leanchecker: OK") is still correct.
- Fix: "also exits with status 0, and prints the final line, if leanchecker is missing or fails". Make the same change in the README (Reproduce), the NOTES table row and index.html (To reproduce).
- The rest of section 5 agrees with lean/logs/verify_fresh_checkout_2026-12-09.log: "leanchecker: OK", "mismatches: 0", and the upstream comparison skipped there.

Sections 6 and 7:
- The fresh checkout ran only `family_a_b.py 3` and `3 3`, but NOTES lists 3, 5, 7, 9, 3 3 and 15. Neither the log's "Not run again" list nor section 6 ("apart from the long searches listed at the end of the log") mentions 5, 7, 9 and 15.
- Section 7 also leaves out the larger ranges of elab_iso_check.py, which the log does list.
- Fix: add "family_a_b.py 5, 7, 9, 15" to the not-run list in the log and in section 7, or state that the referee's re-read reproduced the whole regenerated log. Add elab_iso_check.py to section 7.
- The statement that no other program, certificate or Lean source changed agrees with my diff.

4. README.MD, NOTES.MD, INDEX.HTML, NOTE.TEX L18/L650, AUDIT/REFEREE2/README.MD
- README.md: correct except for:
  - the verify.sh parenthetical (fix in section 3 above);
  - "a run of the reproduction commands from a fresh checkout": make it "of the reproduction commands except the long searches".
  - Optional: "five imprecise descriptions of checks" is loose, since MINOR-2 is a wrong path and MINOR-5 includes a placeholder and the input diff. Better: "five minor points: imprecise or out-of-date descriptions of checks, a wrong file path and unfinished package texts". The same applies in NOTES item 13 and the index.html Review item.
- NOTES.md: item 13 is correct, including the account of u = 15 and u = 27, except "The reproduction commands were also run from a fresh checkout ...; every output agreed". Qualify it with "apart from the long searches listed in the log". The provenance line and the family_a_ids.g and family_a_b.py rows are correct (checked against logs/family_a_ids.log). The verify.sh row needs the fix above.
- index.html:
  - Statement 1 item: one wrong claim about my checks. It says "For other non-cyclic B there are only the runs of the referees (audit/refereeA/, audit/referee2/)". My only non-cyclic B was C3 × C3, which is not "other"; referee A ran 3 9, 3 3 3 and 5 5.
    - Fix: "only the runs of referee A (audit/refereeA/)". The rest of the item is correct.
  - Statement 3 item and Section 9 item: correct.
  - Review item: correct apart from the fresh-checkout sentence (qualify it as above) and the optional wording of "five ...".
  - Models and Revision history: correct.
  - To reproduce: needs the verify.sh fix.
  - The file list matches the referee2 directory (38 files).
- note.tex L18 and L650: correct, and consistent with index.html (Models) and the NOTES provenance. The PDF matches.
- audit/referee2/README.md: the file table and the inputs I had are described correctly. Fixes:
  - (i) "differs from it only by the corrections listed in AUDIT section 3": lines 18 and 650 (footnote and provenance) also changed. Add them.
  - (ii) "nothing else was edited": REPORT.md also received a three-line header. Say so.
  - (iii) note_stage.txt (pdftotext of note.pdf, named in REPORT.md) is not included but is missing from the list of omitted files. Add it.
  - (iv) Optional: "the same checks" in the export_lib/check_lib row could name them: table and powers, (S1) for t = 0..11, the invariant of Theorem 1(b) (in GAP for u = 3, 9, −3), colour refinement, Φ.
  - (v) Disclosure: "not read by this referee" is accurate as to content. To be exact, in the first round I listed review/round2_aborted/ and ran cmp on its note_new.tex and note_new.pdf against stage/note.tex and stage/note.pdf; the .tex files first differ at line 628. I opened none of its files and used nothing from it. If you want the README exact: "its files were not opened by this referee".
  - Also, "of the package's programs it only re-ran elab_orbits.py" is true of the report. In this re-read I also re-ran code/family_a_b.py; mention that in REREAD_RESULT.

5. ERRORS, WRONG CLAIMS, OVERSTATEMENTS INTRODUCED
- Mathematical errors: none. All seven changed lines of note.tex are correct.
- Wrong claim about what was checked: index.html, Statement 1 (audit/referee2/ cited for other non-cyclic B).
- Overstatements:
  - AUDIT section 4 intro: the fresh checkout does not cover item (v).
  - AUDIT section 4, Statement 1 (v): the scope of the GAP re-verification.
  - NOTES item 13, the index.html Review item and the README: "the reproduction commands" were not all run.
- Understated weakness: verify.sh also exits 0 when leanchecker fails.
- Incomplete: the AUDIT not-checked list, the fresh-checkout not-run list, and points (i) to (iii) for audit/referee2/README.md.
- Unfinished: REREAD_RESULT.

Suggested text for REREAD_RESULT (adapt to what you change): "The same referee instance read the corrections again on 9 December 2026. MINOR-1 to MINOR-5 and the remark on Section 9 are resolved. It re-ran the corrected code/family_a_b.py for all six B, and the output is identical to logs/family_a_b.log. It checked this file, README.md, NOTES.md, the experiment page and audit/referee2/README.md against its report and its files, and asked for further precisions, which were made before publication: [list]."