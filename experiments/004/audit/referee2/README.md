# Programs and outputs of the second-round referee of revision 2

Before publication, a further AI instance (Claude Opus 5.5 in Claude Code, with a context separate from the instances
that wrote, assembled and corrected the note) checked, on 9 December 2026: the two statements on the pair of order 288
separately (Γ_t(G) ≅ Γ_t(H) for every integer t; no bijection commutes with both x → x² and x → x³), the changes made
after the first review round, Theorem 1(b) for every odd u divisible by exp B, Proposition 24, and the sentences of
Section 9 that rest on the logs of `../../code/elab_orbits.py`. It wrote the programs in this directory itself and ran
them with Python 3.15.2 and GAP 4.16.1. Of the package's programs it re-ran only `../../code/elab_orbits.py`, in four
small ranges, and, when it read the corrections, the corrected `../../code/family_a_b.py`. Its report is `REPORT.md`,
its answer after reading the corrections is `REREAD.md`, and its answer after a final check of the further corrections
is `FINAL_CHECK.md`; the findings and what was changed in response are in `../../AUDIT.md`, section 3.

The report refers to the package as it was staged for publication before those changes; it calls that directory
`stage/`. Line numbers refer to that version of `note.tex`; the published `note.tex` has the same lines, and differs
from it only in the lines changed by the corrections listed in `../../AUDIT.md`, section 3, and in the footnote and
the provenance paragraph (lines 18 and 650), which name the models. The report also mentions `changes.diff`, the diff
of `note.tex` from the version read by referee A to revision 2, which the referee received as input and which is not
published; `review/round2_aborted/`, the files of a first attempt at this round that was stopped by a rate limit
before it reported (the referee listed that directory and compared two of its files byte by byte with the staged note,
but opened and used none of its files; not published); and files under `src/`, local copies of the TeX source of
arXiv:2609.20516, of the note of the-omega-institute and of the upstream `Defs.lean`, which are not part of this
publication (see "Related discussions" on the experiment page for the sources). `REREAD.md` calls the package it had
refereed `stage_as_read` and the corrected package `stage`; `FINAL_CHECK.md` calls the package it had re-read
`stage_as_reread` and the final package `stage`. Local paths in the files were shortened, and `REPORT.md`, `REREAD.md`
and `FINAL_CHECK.md` received a short header; nothing else was edited.

| Files | Content |
|---|---|
| `model.py`, `fg.py`, `check_model.py`, `out_check_model_3.txt`, `out_check_model_5.txt`, `out_check_model_3x3.txt` | the groups of Section 3 built from their definitions, for B = Z/3, Z/5 and C3 × C3: group axioms, Lemmas 9 and 10, the exponent, the table of r, Theorem 1(a) for all t modulo the exponent (exact canonical forms and explicit isomorphisms), the bijections of the proof, Theorem 1(b) for several u, colour refinement for pairs of exponents |
| `ident.g`, `out_ident.txt` | Theorem 1(d): the groups for B = Z/3 are SmallGroup(288,610) and SmallGroup(288,621), by two constructions |
| `export_lib.g`, `out_export_lib.txt`, `check_lib.py`, `out_check_lib.txt`, `lib_bij.g`, `verify_lib_bij.g`, `out_verify_lib_bij.txt` | the same checks on SmallGroup(288,610) and SmallGroup(288,621) from the GAP library: the multiplication table and the powers, Theorem 1(a) for t = 0, …, 11, the invariant of Theorem 1(b) (inside GAP for u = 3, 9 and −3), colour refinement, and the invariant Φ of revision 1; `lib_bij.g` holds twelve isomorphisms Γ_t(G) → Γ_t(H), t = 0, …, 11, which `verify_lib_bij.g` re-checks with GAP's own multiplication |
| `check_b_only.py`, `out_check_b_only_9.txt` | Theorem 1(b) for B = Z/9 and u = ±9, ±27 |
| `glorbits.py`, `gap_iso_test.py`, `out_gap_iso_a.txt`, `out_gap_iso_b.txt`, `out_gap_iso_c.txt` | Proposition 24 in small cases: the orbits of GL(k,2) on the multiplicity functions against the isomorphism types given by `IdGroup` |
| `test_elab.py`, `out_test_elab_a.txt`, `out_test_elab_b.txt` | Proposition 23(i) and the invariant used by `../../code/elab_orbits.py`, against brute force on the groups themselves |
| `glcycles.g`, `glcycles.txt`, `out_glcycles.txt`, `burnside.py`, `out_burnside.txt` | the numbers of orbits in `../../logs/elab_orbits_*.log` against Burnside's lemma |
| `out_rerun_elab_*.txt` | re-runs of `../../code/elab_orbits.py` in four small ranges |
| `classA_cyclic.g`, `out_classA_cyclic.txt` | Remark 16: for which of the groups named there the subgroup A is cyclic |
| `rerun_family_a_b.txt` | the corrected `../../code/family_a_b.py`, run for all six B while reading the corrections; identical to `../../logs/family_a_b.log` |

Generated files that are not included: `perm_*.g` (written by `check_model.py`, read by `ident.g`), `lib_288_610.txt`
and `lib_288_621.txt` (written by `gap -q -A -b export_lib.g`, read by `check_lib.py`), `gap_iso_*.g` (written and run
by `gap_iso_test.py`), and `note_stage.txt` (the text of the staged `note.pdf`, extracted with pdftotext). Run the
programs from this directory: `burnside.py` reads `../../logs/` and `test_elab.py` loads `../../code/elab_orbits.py`
through these relative paths. In the programs, `gap` stands for the GAP 4.16.1 executable.
