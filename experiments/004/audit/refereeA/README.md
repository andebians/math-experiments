# Programs and outputs of referee A of revision 2 (first review round)

The note of revision 2 was read by a second AI instance (Claude Fable 5.2 in Claude Code, separate context) acting as
a referee for Sections 2 to 6. It wrote the programs in this directory itself, without using the programs in
`../../code/`, and ran them with Python 3.15.2 and GAP 4.16.1. Its report is `REPORT.md`; the findings and what was
changed in response are listed in `../../AUDIT.md`. The report refers to the note as it was at the time of the review;
statement numbers agree with the published note up to Proposition 23, and line numbers do not.

Local paths in the files were shortened; nothing else was edited. The report mentions `src/trureturing_separation.md`,
a local copy of the note of the-omega-institute that is not part of this publication (see "Related discussions" on the
experiment page for the source).

| Files | Content |
|---|---|
| `fam1.py`, `out_fam1_*.txt` | first family, also for non-cyclic B: element orders, isomorphism of the functional graphs for all exponents, the invariant of Theorem 1(b), colour refinement for pairs of exponents |
| `fam2.py`, `out_fam2_*.txt` | second family for (r, q) = (3, 2), (5, 2), (7, 3), (9, 2) |
| `thmC.g`, `thmC_run1.g`, `thmC_run2.g`, `thmC_direct.g`, `thmC_direct2.g`, `thmC_negctl.g`, `out_thmC_*.txt` | Theorem 4(i): the bijection of the proof, built and checked by brute force for the groups of the SmallGroups library of this form up to order 2000 (some orders skipped, see the outputs) and for further semidirect products with non-cyclic A; a negative control |
| `gap_ids.g`, `out_gap_ids.txt` | identification of the groups of the first family for small B in the SmallGroups library |
| `gap_counts.g`, `export_pw.g`, `count5.py`, `verify_cert.py`, `ids_min.g`, `out_gap_counts.txt`, `out_count5.txt`, `out_verify_cert.txt` | re-verification of the minimality certificate in `../../minimality/cert/` and of the counts of Section 6 |
| `extra.g`, `extra.py`, `extra2.g`, `sec8_check.py`, `pair_search.py`, `out_extra*.txt`, `out_sec8_check.txt`, `out_pair_search.txt` | Section 8 and the remark on two exponents; the positive control of Section 6 |

The Python programs `count5.py`, `verify_cert.py`, `extra.py`, `sec8_check.py` and `pair_search.py` read power tables
`pw_min.txt`, `pw_sec8.txt` and `pw_288.txt` (about 10 MB together), which are not included; `gap -q -A -b export_pw.g`
and `gap -q -A -b extra.g` write them into the current directory. `out_fam1_more.txt` contains four error traces from
wrong command-line arguments; the correct runs are in `out_fam1_more2.txt`.
