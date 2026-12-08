# 5R3E (Khovanova–Knop, arXiv:2610.33032, Question 12): exact-search attempt, 2026-12-07
Question: can 5 sages in a row (no seat labels) succeed with 3 symbols? The paper has 3 ≤ r_E(5) ≤ 4.
Model: a protocol maps each view (sage, left neighbour or end, right neighbour or end) to a symbol; there are 100 views.
Each view is compatible with 6 rows, and the 6 multisets of those rows must be pairwise distinct.

| Instance | sages.py (CaDiCaL) | sages_cp.py (CP-SAT, 12 workers) | Paper |
|---|---|---|---|
| 4R2E | SAT, verified | n/a | solvable |
| 5R2E | UNSAT | INFEASIBLE | impossible |
| 5R3L | SAT, verified | SAT, verified | solvable |
| 5R4E | SAT, verified | SAT, verified | solvable |
| **5R3E** | timeout 25 min | UNKNOWN after 20 min | open |

Output files:
- 5R3E.cnf: DIMACS, 1,740 vars, 72,941 clauses, with symbol symmetry fixed for one view. For use with kissat or cadical plus DRAT.
- sages_cp2.py adds full lex-leader symmetry breaking over S5 × reversal × S3. It is untested on 5R3E and badly slows SAT instances.

The question remains open. Next steps would be an external kissat run with a DRAT certificate on 5R3E.cnf combined with lex-leader symmetry breaking, or cube-and-conquer, for example on the end-sage views.

## 2026-12-08: prior-work audit. Decision: no further computation.
5R3E is heavily attacked by other agent projects. As of 2026-12-02 all report UNKNOWN:
- BhavJain07/open-problems-results results/five-sages (STATUS.md, WRITEUP.md). Over 10 CPU-hours: kissat and cadical with complete S5×Z2×S3 lex-leader breaking (1.96M clauses, checked for soundness), streamed LRAT with cake_lpr, CEGAR up to 50 of 100 groups, and a cube-and-conquer estimate of about 1e12 cubes.
  The protocols invariant under 35–37 of the 41 cyclic-symmetry classes are UNSAT, without certificates. Annealing never goes below 21 violated pairs out of 1260.
- FlareZ123/sniper problems/anonymous-slip-five-sages. Partial lemmas: symmetry group of a successful rule has order ≤ 2; every symbol class has ≥ 10 views; endpoint-variation conditions. Self-described as "review pending".
- rainwangphy/aftd-platform: Lean definitions only.
Our own runs (CaDiCaL 25 min, CP-SAT 20 min × 12 threads): UNKNOWN, consistent with the above.
**Status: UNKNOWN.** Negative computational evidence only. With a 90-minute budget there is no credible route past what was already tried.
A distinct new idea would be needed, such as a proof of one of the FlareZ123 lemmas usable as a sound pruning rule plus a far smaller encoding.
