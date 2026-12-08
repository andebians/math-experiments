# TxGraffiti Conjecture 3 (i(G) ≤ μ*(G), regular G): research notes, 2026-12-07

## Status (prior art, verified independently here)
| Graph | n | μ* | i | γ | Source |
|---|---|---|---|---|---|
| Pitchford/Iwane formula graph | 50 | 15 | 16 | 16 | Zenodo 10.5281/zenodo.21852504; γ>γₑ: Afrasyab arXiv:2609.10783 |
| aiXiv 2609.03142 / Zenodo 22083656 | 48 | 15 | 16 | 15 | github ipitchford/txgraffiti-order48-successor |
| Gupta arXiv:2608.22498 App. A | 50 | 15 | 15 | 14 | not a counterexample |

Values recomputed with two independent exact methods: MILP (`ilp.py`, scipy/HiGHS) and C branch-and-bound (`dom.c`).
Exhaustive: all connected cubic n ≤ 20 and 4-regular n ≤ 14 satisfy i ≤ μ* (`txg.c`; matches Sosa's log).

## Structure (q-strata)
Cubic G with a maximal matching M (|M| = m) and an independent unmatched set U has exactly
q = (10m − 3n)/2 extra edges inside V(M). μ* ≥ 3n/10 for cubic graphs.
For n = 46 the only stratum with μ* = 14 is (46,14,1). Here G = formula graph of F plus one literal edge ab, where
F has 18 three-clauses on 14 variables, every literal occurs twice except a and b (once each).

Necessary condition for i(G) ≥ 15 (a counterexample): F ∧ (¬a ∨ ¬b) is unsatisfiable,
⇔ F ⊨ a and F ⊨ b ⇔ F[a:=0] and F[b:=0] are both unsatisfiable.
F[a:=0] is an unsatisfiable (≤3,2,2)-formula with 16 clauses, exactly one of them a 2-clause.
Not covered by Zhang–Peitl–Szeider (arXiv:2405.16149), whose (3,2,2) bound took 5–21 day SMS runs.
**Open sub-question:** the minimum size s* of an unsatisfiable (≤3,2,2)-formula with exactly one 2-clause.
If s* ≥ 17, the class (46,14,1) contains no counterexample. Trivial bound from doubling: s* ≥ 10.

## Computations (q1/)
- `surgery.py pair` on the 48-graph: 10,297 distinct cubic 46-vertex graphs; 3,165 have i ≥ 15, all have μ* ≥ 15 (no counterexample).
- `fsurg.py` (delete variable pair + 2 clause vertices from the 50-vertex formula graphs, rewire with one literal edge;
  every output is in stratum (46,14,1) with μ* = 14): Pitchford 657 + 41,400, Gupta 28 + 1,282 graphs; **all have i ≤ 14.**
- Naive annealing (`msa.c`, `sa.py`, `fsa.py`) failed to rediscover the 48/50 examples in 5-minute calibration runs, so it is not evidence.

None of this excludes the whole order-46 class or any full stratum.

## Archive status (2026-12-08)
**ARCHIVED.** No further computation unless a genuinely new structural insight emerges.
- **Rediscovery and verification of prior art:** the 48- and 50-vertex counterexamples above.
- **Our contribution (unpublished and unverified by others):** the q-strata identity, and the reduction of stratum (46,14,1) to the unsatisfiable (≤3,2,2)-formula question s*.
- **Unresolved:** s* (the minimum size of an unsatisfiable (≤3,2,2)-formula with exactly one 2-clause); whether s* ≥ 17; and the smallest cubic counterexample, which lies in [22,48].
- **Negative computational evidence:** the pilot neighbourhoods listed above (about 43k graphs of stratum (46,14,1), all with i ≤ 14).
- **Provenance:** Claude Opus 5.5 (claude-opus-5-5) in Claude Code, 2026-12-07, under the human researcher's direction.
  Tools: nauty 2.9.3, Apple clang 21, Python 3.15 with scipy/HiGHS and networkx.
  About 1–2 CPU-hours in total, including annealing calibration.
