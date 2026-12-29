# Independent checks

Written on 29 December 2026, separately from `checks/`, after the proofs had been checked by hand. Not registered in `certxiv.json`.

| Program | What it tests | Needs |
|---|---|---|
| `search.py A`, `B`, `C` | Theorem 2 on small abstract power systems with 2, 3 and 4 primes, partly with cyclic subgroups of order p² | `dreadnaut` (nauty) |
| `search.py D` | Theorem 3 on small star systems | `dreadnaut` |
| `flag_systems.py` | Theorem 4(b): the 85-element pair and the parity deck at (k, m) = (2, 3); Section 6: element orders of the groups of exponent 42 | – |
| `degree_invariant.py` | Section 6: the number S(π) that separates them; for n = 2 by enumeration in the groups, for n = 4 by a transfer matrix | – |
| `antichains_and_control.py` | Theorem 4(a) for k ≤ 4; Section 6: the pair of order 5,832 | – |
| `icosahedral.py` | the matrices and the exponent in Example 4.1 | – |

`search.py` prints `OK` if no two classes agree on the exponents of the theorem. Different `nauty` hashes prove that two systems are not isomorphic. Systems with equal hashes of the graph are treated as one class, so a collision of hashes would hide a class. For Theorem 3 the numbers of elements of each order are compared as well, as in the theorem. Larger families are random samples with a fixed seed. `flag_systems.py` also compares degree distributions; there the identity counts as commuting with everything, and elements are counted, which for order 2 is the same as counting subgroups. Each program runs in a few seconds.

## Families in `search.py`

`m` is the number of primes. "flat a, b" means a, b, … subgroups of prime order, "heights" includes cyclic subgroups of order p². Systems with more than 900 elements are skipped. Classes are compared within a family only.

| Run | Family | Exponents | Systems | Classes | Pairs of classes not separated |
|---|---|---|---:|---:|---:|
| A | m2 flat 3,3 | 2, 3 | 512 | 36 | 0 |
| A | m2 flat 4,4 | 2, 3 | 3000 | 281 | 0 |
| A | m2 heights | 2, 3 | 70 | 44 | 0 |
| A | m3 flat 2,2,2 | 6, 10, 15 | 4096 | 640 | 0 |
| A | m3 flat 3,2,2 | 6, 10, 15 | 1500 | 795 | 0 |
| B | m3 heights a | 6, 10, 15 | 54 | 54 | 0 |
| B | m3 heights b | 6, 10, 15 | 864 | 468 | 0 |
| B | m3 heights c | 6, 15, 10 | 2000 | 279 | 0 |
| C | m4 flat 2,2,1,1 | 30, 14, 21, 5 | 400 | 257 | 0 |
| C | m4 flat 2,1,1,1 | 30, 14, 21, 5 | 512 | 288 | 0 |
| D | star (2, 3, 5) hub 7 | 77, 150 | 1024 | 216 | 0 |
| D | star (3, 5, 7) hub 2 | 122, 105 | 1200 | 595 | 0 |
| D | star (2, 3) hub 5 | 5, 12 | 1200 | 590 | 0 |
| D | star (2, 5, 7) hub 3 | 87, 140 | 1200 | 587 | 0 |
| D | star (2, 3, 5) hub 11 | 77, 90 | 64 | 27 | 0 |
