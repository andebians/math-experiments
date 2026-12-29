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
