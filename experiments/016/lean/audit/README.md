# Independent checks

Written on 29 December 2026, separately from `checks/`, after the proofs had been checked by hand. Not registered in `certxiv.json`.

| Program | What it tests | Needs |
|---|---|---|
| `search.py A`, `B`, `C` | Theorem 2 on small abstract power systems with 2, 3 and 4 primes, partly with cyclic subgroups of order p² | `dreadnaut` (nauty) |
| `search.py D` | Theorem 3 on small star systems | `dreadnaut` |
| `flag_systems.py` | Theorem 4(b): the 85-element pair and the parity deck at (k, m) = (2, 3); Section 6: the groups of exponent 42 | – |
| `antichains_and_control.py` | Theorem 4(a) for k ≤ 4; Section 6: the pair of order 5,832 | – |
| `icosahedral.py` | the matrices and the exponent in Example 4.1 | – |

`search.py` prints `OK` if no two systems with different all-power class agree on the exponents of the theorem. Different `nauty` hashes prove that two systems are not isomorphic, so an `OK` is reliable. Larger families are random samples with a fixed seed. Each program runs in a few seconds.
