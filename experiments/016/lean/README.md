# experiment-016

Math Experiments 016, *Sperner compression and flag-complex duality for power maps in finite groups* ([paper/note.pdf](paper/note.pdf)). Version 1, 29 December 2026. Text, proofs and programs were generated primarily by AI systems under human direction. No human expert has reviewed them.

It continues Experiments 004, 010 and 011/014.

## Main results

Let $P_t(x) = x^t$ on finite groups $G, H$. Write $G \sim_2 H$ if one bijection intertwines every $P_t$, and $G \sim_5^{(k)} H$ if every set of at most $k$ integers admits a common intertwining bijection.

| Paper | Statement | New? |
|---|---|---|
| Theorem 1 | $G \sim_2 H$ iff the posets of cyclic subgroups of prime power order are isomorphic by maps that respect commutation between different primes. | No. Reformulation of Theorem 1.7 of Fernandes, Qureshi, Reis and Ribas (arXiv:2609.20516). Compare Proposition 6 of 004 and Lemma 1 of 010. |
| Theorem 2 | For $m \le \binom{k}{\lfloor k/2 \rfloor}$ primes, one explicit set of at most $k$ exponents forces $G \sim_2 H$ for all finite groups with prime divisors among these primes. Example: 4 exponents for 6 primes. | We found no earlier statement for $k < m$. That one exponent per prime suffices is in the [addendum to 004](https://github.com/andebians/math-experiments/blob/main/experiments/004/prime-powers.md) of 12 December. The antichains are classical (completely separating systems, Dickson 1969, Spencer 1970). |
| Theorem 3 | For squarefree exponent, if elements of different "spoke" primes never commute, equal numbers of elements of each order and one explicit pair $\{s,t\}$ force $G \sim_2 H$, for any number of primes. | No. Special case of the [colouring theorem](https://github.com/andebians/math-experiments/blob/main/experiments/004/mixed-primes.md) in an addendum to 004 of 12 December, with a shorter proof. |
| Theorem 4 | (a) Every $k$-subset of $\mathbb Z$ lies in some monoid $\{t : p_a \mid t \Rightarrow p_b \mid t\}$ iff $m > \binom{k}{\lfloor k/2 \rfloor}$. (b) Above this threshold ($m \ge 3$), abstract power systems separate $\sim_5^{(k)}$ from $\sim_2$. | (a) is Sperner's theorem in other words. For (b), the case $k=2$, $m=3$ is in Section 6 of [a note to 010](https://github.com/andebians/math-experiments/blob/main/experiments/010/nine.md); we found no earlier statement for general $k$ and $m$. |

The systems in Theorem 4(b) are not known to come from groups. Whether $\sim_5^{(2)}$ implies $\sim_2$ for all finite groups remains open.

The literature search (arXiv and web, 29 December 2026) was not exhaustive. No priority claim is made.

## What is checked, and how

| | Written proof | Python | Lean 4 |
|---|---|---|---|
| Theorem 1 | yes | algorithm run on examples with $H$ a relabelled copy of $G$ | no |
| Theorem 2 | yes | same examples; search on small abstract systems (`audit/`) | two elementary lemmas only |
| Theorem 3 | yes | three groups, orders 750, 4,116 and 79,860; search on small abstract systems (`audit/`) | no |
| Theorem 4(a) | yes | $k \le 4$ | direction "if" and the case $k=2$, $m=3$ |
| Theorem 4(b) | yes | $(k,m) = (2,3)$ and $(3,4)$ | no |

```bash
sh verify.sh
```

runs the five programs listed in `certxiv.json` (Python 3 standard library only). `tools/mutate_checks.py` checks that 12 planted faults are noticed; some of them only invert an assertion, so this says little about coverage.

```bash
sh tools/verify_lean.sh
```

fetches Mathlib, builds the package `SpernerPowers` (Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), checks that all 8 theorems use only `propext`, `Classical.choice` and `Quot.sound`, and replays all 6 modules with `leanchecker`. With the dependencies already in `.lake`, set `SKIP_FETCH=1`. This passed on 29 December 2026 on macOS (arm64).

The programs in [audit/](audit/README.md) were written separately from `checks/`; part of them needs `nauty`.

The PDF is built with `tectonic paper/note.tex`.
