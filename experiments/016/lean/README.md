# experiment-016

Math Experiments 016, *Sperner compression and flag-complex duality for power maps in finite groups* ([paper/note.pdf](paper/note.pdf)), version 4, 29 December 2026. Text, proofs and programs were generated primarily by AI systems under human direction. No human expert has reviewed them.

Published on certXiv as [certxiv:2612.00214](https://certxiv.org/abs/certxiv:2612.00214). Versions 1, 2 and 3 there are versions 2, 3 and 4 of the manuscript; the first two are at commits [1ee5ecc](https://github.com/andebians/experiment-016-lean/tree/1ee5eccdeb6b2ff5524a4f28894c5588b8264478) and [f9c8aa2](https://github.com/andebians/experiment-016-lean/tree/f9c8aa29f60013127dea47661260b78ec3b4291b). The answers to the AI reviews are in [REVIEW.md](REVIEW.md).

It continues Experiments 004, 010 and 011/014 of [Math Experiments](https://math-experiments.bernhard.im/).

## Results

Let $P_t(x) = x^t$ on finite groups $G, H$. Write $G \sim_2 H$ if one bijection respects every $P_t$, and $G \sim_5^{(k)} H$ if every set of at most $k$ integers has a common bijection.

| Paper | Statement | New? |
|---|---|---|
| Theorem 1 | $G \sim_2 H$ iff the posets of cyclic subgroups of prime power order are isomorphic by maps that respect commutation between different primes; counting formula for $\lvert G\rvert$. | No. Reformulation of Theorem 1.7 of Fernandes, Qureshi, Reis and Ribas (arXiv:2609.20516). Compare Proposition 6 of 004 and Lemma 1 of 010. |
| Theorem 2 | For $m \le \binom{k}{\lfloor k/2 \rfloor}$ primes, one bijection for one explicit set of at most $k$ exponents forces $G \sim_2 H$, for all finite groups with prime divisors among these primes. Example: 4 exponents for 6 primes. | We found no earlier statement for $k < m$. That one exponent per prime suffices is in an [addendum to 004](https://github.com/andebians/math-experiments/blob/main/experiments/004/prime-powers.md). The antichains are classical (completely separating systems, Dickson 1969, Spencer 1970). |
| Theorem 3 | For squarefree exponent, if elements of different "spoke" primes never commute, equal numbers of elements of each order and one explicit pair of exponents force $G \sim_2 H$. | No. Special case of the [colouring theorem](https://github.com/andebians/math-experiments/blob/main/experiments/004/mixed-primes.md) in another addendum to 004, with a shorter proof. |
| Theorem 4 | (a) Every $k$ integers lie in some monoid $\{t : p_a \mid t \Rightarrow p_b \mid t\}$ iff $m > \binom{k}{\lfloor k/2 \rfloor}$. (b) Above this threshold, abstract power systems separate $\sim_5^{(k)}$ from $\sim_2$. | (a) is Sperner's theorem in other words. For (b), the case $k=2$, $m=3$ is in Section 6 of [a note to 010](https://github.com/andebians/math-experiments/blob/main/experiments/010/nine.md); we found no earlier statement for general $k$ and $m$. |

The systems constructed for Theorem 4(b) never come from groups (Remark 5.3 of the paper), so the threshold is exact for abstract systems only. Whether $\sim_5^{(2)}$ implies $\sim_2$ for all finite groups remains open. The literature search (arXiv, web and the archive, 29 December 2026) was not exhaustive. No priority claim is made.

## Lean

All four theorems are proved in Lean 4 with Mathlib. The statements are in [SpernerPowers/Statements.lean](SpernerPowers/Statements.lean), namespace `SpernerPowers.Paper`:

| Paper | Lean |
|---|---|
| Theorem 1(a) | `theorem_1a_decomposition`, `theorem_1a_fibres`, `theorem_1a_count` |
| Theorem 1(b) | `theorem_1b` |
| Theorem 2 | `theorem_2`, `theorem_2_sets`, `theorem_2_kwise` |
| Theorem 3 | `theorem_3`, `theorem_3_exponents`, `theorem_3_orders`, `theorem_3_pairs` |
| Theorem 4(a) | `theorem_4a`, `theorem_4a_cyclic` |
| Theorem 4(b) | `theorem_4b` |

They depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Not formalised: the growth of the number of exponents, the examples, Section 6, and the remarks on abstract systems and on groups.

| Module | Content |
|---|---|
| `Extension`, `Recolour` | extension of partial bijections; from one power map to all power maps on elements of $p$-power order |
| `Primary` | primary parts, assembly, reconstruction theorem |
| `Compression` | Theorem 2 |
| `Flag`, `FlagCount` | Theorem 1 |
| `Star`, `StarExponents` | Theorem 3 with its exponents and consequences; the sets in Theorem 2 |
| `Proofs`, `PowerSystem`, `Rigidity`, `Deck` | Theorem 4 |

## Checking

```bash
sh tools/verify_lean.sh
```

fetches the Mathlib cache, builds the package (Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), checks the axioms of all theorems in `Statements.lean`, and replays every module of the package with `leanchecker` (Mathlib itself is not replayed). With the dependencies already in `.lake`, set `SKIP_FETCH=1`.

```bash
sh verify.sh
```

runs the five programs listed in `certxiv.json` (Python 3, standard library only). They check the examples and small cases and prove nothing beyond them. `tools/mutate_checks.py` checks that 12 planted faults are noticed; some of them only invert an assertion, so this says little about coverage. [audit/](audit/README.md) contains separately written programs, among them a search for counterexamples on small abstract systems; part of it needs `nauty`.

The PDF is built with `tectonic paper/note.tex`. Errors found in earlier drafts are listed in [REVIEW.md](REVIEW.md).
