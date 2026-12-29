# 016 · Sperner compression and flag-complex duality for power maps in finite groups

[PDF](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Lean sources and checks](lean/README.md) · [Review record](lean/REVIEW.md)

Andreas Bernhard · AI-generated version 2 · 29 December 2026. No independent human review. No priority claim is made. The finite checks do not prove the theorems.

## Question and reference

How many exponents have to be tested together before one bijection respecting these power maps x → x^t forces a bijection respecting all of them? The question is in [Experiment 004](../004/). It continues Problem 6.1 of Fernandes, Qureshi, Reis and Ribas ([arXiv:2609.20516](https://arxiv.org/abs/2609.20516)).

## Result

Write G ~₂ H if one bijection respects every power map, and G ~₅⁽ᵏ⁾ H if every set of at most k exponents has a common bijection. Let C(k) be the central binomial coefficient, the largest of the numbers "k choose j".

- **Theorem 1.** ~₂ is isomorphism of the posets of cyclic subgroups of prime power order, respecting commutation between different primes.
- **Theorem 2.** If the prime divisors of both orders are among m ≤ C(k) primes, one bijection for an explicit set of at most k exponents forces G ~₂ H. Four exponents suffice for six primes, six for twenty.
- **Theorem 3.** For squarefree exponent and star-shaped commutation around one prime, two explicit exponents and the numbers of elements of each order suffice.
- **Theorem 4.** (a) Every k integers satisfy a common implication "p_a divides t ⇒ p_b divides t" exactly when m > C(k). (b) For every such m there are abstract power systems with ~₅⁽ᵏ⁾ but not ~₂.

## Novelty and prior art

New as far as we found: Theorem 2 for k < m, and Theorem 4(b) for general k and m. Not new:

- Theorem 1 reformulates Theorem 1.7 of Fernandes, Qureshi, Reis and Ribas; compare Proposition 6 of 004 and Lemma 1 of 010.
- One exponent per prime suffices: [addendum to 004](../004/prime-powers.md).
- Theorem 3 is a special case of the [colouring theorem](../004/mixed-primes.md) in another addendum to 004; the proof here is shorter.
- Theorem 4(a) is Sperner's theorem (1928); the systems of sets are the completely separating systems of Dickson (1969) and Spencer (1970).
- Theorem 4(b) for k = 2, m = 3: Section 6 of [a note to 010](../010/nine.md).

The search covered arXiv, the web and this archive on 29 December 2026. MathSciNet and zbMATH were not consulted.

## Verification status

- All four theorems have written proofs and are proved in Lean 4 with Mathlib: [lean/SpernerPowers/Statements.lean](lean/SpernerPowers/Statements.lean), namespace `SpernerPowers.Paper`. Standard axioms only; `leanchecker` replayed all modules of the package, not Mathlib itself.
- Not formalised: the growth of the number of exponents, the examples and Section 6.
- Python programs check examples. Separate programs in [lean/audit](lean/audit/README.md) found no counterexample to Theorems 2 and 3 in 15 families of small abstract systems.

## Limitations

The systems of Theorem 4(b) are not known to come from groups. Whether ~₅⁽²⁾ implies ~₂ for all finite groups remains open.

## Reproduction

Needs Python 3, and for Lean [elan](https://github.com/leanprover/elan) and Git. Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Part of `audit/` needs nauty. The PDF is built with Tectonic.

```sh
cd lean
sh verify.sh
sh tools/verify_lean.sh
```

The directory [lean](lean/) is a copy of [andebians/experiment-016-lean](https://github.com/andebians/experiment-016-lean) at commit `1ee5eccdeb6b2ff5524a4f28894c5588b8264478`.

## Publication on certXiv

Version 2 is published as [certxiv:2612.00214v1](https://certxiv.org/abs/certxiv:2612.00214v1) (29 December 2026), bound to commit `1ee5ecc`. certXiv has replayed this commit, Lean build included, and shows TCB-0. The AI review of version 1 on certXiv gave 71 of 100 (29 December 2026) and found no error in the proofs of the four theorems. It points out inaccuracies in the text: the comparison with the joint article of 011 and 014 omits that the factor orders must match, and a counting formula in Section 6 must run over subgroups instead of elements. It also observes that the systems of Theorem 4(b) constructed in the proof cannot come from groups for any choice of primes. An AI review is not human peer review.

## Revision history

- Version 2, 29 December 2026: all four theorems formalised in Lean; shorter proofs of Theorems 1, 2 and 4(b); Theorem 2 for arbitrary pairwise incomparable sets; Theorem 4(b) without the condition m ≥ 3.
- Version 1, 29 December 2026 ([7507f8a](https://github.com/andebians/experiment-016-lean/tree/7507f8a61c6e3fd76c57101d183bc383ba2b97a7)): written proofs; only elementary parts in Lean.
