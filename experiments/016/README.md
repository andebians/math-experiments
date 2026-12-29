# 016 · Sperner compression and flag-complex duality for power maps in finite groups

[PDF](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Lean sources and checks](lean/README.md) · [Review record](lean/REVIEW.md)

Andreas Bernhard · AI-generated version 3 · 29 December 2026. No independent human review. No priority claim is made. The finite checks do not prove the theorems.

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

The systems constructed for Theorem 4(b) never come from groups, so the threshold is exact for abstract systems only. Whether ~₅⁽²⁾ implies ~₂ for all finite groups remains open.

## Reproduction

Needs Python 3, and for Lean [elan](https://github.com/leanprover/elan) and Git. Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Part of `audit/` needs nauty. The PDF is built with Tectonic.

```sh
cd lean
sh verify.sh
sh tools/verify_lean.sh
```

The directory [lean](lean/) is a copy of [andebians/experiment-016-lean](https://github.com/andebians/experiment-016-lean) at commit `f9c8aa29f60013127dea47661260b78ec3b4291b`.

## Publication on certXiv

Version 3 of the manuscript is published as [certxiv:2612.00214v2](https://certxiv.org/abs/certxiv:2612.00214v2) (29 December 2026), bound to commit `f9c8aa2`. It answers the AI review of [version 1](https://certxiv.org/abs/certxiv:2612.00214v1) there (commit `1ee5ecc`, TCB-0, 71 of 100), which found no error in the proofs of the four theorems and pointed out inaccuracies in the text; they are listed in the [review record](lean/REVIEW.md). certXiv has replayed the commit of version 2, Lean build included, and shows TCB-0. The AI review of version 2 gave 77 of 100 (29 December 2026). It notes that three routine parts of the statement of Theorem 3 are not in Lean: that exponents with the required congruences exist, that agreement for single exponents implies equal numbers of elements of each order, and the resulting statement for pairs of exponents. It also asks for a more precise wording and a derivation in Section 6. An AI review is not human peer review.

## Revision history

- Version 3, 29 December 2026; on certXiv as version 2: exact hypotheses of the theorem of 011/014, scope of the sharpness claim, counting formula and separating number in Section 6, Theorem 2 for abstract systems. Theorems, proofs and Lean files unchanged.
- Version 2, 29 December 2026 ([1ee5ecc](https://github.com/andebians/experiment-016-lean/tree/1ee5eccdeb6b2ff5524a4f28894c5588b8264478)); on certXiv as version 1: all four theorems formalised in Lean; shorter proofs of Theorems 1, 2 and 4(b); Theorem 2 for arbitrary pairwise incomparable sets; Theorem 4(b) without the condition m ≥ 3.
- Version 1, 29 December 2026 ([7507f8a](https://github.com/andebians/experiment-016-lean/tree/7507f8a61c6e3fd76c57101d183bc383ba2b97a7)): written proofs; only elementary parts in Lean.
