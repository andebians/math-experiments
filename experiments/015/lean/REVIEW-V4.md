# Review of the version 4 revision

Relative to 659dfb2 (version 3), Section 9 adds Theorem 5 and Section 10 adds Theorem 6. Please check the proof independently of the numerical tests. No priority claim is intended.

1. Derive the polynomial from the proposed coordinates. Check both signs at the isolating endpoints and the reduction modulo 17 for rational parameters. Check separately that no denominator vanishes.
2. Verify both ranks, affine spans and exact equality of the field, including after rescaling. The minimal version omits the axial − row. In the order of the enlarged checker the length matrix at z = 1 should be

   | A / B | ++ | +- | -+ | -- |
   |---|---:|---:|---:|---:|
   | axial + | 4 | 4 | 6 | 6 |
   | axial − | 6 | 6 | 4 | 4 |
   | ++ | 1 | 7 | 4 | 8 |
   | +- | 7 | 1 | 8 | 4 |
   | -+ | 4 | 8 | 1 | 7 |
   | -- | 8 | 4 | 7 | 1 |

3. Recompute the discriminants at 0 and 1. The specialization at 0 is used only for the discriminant polynomial. It is not a geometric instance. Check the leading coefficient factor for the nonmonic cubic.
4. Audit the prime argument, including multiplicities, finite exclusions, lift modulo the prime squared and the simultaneous approximation near 1. Check that a fresh odd valuation distinguishes fields up to isomorphism.
5. Compare with the obstruction for Example 9.1. It applies to that example alone. Do not infer realization of all totally real cubic fields with integer lengths.

Run `python3 -I checks/verify_4_cubic.py` for the finite controls. The Lean proof of infinitude is independent of these computations. The finite check computes all 45 squared distances on the enlarged set, tests the reduced configuration and executes 25 steps of prime lifting. The initial sample and the prime-lifting sample both begin at z = 1.

## Formal claims

- `IntegerCubic.integer_example` proves unconditional existence of the minimal configuration for one cubic field. It uses `degree_at_one` and `geometry`.
- `geometry` proves both sizes, affine spans, defects, field equality and the possible edge squares for a rational parameter and a positive root with positive second scale. `scaled` verifies each edge under denominator clearing.
- `factor` checks the displayed polynomial identity. The degree-12 factor is not assumed irreducible.
- `IntegerCubic.infinitely_many` is the unconditional sequence theorem. Inspect its full type in `DistanceFields/CubicInfinite.lean` or the corresponding #check in `logs/03_axioms.txt`. Each pair of distinct indices excludes all ring equivalences. The construction uses a homogeneous discriminant and an explicit lift in place of the general Chinese remainder argument. The Ivory interpretation remains a written argument.
- Check the factor called R in Section 9 against `hh x 1` in CubicPrimes. The integral Bézout identity is proved by expansion. No irreducibility assumption on R or trusted external arithmetic is needed. Section 11 describes how the parameter selection differs from Section 9. The third root is negative and supplies no real configuration in these coordinates.

## Changes after review

The previous six-by-four statement was sharpened by deleting one axial point. The horizontal side of B alone generates the field through its squared length. Section 5 now explains finite extraction by a basis of evaluations. Section 9 spells out the exceptional primes, denominator and valuation steps. For the rectangle mechanism the manuscript now cites the classification of Kovalev and Orevkov. For unfolding it limits historical attribution to the abstracts. No exhaustive priority claim is made.

## Review after e4fa176

The earlier review predates Theorem 6. Check the new argument independently.

1. In `PlanarRank`, verify the five-point interpolation branch. In `PlanarMetric`, check the order of triangle reconstruction. Neither set has a finiteness or disjointness hypothesis.
2. In `PlanarBound`, verify rationality of the line parameter and the choice of a nonzero determinant before division. Check both inclusions for the generated field and the conclusion in degree four.
3. In `PlanarSharp`, check all rational axis points and the independent square classes. The finite truncation is proved in `Supplements` (`sharp_finite`). The comparison using Kovalev and Orevkov is independent of the Lean proof.
4. For Theorem 5, check that `Paper.theorem_5_example` has no hypotheses and combines `root_one` with the conditional edge set in `CubicEdges`. The size inequality is `Paper.theorem_5_minimal`.
5. Recompute the cyclic example and compare with `checks/verify_5_planar.py`. This example is a written proof. Review the scope of the Stachel and Maehara–Ota–Tokushige references and the distinction between integer lengths and rational squares.

The audit lists 65 declarations. The replay covers 30 package modules. The earlier review's theorem count and assessment apply only to e4fa176.

## Added after d117d93

1. `Prescribed` proves Theorem 3 for every r ≥ 2 and all admissible pairs of defects. Check that `scales` gives transcendence of both α² and α² + β². The thinned first set need not contain a chosen pair, so both values are used.
2. `HexagonFamily` proves Theorem 4. Check the definition `hexagon` with cosines and sines against the integer coordinates (`first_eq`, `second_eq`), the identity with constant 256 and the exclusion of the primes 2 and 3 in `fresh`.
3. `CubicEnlarge` adds the sixth point to every member of the cubic sequence. `Supplements` contains the unconditional example with lengths 1, 4, 6, 7, 8 and the finite quartic example.
4. `Paper.theorem_6` takes the five points in either set.

## Points of the certXiv review of version 3

| Point | Change |
|---|---|
| Compressed step in the comparison with certxiv:2612.00060v5 | Section 1 cites Theorem 11.10 and gives the missing reconstruction of the second set from a triangle. |
| Ambient space of Q(C) in the formula of Bolker and Roth | Stated as quadric polynomials on the affine span of C, as in their Section 3. |
| Initials of Dixon | A. C. Dixon, Messenger Math. 29 (1899/1900), 1–21, as in the reference list of Kovalev and Orevkov. |
| Embedding in the check of five presentations | Section 11 states what is checked: two roots exceed the largest pole, and the identities hold in the quotient field and hence at the root θ. No isolation of a unique root is claimed. |
| Theorem 3 with prescribed defects and the infinite hexagon family only on paper | Both are formalised (`Paper.theorem_3`, `Paper.theorem_4`). |
