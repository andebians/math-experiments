# Testing mixed triangles with a nonabelian complement

Experiment 004 · 12 December 2026 · Run **python3 mixed.py** (Python 3.10 or later with assertions enabled). The [script](mixed.py) uses only the standard library. The [subsequent proof](dihedral.md) removes the dimension cutoff for this family.

We searched diagonal actions on $\mathbb F_7^n$ of $B=S_3\times C_2^2\times C_3^2$. The order is $216\cdot7^n$. The table counts parameter representatives and then unordered pairs of distinct representatives still indistinguishable after each successive test. It does not count group isomorphism types.

| n | Representatives | Mixed triangle | Same orders | Joint test 2,3 | Pair intersections | Full incidence 35,6 |
|---|---:|---:|---:|---:|---:|---:|
|1|6|2|0|0|0|0|
|2|35|24|1|0|0|0|
|3|193|168|22|0|0|0|
|4|1067|1015|289|0|0|0|
|5|5782|5684|3221|0|0|0|
|6|30930|30751|33324|36|36|0|

## Search space

A coordinate is specified by a binary form on the sign and two central bits, and either the zero ternary form or one of four kernel lines in the central ternary plane. Replacing a ternary form by its negative preserves every fixed space, so the power structures agree by the coset formula in [Section 1](dihedral.md). There are 40 labels. We take multisets and factor out binary basis changes preserving the sign form (order 24) and permutations of the four ternary lines. The former lift to complement automorphisms by keeping the rotation and preserving the sign. The latter are realised by the projective linear group of the ternary plane, since the action on its four lines has scalar kernel and order 24 after quotienting. Thus no separating pair can hide inside one orbit. The code checks coverage against the multiset binomial coefficient.

For a complement element $h$ let $M$ be its set of fixed coordinates and $d$ its order. Grouping by binary values and ternary lines suffices to count them. Sign one gives three transpositions. Sign zero gives the identity or two rotations. Each nonzero ternary line contributes two vectors. The order is determined by these factors. Of the $7^n$ elements above $h$, precisely $7^{n-|M|}$ have order $d$ and the rest have order $7d$ by the fixed-space decomposition.

The primes 2 and 3 are mixed already in $B$. To be mixed with 7, each of orders 2 and 3 must occur with a nonempty fixed mask and also with a nonfull mask, possibly at different elements. These checks are exact since conjugating a lift by the abelian kernel preserves its action there.

## Tests

A common witness for 2 and 3 preserves the projection to the 7-component, given by the 36th power. In a fibre over a nonzero vector it distinguishes the orders $d=1,2,3,6$ of the remaining component. Indeed the square lies in the kernel exactly for $d\mid2$, and the cube exactly for $d\mid3$. The kernel is the projection image. For a given vector support, sum the order-$d$ lift counts over masks containing it. Take the joint histogram over supports weighted by $6^{|\mathrm{support}|}$. There are still 36 pairs at dimension six.

For 35 and 6 the first power kills the kernel and inverts the complementary component. The second kills the complementary component and inverts the kernel. Squaring each map by composition gives the two projections. Inversion distinguishes order 2 within the nonidentity complement-side elements. The incidence of the two images determines the fixed sets including all intersection sizes as in [the proof](dihedral.md). Divide out the lift multiplicities. The identity can be tracked separately, so grouping it with the untagged rows loses no necessary condition.

The penultimate column compares the weighted histogram of ordered pairs of rows by their two order-2 tags, two dimensions and intersection dimension. It leaves all 36 pairs. For the final column, a witness must match the entire multiset of tagged masks up to one permutation of the coordinates. Indeed intersections have cardinalities given by 7 to the power of their shared coordinate counts. These counts for every subcollection recover the numbers of coordinates of every exact row-membership pattern by inclusion-exclusion. Thus a coordinate permutation exists even if the witness itself is nonlinear. The code minimises the sorted tagged mask list over all coordinate permutations. No pair survives.

The computation covers only the stated actions and sizes. The proof and the program have not been independently reviewed or formalised.
