# Experiment 014 · Bounded tests for the complement

Addendum to [the manuscript](https://github.com/andebians/math-experiments/blob/main/experiments/014/note.tex), Sections 2.2–2.4. The quantitative implication is proved in Lean for complements presented as products of primary groups with identified colours. The unrestricted reconstruction lemma has a separate Lean proof in [TreeRecovery.lean](TreeRecovery.lean). The underlying relationship between tree counts and colour refinement is classical. See [Dell, Grohe and Rattan (2018)](https://arxiv.org/abs/1802.08876) for ordinary graph homomorphisms. The extra bounds here use the primary power map and invariance under unit powers.

## Power-image bound in draft 5

[PowerRank.lean](PowerRank.lean) proves `TreeTests.powerRankComplement`. Write a′ for the larger rank after taking r-th powers. Use height h equal to the larger exponent valuation. At most one root edge and a′ branches at every other vertex suffice. [PowerWidth.lean](PowerWidth.lean) proves an edge bound of the sum of (a′)^i for 0 ≤ i < h. The syntax also bounds the total slots per child by the previous rank bound, so the family stays finite. The image rank bounds branches alone.

Restrict supports to the power image and keep an intersection basis there. If it contains only marks while a branch is being discarded, add one original branch back. This forces vanishing outside the power image. At width zero the chosen height is one. No pruning below a child is needed. The same normalised comparison as below completes the argument. The older arbitrary generator-colouring checks in check_branching.py concern the preliminary bound.

## Rank bound for subgroup constraints

Let a be the larger primary rank, so D = r^a. [Uniform.lean](Uniform.lean) proves `TreeTests.rankComplement`. Every nonroot width below may be replaced by a. At height h this gives one root plus the sum of a^i for 0 ≤ i < h vertices. At rank four over 3 and height three this reduces the bound from 1122 to 22.

[Breadth.lean](Breadth.lean) reduces any subgroup intersection to at most a factors by passing to the quotient by the intersection and successively shrinking its r-torsion. A containment test evaluated at a variable root is its positive identity value times a subgroup indicator. After shortening the factors at a child recursively, retain an intersection basis on the first side. Multiply by the omitted identity values, equal on both sides by the shorter tests. This preserves equality on the first side and gives an upper bound on the second. Sum over children, evaluate at the root and reverse the roles. This argument uses subgroup constraints before exact-colour recovery. It makes no optimality claim.

## Preliminary bound via generator multiplicities

Use the hypotheses of [Reconstruction.md](Reconstruction.md). Identify target colours through the extracted kernel bijection α. Write V for the radical of the complement order. A test assigns a rooted tree to B with the root at 1, with parent map $x\mapsto x^V$ and with a prescribed containment $S_i\subseteq F_{x_i}$ at each vertex. The empty constraint is allowed. Repetitions and the root loop are allowed. Test values are numbers of assignments. Compare B and B′ with their colours in a common universe.

For each prime r dividing the complement order, let P and P′ be the corresponding Sylow subgroups. Write $r^h$ for the larger of their exponents, and put

$$D=\max(|P[r]|,|P'[r]|),\qquad b_0=(D-1)/(r-1),\qquad b_1=D/r.$$

Here $P[r]$ consists of elements killed by r. These numbers and h are taken separately for each prime. Upper bounds obtained by increasing the exponent or the rank are also valid.

**Proposition.** To obtain a colour-preserving all-power bijection of the complements it suffices to compare the r-parts of the test values for the following finite family for each r.

* The height is at most h, with the root at height zero.
* The root has at most one child.
* A vertex at depth one has at most $b_0$ children. Every deeper vertex has at most $b_1$ children.

Thus at most $2+b_0\sum_{i=0}^{h-2}b_1^i$ vertices per test suffice, taking the sum as zero for h = 1. In particular cyclic Sylow subgroups on both sides require only paths of length at most h. This concerns the complement step. The test requires the common labelling of the kernel colours. It does not replace the kernel reconstruction or assert that checking arbitrary individual powers suffices.

## Proof

**Primary reduction.** Each constrained assignment set is a subgroup of the corresponding direct power of the abelian complement. Its cardinality is positive. The r-part counts precisely assignments in P, by taking the r-primary subgroup. Inclusion-exclusion over missing kernel elements converts containment to exact colours on the same tree. Finite linear combinations also permit unrestricted vertices. One unconstrained edge detects the actual number of children at the root, so the two values of |P[r]| agree. A trivial complement requires no tests.

**Local multiplicities.** The endomorphism $x\mapsto x^V$ on P kills P after h iterations and has kernel P[r]. Every nonempty inverse fibre has size D. At the root the proper children consist of the nonidentity elements of P[r]. Each cyclic subgroup of order r contributes r−1 generators. At any nonidentity vertex x of order $r^j$, every child has order $r^{j+1}$. In a fixed cyclic subgroup containing such a child, exactly r generators map to x since V is r times a unit at r. All generators of the same cyclic group have identical rooted test values at every depth. An appropriate unit power permutes the entire target, preserves its colours and commutes with the parent map. Thus multiplicities of identical child profiles are divisible by r−1 at the root after removing its loop, and by r elsewhere. At leaves the child multiset is empty.

**Moment argument.** At a vertex x define its depth-k signature to consist of the indicators of its colour together with the counts of tests with one outgoing branch from x of height at most k. In this paragraph height is measured from x. In an internal signature, every vertex below x has width at most $b_1$. In the root signature the first level may instead have width $b_0$. The data of the proposition give exactly the root signature at depth h.

When comparing vertices with matching signatures at depth k ≥ 1, use the internal signatures of depth k−1 of all their children as vectors. For each j up to the available first-level width, the sum over children of every degree-j monomial in these vectors is known. Indeed multiply j coordinates **at the same child** by gluing their test roots there, and attach that child to x with one edge. Colour indicators cost no branches. Each other coordinate adds one branch at the child, so only that child's width needs to reach j. All deeper vertices have width at most $b_1$. For degree zero use the one-edge test. At the root, subtract the single self-child's monomial by multiplying its known coordinate values. The internal signature at the root is available because $b_1\le b_0$.

Divide the sums by the multiplicity r−1 at the root and r elsewhere. The resulting reduced multisets have at most $b_0$ and $b_1$ entries respectively. The degree-zero sums give their lengths. Equal mixed moments through the length determine a finite multiset of vectors over the rationals. Choose a rational linear functional separating the finitely many distinct vectors in the union of the two lists, possible by avoiding finitely many proper hyperplanes. Expanding its powers gives the ordinary power sums. Newton's identities recover the monic polynomial of the projected entries, including multiplicities. Injectivity on the finite union gives equality of the vector multisets. Restoring the common divisor recovers all child multiplicities.

**Conclusion.** Match the proper children of the roots by signature and repeat at these matched vertices, decreasing k by one each time. Every nonroot vertex has exactly one parent and no cycles occur off the root. At depth h there are no further children because the h-th iterate is the identity element everywhere. The result is a colour-preserving isomorphism of the primary parent trees. Step 5 of [Reconstruction.md](Reconstruction.md) converts these isomorphisms to a single all-power bijection by matching cyclic subgroups and compatible generators. This proves the proposition.

## Formal statement

[Complement.lean](Complement.lean), theorem `TreeTests.complement`, works over a finite index set of distinct primes, including the empty index set. Both products have matching primary orders. For each index, $V=pw$ with $p$ prime to $w$, and the exponent divides $p^{N+1}$. Thus $h=N+1$. The inputs include a common finite colour universe and local set-valued colours. For every constraint set, its containment preimage must be a subgroup. This holds for pointwise stabilizers. The global colour is the intersection of the component colours.

[Separation.lean](Separation.lean) factors the test values and extracts primary components by valuation. [Containment.lean](Containment.lean) recovers exact colours with the shape fixed. [Moments.lean](Moments.lean) uses polynomial identities to recover multiplicities. [Bounded.lean](Bounded.lean) and [PrimaryTrees.lean](PrimaryTrees.lean) implement the width reduction. [Extend.lean](Extend.lean) extends a partial matching by a cyclic subgroup at a time to obtain compatibility with every integer power.

The Lean family uses a subset of the stated tests. Each slot in a glued list holds either a colour mark or a branch. A mark consumes a slot but adds no vertex. The test hypothesis covers every relabelling of the same shape. [TreeSize.lean](TreeSize.lean) proves finiteness and the vertex bound, counting each branch as one edge. The conclusion is a bijection of the products preserving their colours and all integer powers. The theorem takes the product presentation and common colour labelling as input.

## Examples and verification boundary

For the order-2100 example with complement $C_4\times C_3$, both widths are 1 at both primes. Paths of length at most two suffice at 2, and one edge at 3. With four pointwise constraints in the example, the script checks the r-part identity for both primes on every path through length two, including redundant tests at 3.

[check_branching.py](check_branching.py) checks the multiplicity compression and the scalar moment step on six primary groups. It enumerates binary colourings constant on generators of each cyclic subgroup, and compares the compressed invariant with a direct canonical form. It also computes the bounded one-branch signatures directly, keeping the root loop, and compares their equivalence classes with the canonical forms on all 1,148 binary colourings. These examples do not prove the general proposition.

[TreeTests.lean](TreeTests.lean) and [TreeRecovery.lean](TreeRecovery.lean) prove a related unrestricted statement for two finite systems of equal size whose parent maps reach their roots in a common bounded number of steps. Full root profiles for all tests imply a colour-preserving parent isomorphism. Here the formal proof uses finite interpolation, with no limit on the degree. It keeps the root loop throughout.

## Width and its limits in draft 6

The upper bound above is formal. The following results have written proofs in the manuscript. They concern containment labels held fixed on the two sides.

- [check_sharpness.py](check_sharpness.py) checks abstract constraints at ranks one through four for three primes. The paired-character checks compare every narrower list of subsets, up to permuting leaves and padding with empty sets. An unmarked leaf changes the common fibre multiplier, so padding is used only for the rank comparisons.
- At primes three and five the program independently enumerates all lifts in the two mixed and two pure actions. There are 16 parent conditions and 17 choices of no child or one marked child, including the empty mark. All 272 path counts agree. With two leaves, one per pair, the counts are 81 and 243 at prime three and 625 and 3125 at prime five.
- [check_binary_paths.py](check_binary_paths.py) takes all homomorphisms to the cyclic group of order four, deduplicates their kernels and considers ordered triples with repetition. The signature counts exact colours at depths one and two, including visits to zero. Containment counts give the same information by Boolean inversion. The independent tree encoding removes the root loop and sorts the lists of children.
- For exponents dividing four, a marked subgroup with cyclic quotient restricts to a binary equation on the allowed lifts. Its relation space is recovered from the ranks of all subsets. This is why the large-prime lower bound cannot be transferred unchanged to these actions.

The tests are local to the primary factors. They do not compute a minimum witness set for a whole group with unknown kernel identification.
