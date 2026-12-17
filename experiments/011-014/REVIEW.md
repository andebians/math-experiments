# Revision record for 011 and 014

[Draft 3](https://github.com/andebians/math-experiments/commit/bf6d847420a30b080f5a9ba4d9653ad393d12619a874f3dbe3cd5ad90beba76d) · [Draft 4](https://github.com/andebians/math-experiments/commit/cffd7a17da89948b7fd856c207b7a2974d2149c99d381e49ec40a1961c249b71) · [Draft 5](https://github.com/andebians/math-experiments/tree/1164a3782058a00aac436e354aee34a50935b80e523bb44c7f6ffd107f668ce5/experiments/011-014) · [Joint draft 6](note.pdf)

## What changed after the first review

Draft 4 connected the fixed-order reconstruction proof, including weighted lifts, primary decomposition and the construction of the kernel isomorphism. It replaced generator multiplicity bounds with a uniform rank bound for subgroup constraints. For 011 it counted realised signatures in both orientations and evaluated the profile product. Stirling’s formula supplied the leading terms of the log witness ratio. The hierarchy was stated on the coprime split class.

## Responses to the second review

The second AI-assisted review accepted the main mathematical claims within their scope. It recommended a joint paper, fuller proofs of the two decoding steps, a smaller example and further formalisation. The following changes are included in draft 5.

### 014

- Section 2.3 now gives the exact inclusion–exclusion formula, explains when to extract valuations and handles the root loop by contracting ancestor closures. Section 2.4 decodes the cyclic subgroup records before making compatible generator choices.
- The earlier bounds remain as intermediate results. The sharper theorem in Section 6 uses the larger rank of the two power images. The image rank counts cyclic factors of order at least the square of the prime. For a product of a cyclic group of order nine with three cyclic groups of order three, paths suffice.
- The review suggested restricting intersections to the power image. One must also justify the restriction outside that image. If all selected factors are marks, retain one original branch whenever pruning is needed. That branch forces membership in the power image. Its addition respects the branching cap and the old slot bound. The height-one case handles image rank zero. The proof uses subgroup constraints and does not extend by this argument to arbitrary generator-invariant colours.
- The example of order 147 gives eight versus two normal subgroups of order seven. All nonidentity elements have prime order. Pairing the cyclic subgroups suffices. [The finite check](../014/lean/check_hierarchy.py) also retains the order-605 example with twelve versus two invariant lines. No minimality claim is made.

### 011

- [FreeMatch](../011/lean/FreeMatch.lean) matches finite free actions of equal size. [GradedMatch](../011/lean/GradedMatch.lean) applies this within equal-order and equal-degree classes. [OnePower](../011/lean/OnePower.lean) then constructs a witness separately for each exponent. The histograms count the identity on both axes. Each ordinary degree therefore increases by one, and the identity has its own order flag.
- [WitnessPair](../011/lean/WitnessPair.lean) specialises the unit subgroup orders. [Secants](../011/lean/Secants.lean) parametrises nonempty line masks. [Names](../011/lean/Names.lean) regroups the weighted profiles. The line counts are two long rows, one marker row, qm triples and q(q−m) pairs. [ClosedCount](../011/lean/ClosedCount.lean) incorporates the resulting repeated factors in both counts.
- The elementary injection bound is retained as a secondary Lean check. The principal estimate is the written asymptotic expansion. The ratio requires a nonzero transporter count.
- The text now distinguishes the illustrative range of the family from the broader formal hypotheses. Two distinct markers are needed for the affine argument. No one-marker extension is claimed.

## Position in the literature

- [Fernandes, Qureshi, Reis and Ribas](https://arxiv.org/abs/2609.20516), Problems 6.1–6.4. [Experiment 004](https://certxiv.org/abs/certxiv:2612.00056) already gives separation at order 288 and reports a separate order-4374 example. The latter reference is indirect. The marker construction provides a parameterised family and exact counts. The restricted equality here does not solve the strict intermediate partition question. The order-147 example is one pair, not a classification.
- [Experiment 010](https://certxiv.org/abs/certxiv:2612.00066) treats reconstruction under uniform commutation. The present theorem specifies two radicals for matched coprime abelian factors.
- [Freese, Lemma 1](https://www.math.uh.edu/~hjm/1973_Lattice/p00409-p00451.pdf) gives lattice breadth background. We include a direct proof for abelian primary groups and make no novelty claim for that lemma.
- [Dvořák](https://doi.org/10.1002/jgt.20461) and [Dell, Grohe and Rattan](https://arxiv.org/abs/1802.08876) provide graph homomorphism background. [Grohe, Rattan and Seppelt, Theorem 1.3](https://arxiv.org/abs/2111.11313) shows the limitation of a fixed tree degree cap for ordinary graphs. Here the width depends on the groups and the containment constraints have subgroup supports.

## Draft 6 · 17 December 2026

The earlier formal gaps in the histogram calculation and log expansion are closed. The new modules derive both histograms including the identities. Their equality now feeds directly into the separate witness theorem. The analytic proof treats the floor in each orbit count before bounding the two products. It gives an explicit finite constant, a big-O estimate and the growth dichotomy. The quantity compared in Lean is the log difference of the two products. The manuscript cancels the positive common factor when identifying this with the log inverse witness ratio.

The image rank is optimal as a function of rank alone, even among actions with a prescribed kernel identification. A subgroup-only example does not by itself establish this. A single marked vector can impose several character tests, and separate characters may also be probed. The construction with paired characters agrees for every union of supports below the width threshold. It works for each rank over sufficiently large prime fields. The proof also gives a different sharp bound on pure products.

A blanket assertion of sharpness at each prime for actions on these groups would fail. At exponent four the path data recover the binary relation spaces of the restricted characters. The resulting formula counts all forks. The finite checks compare 55,656 ordered kernel triples against full coloured trees. These are written arguments with regression tests.

The separate logarithmic test for kernel intersections is a different question. Optimality for the binary rows arising from actions remains open. The [literature comparison](PRIORITY.md) distinguishes the earlier project results from the present additions and records the limits of the search.
