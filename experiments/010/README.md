# 010 · The hierarchy of simultaneous power maps on finite groups

**Current version, 22 December 2026:** [certxiv:2612.00066v3](https://certxiv.org/abs/certxiv:2612.00066v3), [PDF](https://certxiv.org/pdf/certxiv:2612.00066v3.pdf), bound to commit [6008ec7](https://github.com/andebians/experiment-010/tree/6008ec76ef003e3ede8a6bbd58136feb24bece09) of experiment-010. certXiv status: TCB-2 for the Python checks; the lower bound 2058 is conditional on the completeness of the GAP library SmallGrp. The automated AI review, which is not human peer review, gave 79 of 100. Revision 8 of the working paper and the notes are kept below unchanged.

**Revision 8** · [Paper (PDF)](paper.pdf) · [Source](paper.md) · [Referee questions and revision notes](referee.md)

Opened 12 December 2026 · [Experiment page](index.html) · [Research note](NOTE.md)

**Question.** Suppose every pair of integer exponents admits a common intertwining bijection between two finite groups. Can one bijection work for every exponent? The hierarchy was posed in [004](../004/note.tex), following the partition questions of Fernandes, Qureshi, Reis and Ribas, [On a class of combinatorial group invariants](https://arxiv.org/abs/2609.20516), §6.

**Theorem A.** Two groups of exponent 42 and order 3,402 match every single power map but fail exactly 98 of 861 pairs. This holds for both the central and inversion extensions. The bilinear construction recovers the order-486 example from [004](../004/note.tex) and gives a criterion for arbitrary lists at every dimension n ≥ 2. Run **python3 separation.py** for direct checks in dimensions two and three. With p = 7 and the added factor of order three, 54 pairs fail in dimension two (order 100,842). With GAP and SmallGrp, **gap -A -q -r -b --quitonbreak identify.g** identifies the base groups as (486,103) and (486,236). The implication from pairwise to simultaneous equivalence remains open.

**Theorem B.** For exponents with three distinct prime factors, each occurring once, a counterexample must have both commuting and noncommuting pairs of active points for every pair of colours. One cut and the size of one axis suffice when a face is complete or empty on active points. Run **python3 face.py** to check the counting step on 8,704 labelled examples. The [group check](coverage.py) reconstructs all 797 eligible faces across 498 of 607 groups. See the [counts by order](coverage.txt) and [instructions](extended.md).

**The mixed cases.** Of 109 groups with three mixed relations, 106 have a normal Sylow 7-subgroup. Theorems 5 and 3 together cover 77. Propositions C–E cover the rest. See [Section 9.4](paper.md), the [per-group results](mixed.txt) and [checker](mixed.py). This does not settle larger orders.

**Offline review.** Run **python3 replay.py** from this directory with Python 3.10+ to verify all manifest entries and recompute the Python comparisons from [stored exports](tables.tar.xz). The [reproduction notes](extended.md) distinguish this from independently checking the GAP inputs.

**Problem 6.3.** Section 9.2 counts the group types in each power class within the family of actions of a cyclic group of order six on elementary abelian 7-groups. Restricting the eigenvalues to primitive sixth roots gives arbitrarily large families of directly indecomposable examples.

**Companion note.** At order $288^n$ a single individual-power class contains at least $n+1$ distinct two-power classes. The note gives a four-variable test and explains how direct products amplify any strict adjacent step. A strict step from two to three remains open here.

**Prior work.** [004](../004/README.md) retains the examples, classification and original proofs. This experiment focuses on the hierarchy and reconstruction. The counting method is classical. No priority claim is made for the application or the explicit statistic.

**Reproduction.** Run **python3 check.py** here with Python 3.10+ and assertions enabled. The [checker](check.py) needs only the standard library. It constructs four cyclic instances, compares individual functional graphs for all exponent residues, evaluates the joint counts and checks their predicted distinctness up to 20 factors for the first pair. At order 288 expect 12 matching maps and scores 223488 and 202752. Check the [manifest](SHA256SUMS) with **shasum -a 256 -c SHA256SUMS**.

**Limitations.** AI-generated working arguments and finite checks. No independent review, Lean verification of the new arguments or comprehensive novelty audit.

## Sharp bound for squaring

At exponent 42 the smallest order where matching square graphs fail to force a common witness for all powers is 2,058. This computer-assisted conclusion depends on SmallGrp and PerfGrp. The [order-2,016 calculation](boundary.md) covers the gap between the census and Proposition 10. The 609 extension models include repetitions. See Appendix B of the [paper](paper.md).

## Exponent 42 census

[Theorem 7 and Appendix A](paper.md) cover all 74 isomorphism types of exponent 42 through order 335. Among 481 same-order comparisons, four individual fixed-point counts already separate 478. The other three pairs have order 294 and pass all powers with a single verified permutation per pair. See the [enumeration proof](census.md) and run **python3 census.py** for the [direct computation](census.py). This part has no GAP dependency.

[Theorem 9 and the extended census](extended.md) compare 607 groups through order 2,000. Exactly 87 of 14,089 comparisons pass squaring, and all 87 admit a simultaneous witness verified in GAP. [Proposition 10](small_square.py) exhibits groups of order 2,058 with matching square graphs and different cube graphs. Proposition 8 classifies all actions of a cyclic complement of order six on elementary abelian 7-groups up to simultaneous power equivalence.

The new [control](local_control.py) has 5,376 states, passes every exponent pair and satisfies the common-neighbour congruences. It fails a Sylow constraint. Run **python3 local_control.py** to check it.

## Exponent 42

[Nine tests](nine.md) suffice to decide whether every exponent pair admits a common witness when the group exponent divides 42. A control on 117 states passes every pair and fails a triple outside the class of groups. The finite group question remains open. Run **python3 nine.py** with assertions enabled to check the [residue classification, order-42 groups and control](nine.py). The proof of the reduction is informal and has not been independently reviewed.

## Group obstruction to the 117-state control

[Cycles and paths](cycles.md) rules out both control graphs as components at exponent 42, even with arbitrary nonempty classes of twins. It proves reconstruction using three pairs of primary projections when each class has at most one neighbouring class of each other colour in both reduced graphs. A counterexample at exponent 42 must therefore branch in at least one graph. The proof uses a published classification and has no independent review or Lean verification. Run **python3 cycles.py** for the [finite checks](cycles.py), including the contrasting example at exponent 30.

## First branching case

[Two neighbours of one colour](branches.md) gives a structural reduction at exponent 42 under a bound of two neighbouring classes per colour, and a sufficient reconstruction test when the attachment data are unique. [Examples](branch-check.md) cover a group of order 84 and two abstract systems with a repeated attachment. Run **python3 branches.py** with [nine.py](nine.py) alongside the [checker](branches.py). A group counterexample remains open. The general arguments are unreviewed and not formalised.

## Repeated attachments

[Path reconstruction](path-recovery.md) removes the unique-key hypothesis for exponent 42 under the two-neighbour bound when there is no element of order 42. Six tests suffice. The same argument handles triangle components with distinct size signatures and identical repeats as specified in Section 6. Run **python3 paths.py** with [branches.py](branches.py) and [nine.py](nine.py) alongside the [checker](paths.py). The examples have orders 84 and 168. The proof depends on the earlier branching argument and remains unreviewed.

## Repeated triangles

[Triangle reconstruction](triangles.md) removes the remaining signature condition at exponent 42. Under the two-neighbour bound in both groups, six pairs suffice even with elements of order 42. The proof uses a classification of simple groups and the preceding path and branching arguments. It is unreviewed and has no Lean verification. Run **python3 triangles.py** alongside branches.py and nine.py for [local checks](triangles.py) at orders 42, 84, 168 and 1344. Branching into three or more classes of one colour remains open.

## Beyond two neighbours

[Greatest neighbours](anchors.md) replaces the numerical bound by a neighbourhood inclusion condition and a local degree test on triangles. It proves that the outer contacts of four-family paths are complete on their participating vertices. The six-pair result now covers a family with arbitrarily many neighbouring classes. A separate two-pair argument handles complete odd contacts without the inclusion condition. The unrestricted case remains open. Run **python3 anchors.py** for [factor-based checks](anchors.py). The proof uses the preceding classification arguments and awaits independent review.

## Incomparable maximal neighbours

[Two linear systems](mixing.md) give a one-sided four-pair criterion at exponent 42. It covers products with arbitrarily many incomparable maximal neighbours of every colour and missing edges between every pair of colours. The comparison group need not have a known product structure. A separate two-pair argument handles a rank failure at order 882. Run **python3 mixing.py** with [anchors.py](anchors.py) for the [exact checks](mixing.py). The unrestricted case and independent proof review remain open.

## Removing the rank assumptions

[Conditional independence](entropy.md) uses three cuts and the odd weight matrix to recover joint class sizes. This different four-pair test covers all direct products of factors with at most two prime divisors each at total exponent 42, plus a family of directly indecomposable groups. Run **python3 entropy.py** for [exact checks](entropy.py) including a negative control of order 1764. The criterion is sufficient only. The unrestricted question and independent verification remain open.

## Dependent profiles

[Support reconstruction](supports.md) resolves the entropy control of order 1764 with two pairs and extends to arbitrary powers of the affine factors in that note. With any added factor of exponent dividing 21, [Theorem 6](paper.md) reduces the earlier four pairs to three. The proof uses missing edges to match support labels before conditioning. Run **python3 supports.py** with [entropy.py](entropy.py) for the [finite checks](supports.py). This is an unreviewed sufficient result. General exponent 42 remains open.

## Research manuscript

[Reconstructing power maps from exponent pairs](paper.pdf) · [Editable manuscript](paper.md). The reconstruction proofs are self-contained. The separate order-288 calculation remains in [the opening note](NOTE.md). [degree.py](degree.py) tests Theorem 5 and the nonconstant table of Section 7. [review_check.py](review_check.py) supplies the incidence checks from the [first technical review](review.md). This English research draft has no independent review or submission status. To typeset it on macOS, compile [render.swift](render.swift) with **swiftc render.swift -o render** and run **./render** in this directory. Quartz timestamps can change the PDF checksum on rebuilding.
