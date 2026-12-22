# Reconstruction from two power maps in finite groups

**Current version, 22 December 2026:** [certxiv:2612.00126v3](https://certxiv.org/abs/certxiv:2612.00126v3) (joint article of Experiments 011 and 014), [PDF](https://certxiv.org/pdf/certxiv:2612.00126v3.pdf), bound to commit [478c5f2](https://github.com/andebians/experiment-011-lean/tree/478c5f21d7e658744291f7eddbee1d1170b32957) of experiment-011-lean. certXiv status: TCB-0; the article lists which results are checked in Lean and which are proved in the text only. The automated AI review, which is not human peer review, gave 77 of 100. Working draft 6 and its records are kept below unchanged.

**Working draft 6 · 17 December 2026** · [Joint paper](note.pdf) · [LaTeX](note.tex) · [Revision record](REVIEW.md) · [Literature comparison](PRIORITY.md) · [Verification log](verification.txt)

Can two powers determine the existence of one bijection preserving every power? For finite split extensions with abelian factors of coprime orders, the radicals of the two factor orders suffice when those orders match. The output bijection may differ from the input. Without matched presentations the theorem uses agreement for every pair, with a different witness allowed for each pair.

The marker family separates this condition from agreement for each power separately. The paper combines the results of [014](../014/) and [011](../011/), including the count of all witnesses. These three PDFs describe the same research. The two shorter PDFs are companion versions.

## Which claims have Lean proofs?

| Claim | Entry point | Scope |
| --- | --- | --- |
| Two radical powers suffice | [Reconstruction.twoPowers](../014/lean/TwoPowers.lean) | Matching factor orders and coprime finite abelian factors. No kernel isomorphism is assumed. |
| Branching bounded by the rank of the power image | [TreeTests.powerRankComplement](../014/lean/PowerRank.lean) | Matched primary products, common colours and subgroup containment preimages. Width zero uses height one. |
| Number of vertices | [TreeTests.thinVertices](../014/lean/PowerWidth.lean) | The proved edge bound gives the vertex bound by adding one. Marks have no edge cost. |
| Each individual power has a witness | [Single.individual](../011/lean/OnePower.lean) | Finite groups killed by the product of two distinct primes, with matching histograms on the two axes. The exponent is an integer. |
| Exact pair and all-power witness counts | [MarkerColumns.closedCount](../011/lean/ClosedCount.lean) | Faithful diagonal actions, distinct markers on each side, prime q greater than three and fewer than q target markers. The unit representatives are explicit inputs. |
| Evaluation of the two class lists | [LeftCount](../011/lean/LeftCount.lean), [RightCount](../011/lean/RightCount.lean), [LineSizes](../011/lean/LineSizes.lean) | Includes isolated classes and coincident line sizes. |
| Marker histograms and individual witnesses | [DegreeFormula](../011/lean/DegreeFormula.lean), [Individual](../011/lean/Individual.lean) | Equal marker cardinality and two distinct markers on each side, with faithful diagonal actions. Includes all integer powers. |
| Finite log error and expansion | [LogXY](../011/lean/LogXY.lean), [Expansion](../011/lean/Expansion.lean) | Positive unit orders, q > m ≥ 3. The finite estimate holds for every Q ≥ 2 and allows floors. |
| Growth and equality | [Growth](../011/lean/Growth.lean) | Positive weighted leading coefficient gives Θ for the log difference. Two zero coefficients give identical products. A witness ratio requires a positive common incidence factor. |

## What width is necessary?

For fixed colour labels, write a for the larger rank of the primary power images. Width counts children at a nonroot vertex. Arbitrarily many containment requirements can share that vertex.

| Class | Sufficient width | Matching lower bound |
| --- | --- | --- |
| Arbitrary subgroup conditions | a | Every prime, allowing the elementary summand to grow |
| Fixed subgroups of coprime actions | a | Every a ≥ 1 at all sufficiently large primes, already on a product of **a** cyclic factors of order r² and one of order r |
| Pure product of **a** cyclic factors of order r², a ≥ 1 | max(1, a − 1) | All sufficiently large primes for each a |
| Fixed subgroups of coprime actions at exponent four | 1 | Every abelian complement of exponent four. At exponent two width zero suffices. |

At every odd prime, width two is optimal for the product of two cyclic groups of order r² with one of order r, and for the pure product of three cyclic groups of order r². At prime two these same action classes need only paths.

The lower bounds, pure-product improvement and binary theorem have written proofs in Sections 6.3–6.4. See [the test guide](../014/lean/BoundedTrees.md) for the finite checks. The pure and mixed classes differ even at equal image rank. No conclusion about a free change of labels follows from these lower bounds.

The unmatched presentation reduction, translation to binary rows, Burnside enumeration, cancellation of the common incidence factor and assembly of the hierarchy also use written arguments. The hierarchy is restricted to the stated coprime split class.

## Reproduce the checks

Keep both experiment directories in the same checkout. With elan, Python 3 and the pinned Mathlib revision, run from the repository root.

```sh
cd experiments/011/lean
lake exe cache get
lake env sh ../../011-014/verify.sh
```

[Joint.lean](Joint.lean) lists the imports in dependency order. [verify.sh](verify.sh) compiles them in an empty temporary output directory, replays the project modules, runs the twelve Python scripts, then replays Joint with `leanchecker --fresh`. The fresh run also rechecks imported declarations and can be substantially slower. Set `FRESH=0` to omit that final pass. A replay checks Lean declarations. It does not establish that the definitions capture every informal claim.

## Rebuild the manuscript

From this directory, run `python3 assemble.py` and then `tectonic note.tex`. The script reads the two companion articles, incorporates their proofs into one document and writes the standalone LaTeX source. The checked-in source can also be compiled on its own. Change the companion sources or the assembly script before regenerating.

This is AI-assisted work. The two review rounds were also AI-assisted. No independent human peer review or priority determination is claimed.
