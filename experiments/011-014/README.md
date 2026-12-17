# Reconstruction from two power maps in finite groups

**Working draft 5 · 17 December 2026** · [Joint paper](note.pdf) · [LaTeX](note.tex) · [Review responses](REVIEW.md) · [Verification log](verification.txt)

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

The paper supplies the degree-histogram calculation for the marker family, the reduction for unmatched presentations, the translation from group intersections to binary rows, Burnside enumeration, asymptotics and the final hierarchy. These steps have written proofs. The paper makes no claim that the image rank is optimal or that the hierarchy extends to all finite groups.

## Reproduce the checks

Keep both experiment directories in the same checkout. With elan, Python 3 and the pinned Mathlib revision, run from the repository root.

```sh
cd experiments/011/lean
lake exe cache get
lake env sh ../../011-014/verify.sh
```

[Joint.lean](Joint.lean) lists the imports in dependency order. [verify.sh](verify.sh) compiles them in an empty temporary output directory, replays the project modules, runs the ten Python scripts, then replays Joint with `leanchecker --fresh`. The fresh run also rechecks imported declarations and can be substantially slower. Set `FRESH=0` to omit that final pass. A replay checks Lean declarations. It does not establish that the definitions capture every informal claim.

## Rebuild the manuscript

From this directory, run `python3 assemble.py` and then `tectonic note.tex`. The script reads the two companion articles, incorporates their proofs into one document and writes the standalone LaTeX source. The checked-in source can also be compiled on its own. Change the companion sources or the assembly script before regenerating.

This is AI-assisted work. The two review rounds were also AI-assisted. No independent human peer review or priority determination is claimed.
