# Experiment 011 · Lean verification

Lean proves the closed witness count with the X and Y multiplicities and the general individual-power lemma. The degree histograms for this family, the orbit enumeration and the asymptotics have written proofs.

[Detailed proof](WitnessCounts.md) · [Finite examples](examples.txt) · [Manuscript](../note.tex)

[Combined build and formal scope](../../011-014/README.md) · [Revision history](../../011-014/REVIEW.md)

## Replay

From this directory in a checkout of the repository, use Lean 4.34.1 via elan and Python 3 with assertions enabled. Mathlib is pinned in the Lake files. Keep the sibling 014 directory for the reconstruction and lift modules.

```sh
lake exe cache get
lake env sh verify.sh
```

The script compiles the modules in dependency order in a temporary directory, runs leanchecker and repeats the finite examples. The examples require only the Python standard library.

## Main results

- [AffineIso.lean](AffineIso.lean) proves the classification for the supplied diagonal actions.
- [PowerOrbits.lean](PowerOrbits.lean) gives the product over actual neighbourhood classes.
- [RowCount.lean](RowCount.lean) counts normalised transversal matchings with their orientation.
- [Abundance.lean](Abundance.lean) proves the fraction bound by an injection independent of the explicit size formulas.

- [WholeCount.lean](WholeCount.lean) combines the geometric and permutation counts.
- [ClosedCount.lean](ClosedCount.lean) gives the two explicit products.
- [OnePower.lean](OnePower.lean) derives separate witnesses from the two degree histograms.
