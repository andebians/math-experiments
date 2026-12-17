# Experiment 011 · Lean verification

Lean proves both marker degree histograms, the individual witnesses, the closed witness products, their logarithmic expansion and the growth dichotomy. The Burnside enumeration has a written proof.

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
- [Histogram.lean](Histogram.lean), [AxisMass.lean](AxisMass.lean), [Pencil.lean](Pencil.lean) and [Degrees.lean](Degrees.lean) evaluate the neighbourhood counts.
- [DegreeFormula.lean](DegreeFormula.lean) proves both closed histograms. [Individual.lean](Individual.lean) applies them directly.
- [LogFactorial.lean](LogFactorial.lean), [LogJ.lean](LogJ.lean) and [LogPack.lean](LogPack.lean) bound the factorial, orbit count and products.
- [LogXY.lean](LogXY.lean) gives the finite estimate, [Expansion.lean](Expansion.lean) its asymptotic form and [Growth.lean](Growth.lean) the two growth cases.
