# Experiment 011 · Lean verification

Lean proves the general class product, the normalised row count and the bound on the fraction of all-power witnesses. The explicit identification and sizes of the marker classes still use written arguments.

[Detailed proof](WitnessCounts.md) · [Finite examples](examples.txt) · [Manuscript](../note.tex)

## Replay

From this directory in a checkout of the repository, use Lean 4.34.1 via elan and Python 3 with assertions enabled. Mathlib is pinned in the Lake files.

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
