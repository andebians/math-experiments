# Experiment 014 · Lean verification

Lean proves the two-power theorem for matched orders and the power-image width upper bound. Written proofs establish uniform sharpness for fixed labels, the pure-product improvement and the path criterion at exponent four. Unmatched presentations and the final hierarchy also have written proofs.

[Detailed proof](BoundedTrees.md) · [Finite examples](examples.txt) · [Manuscript](../note.tex)

[Combined build and formal scope](../../011-014/README.md) · [Revision history](../../011-014/REVIEW.md)

## Replay

From this directory in a checkout of the repository, use Lean 4.34.1 via elan and Python 3 with assertions enabled. Mathlib is pinned in the Lake files. Keep the sibling 011 directory in the checkout. The proof imports its PowerIncidence and DiagonalReduction modules.

```sh
lake exe cache get
lake env sh verify.sh
```

The script compiles the modules in dependency order in a temporary directory, runs leanchecker and repeats the finite examples. The examples require only the Python standard library.

## Main results

- [Complement.lean](Complement.lean) combines primary separation, exact colour recovery and extension to integer powers.
- [TreeSize.lean](TreeSize.lean) establishes finiteness and the vertex bound.
- [Reconstruction.md](Reconstruction.md) explains the full group argument.

- [TwoPowers.lean](TwoPowers.lean) proves the fixed-order theorem.
- [Uniform.lean](Uniform.lean) proves the rank bound.
- [PowerRank.lean](PowerRank.lean) proves the sharper power-image criterion.
- [PowerWidth.lean](PowerWidth.lean) proves the pruning lemma and the edge bound.

## Written refinements and tests

[check_sharpness.py](check_sharpness.py) compares the subgroup and paired-character constructions. [check_binary_paths.py](check_binary_paths.py) enumerates triples on three exponent-four groups. Both run under the standard verification script. Their general proofs are in [Sections 6.3–6.4](../note.pdf).
