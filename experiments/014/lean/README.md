# Experiment 014 · Lean verification

Lean proves the two-power theorem for matching coprime factor orders and the rank bound for subgroup constraints. The reduction without matched presentations and the hierarchy have written proofs.

[Detailed proof](BoundedTrees.md) · [Finite examples](examples.txt) · [Manuscript](../note.tex)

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
