# experiment-017-lean

Math Experiments 017, *Curves of genus at most one on distance varieties: a formally verified classification* ([paper/note.pdf](paper/note.pdf)), version 1, 1 January 2027. The mathematics, the Lean files, the programs and the text were generated primarily by AI systems under human direction. No human expert has reviewed them.

Let `A` be a set of `n ≥ 8` points of the Euclidean plane and `X_A ⊂ ℂⁿ` its distance variety, the set of all `r` with `r_i² = (x - x_i)² + (y - y_i)²` for some `(x, y) ∈ ℂ²`. The package proves, in Lean 4 with Mathlib, the classification of the irreducible curves of geometric genus at most one on `X_A`.

## The theorems

The statements are in [DistanceCurves.lean](DistanceCurves.lean), namespace `DistanceCurves.Paper`. All definitions they use are in [DistanceCurves/Definitions.lean](DistanceCurves/Definitions.lean) (130 lines, importing only Mathlib); Theorem 2 also uses the smooth proper curves and their global differentials from [DistanceCurves/Generic/Statement.lean](DistanceCurves/Generic/Statement.lean).

| Article | Lean | Content |
|---|---|---|
| Theorem 1(a) | `theorem_1a` | `A` not on a line: an irreducible curve on `X_A` has genus at most one iff it lies over a line or circle to which `A` is adapted |
| | `theorem_1a_projection` | the point `(x, y)` over `r ∈ X_A` is unique |
| Theorem 1(b) | `theorem_1b`, `theorem_1b_count`, `theorem_1b_collinear` | `A` on a line: these curves are `2ⁿ` explicit lines |
| Theorem 1(c) | `theorem_1c` | no such curve if every line contains fewer than `n - 4` and every circle fewer than `n - 3` points of `A` |
| Theorem 2(a) | `theorem_2a`, `theorem_2_exists` | every finite extension of `ℂ(t)` is the function field of a smooth proper curve |
| Theorem 2(b) | `theorem_2b` | the geometric genus is the dimension of the space of global differentials on every such model |
| Theorem 2(c) | `theorem_2c` | genus at most one iff there is a nonzero derivation that preserves all valuation rings over `ℂ` |
| Theorem 3 | `theorem_3a`, `theorem_3b`, `theorem_3c` | curves over every line and circle exist, curves of genus at least two exist, and an example with eight points |

```lean
theorem theorem_1a (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P)
    (hA : ¬ Collinear ℝ (Set.range P)) (Z : AffineCurve n) (hZ : Z.points ⊆ distanceVariety P) :
    Z.geometricGenus ≤ 1 ↔
      ∃ Γ : LineOrCircle, Γ.Adapted (Set.range P) ∧ LiesOver P Z.points Γ.complexPoints
```

Here `AffineCurve n` is a prime ideal of `ℂ[X₁, …, Xₙ]` whose quotient has Krull dimension one. `Z.geometricGenus` is the dimension of the space of differentials of the first kind of its function field: those that are, at every valuation ring of this field that contains `ℂ`, sums of terms `f dg` with `f` and `g` in this ring. `Γ.Adapted A` says that the points of `A` outside the line `Γ` belong to `{p, σ p, q, σ q}` for some `p`, `q`, and that those outside the circle `Γ` belong to `{c, p, σ p}` with the centre `c` and some `p ≠ c`, where `σ` is the reflection or inversion.

All theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Not formalised: the comparison with the literature, the fact that eight cannot be replaced by seven, and the arithmetic consequences of the classification.

## What is new

The classification is Theorem 1.2 of [Rational Distances Between Two Planar Point Sets](https://certxiv.org/abs/certxiv:2612.00060v8) (Experiment 008). Part (b) is due to Vojta and Pasten. New are the formal verification of this theorem and, as far as we found, a part of the proof of the forward implication in (a): the transfer along fibres and the exclusion of quadratic relations. The count that precedes them is a special case of an inequality of Grivaux, Restrepo Velasquez and Rousseau, and the use of auxiliary polynomials follows Pasten and Henriksson. Theorem 2 is classical, and smooth proper models of function fields have been formalised in Lean before. So have classifications of curves of genus at most one on other surfaces. The article and [SOURCES.md](SOURCES.md) give the details. The literature search was limited, and no priority is claimed.

## Modules

| Module | Content |
|---|---|
| `Definitions` | curves in `ℂⁿ`, genus, distance variety, lines, circles, adapted sets |
| `Plane`, `Axis`, `Examples` | proofs of Theorems 1(a), (c), 1(b) and 3 from the results below |
| `Embedded` | function fields of curves in `ℂⁿ`; Nullstellensatz; dimension and transcendence degree |
| `Places` | differentials of the first kind and global differentials |
| `Line`, `DedekindSmooth`, `ModelExists` | the projective line, smoothness of Dedekind domains over `ℂ`, smooth proper models |
| `Steps` | the main intermediate statements of the article as they are printed there |
| `Supplements` | irreducible curves, lines and reflections compared with the usual notions; vector fields; genus of `ℂ(X)` |
| `Generic.Statement`, `Generic.Main` | the classification for a smooth proper curve with functions `r_i` |
| `Generic.LocalOrders`, `Generic.Degree` | orders at closed points; principal divisors have degree zero |
| `Generic.Differentials`, `Generic.GlobalForms`, `Generic.PoleOrders`, `Generic.Trace`, `Generic.Cubic` | genus at most one gives a nonzero global vector field, without the Riemann–Roch theorem |
| `Generic.Derivations` | points on a line |
| `Generic.Contact`, `Generic.Quadratic` | nine marked fibres, interpolation, the bilinear relation |
| `Generic.Moebius` | the count for Möbius maps, from Experiment 008 |
| `Generic.Converse` | adapted lines and circles give genus at most one |

[paper/companion.pdf](paper/companion.pdf) is a detailed proof that follows the files in `Generic` and names the Lean lemma for every step.

## Checking

```bash
sh tools/verify_lean.sh
```

fetches the Mathlib cache, builds the package (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), checks the axioms of the theorems and of every declaration of the package, and replays all its modules with `leanchecker`. Mathlib itself is not replayed. With the dependencies already in `.lake`, set `SKIP_FETCH=1`.

```bash
sh verify.sh
```

runs the three programs listed in `certxiv.json` (Python 3, standard library only). `checks/verify_1_lines_and_circles.py` computes the genus of the curves over given lines and circles by the Riemann–Hurwitz formula and compares it with the definition of an adapted set. `checks/verify_2_moebius_graphs.py` determines, for given sets of anchors, all Möbius maps with at most four places of odd order and compares them with the adapted lines and circles. Both test examples and prove nothing. `tools/audit_claims.py` compares the names and statements printed in the article and in this file with the Lean sources.

The PDF files are built with `tectonic`.

## Origin and licences

The modules in `DistanceCurves/Generic` were developed in [experiments/017/direct](https://github.com/andebians/math-experiments/tree/main/experiments/017/direct) of the archive Math Experiments, in about 90 small files. They are merged here. Declarations that the theorems do not use were left out, and three theorems were generalised without new arguments: `forward_general` does not assume that the points are not collinear, and `radical_vector` and `two_radicals_vector` name the vector field. The definitions `Fn`, `res`, `resForm`, `forms` and `genus` in `Generic.Statement` are adapted from [constantterm/gln](https://github.com/constantterm/gln) under the Apache License 2.0, see [LICENSE-gln](LICENSE-gln). `Generic.Moebius` is taken from the Lean package of Experiment 008.
