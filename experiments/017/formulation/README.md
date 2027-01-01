# 017 · First formulation of the classification

**Development record.** This directory holds the first formulation of the two statements for a smooth proper curve (29 December 2026), with eight supporting lemmas. This file describes that stage. The theorem has since been proved in full, for irreducible curves on the distance variety; see the [experiment README](../README.md) and the package in [../lean](../lean/).

Can constantterm/gln close the gap in Experiment 008?

**Status · 1 January 2027.** [classification_complete](../direct/Complete017.lean) proves both equivalences of Theorem 1.2 from [008](../../008/) for function fields of smooth proper curves under the [presentation and lift hypotheses](../direct/Geometry017.lean). The [differential proof](../direct/Disc.md) uses global vector fields and interpolation on fibres, then reuses the Möbius count from 008.

**Audit.** Claude reported “verified with caveats” for [06136e92](https://github.com/andebians/math-experiments/commit/06136e928adc02de25a79b0b6cf343fd5c372c62068b02b66f752cca09dc1bbb). The clean build and kernel replay of all 98 project modules passed according to the audit. Mathlib itself was not replayed. The [axiom report](../direct/CompleteAudit.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.

**The gap at this stage.** The passage from an irreducible curve in the distance variety X_A to this formulation was still outside Lean. It required formalizing X_A, constructing a smooth proper model, comparing genera and relating containment of the projected curve to the generic-point equation. All of this is now in [../lean](../lean/).

### Original formulation and supporting lemmas

[Statements](Geometry017.lean) · [Genus](Geometry017/Genus.lean) · [Proofs](Geometry017/Distances.lean) · [Audit](Audit.lean) · [Output](Audit.txt) · [License for the extract](LICENSE-gln)

This is a formalization experiment based on earlier work. No new classification result is claimed. No independent human review is recorded.

## 1 · What was missing

[008](https://github.com/andebians/math-experiments/tree/main/experiments/008) already has polynomial reconstruction over the complex numbers in DistanceVariety, an adapted-locus test in Moebius, and results including FibreData.bidegree_one_of_le and moebius_classification. Roadmap.RationalCurveTarget asks for a forward implication over rational functions. It cannot quantify over curves of genus one. The count in CurveCombinatorics assumes geometric inequalities. Nothing here rechecks the whole of 008.

## 2 · Compatibility

| Need | Assessment |
| --- | --- |
| Smooth proper integral curves and their function fields | Mathlib supplies the ingredients. Model is a scheme over the complex numbers. Integrality is a typeclass argument. PresentsCurve requires properness and smoothness of relative dimension one. |
| A genus usable over the complex numbers | The SectionsAndComplements construction in [Challenge.lean](https://github.com/constantterm/gln/blob/main/Challenge.lean#L29401-L29439) works over any field. It takes the dimension of compatible Kähler differentials on affine opens. This is the intended invariant on smooth proper curves. No comparison theorem with another definition of genus is assumed or proved. |
| Adapted real lines and circles | Reuse the equations of 008, including its exceptional points. The line or circle is real even when the generic point is complex. |
| Normalization, ramification and singularity estimates | No ready-to-use chain from the inspected gln interface to the exact 008 hypotheses was identified. This is a limited interface audit, not an exhaustive search of gln. |

## 3 · Isolation

Geometry017/Genus.lean extracts the definitions Fn through genus, changes imports and namespace and drops unrelated declarations. It uses the Lean 4.33.1 and Mathlib revision of 008. No gln build, number-field assumptions, announced statements or conjectures are dependencies. Geometry017/Distances.lean takes LineOrCircle through Adapted from 008's CrossDist/Moebius.lean in a fresh namespace. These are local copies, so a future combined build should share one definition. See LICENSE-gln for the extracted material.

## 4 · What the statements mean

Read Geometry017.lean starting at PresentsCurve. Classification is the conjunction of PartA and PartB. All three are definitions of propositions, with no assumption that they are true.

For an irreducible curve Z of distance vectors, take a smooth proper model C of its function field. The coordinate functions r generate that field over the constants. Conversely the closure of the image of the rational map given by r is intended to recover Z. A nonconstant coordinate excludes a point. Generation excludes using a higher cover with a different genus. This correspondence, including existence of the model and agreement of genera, is now proved in [../lean](../lean/).

* **A.** Three noncollinear anchors determine x and y by subtracting squared distances and solving two linear equations. The statement equates genus at most one with the generic point satisfying the complexified equation of an adapted line or circle. For an irreducible image, a polynomial identity at its generic point expresses containment of the closure.
* **B.** After horizontal alignment the corresponding equations determine x and q = y². Requiring y in the field would be stronger. For instance a variable q need not have a rational square root. The statement equates genus at most one with membership in a signed line. The separate line_count theorem counts these candidate lines even over the complex numbers. It does not classify all low-genus curves.

## 5 · Supporting results in the original Lean package

| Declaration | Conclusion |
| --- | --- |
| lift_unique, projection_unique | Uniqueness of both projected coordinates, first over a field of characteristic zero and then for the actual function field and real anchor hypothesis |
| axis_unique | Two distinct horizontal anchors determine x and q uniquely |
| signed_iff, signed_iff_zero | Signed form is equivalent to a lift on the axis and, for two distinct anchors, to q vanishing |
| signed_iff_line | The signed formula describes exactly the union of the parametrized lines |
| line_injective, line_count | Distinct sign patterns give different subsets, hence exactly 2^n lines for any two distinct anchors among the n |

The line count uses a test parameter one unit away from the anchor whose sign is being compared. Uniqueness forces the same parameter on both lines. Equality then forces equality of that sign.

**Later results.** The plan at this stage was to compute the genus of the projective line and to transport it to the function field of a signed line. The reverse implication of B was proved differently, in [Converse017](../direct/Converse017.lean), by showing that every global differential vanishes at the poles of x. The forward direction of B is in [Trace017](../direct/Trace017.lean) and both directions of A are in [Circle017](../direct/Circle017.lean) and [Complete017](../direct/Complete017.lean).

## Reproduction

For the classification proof, follow the [direct package instructions](../direct/README.md#reproduction). The commands below cover the original formulation.

With elan installed, run from the [Lean project directory](.).

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The recorded check used the Lean compiler directly with the pinned Mathlib build cache on LEAN_PATH. Audit.lean prints the targets and the dependencies of each proof. The audit is not independent validation of the choice of definitions.

### Source fingerprints (SHA-256)

```
7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d  Challenge.lean
6f87d2b16aec23b99571c1c44e5e603ca68e0d90a05c165354b7fda9a1e9196a  note.tex
cb48cfce1d00792e609ad847d77683fd04f58389ae7023c1b62e8e03f7a200c0  Moebius.lean
```
