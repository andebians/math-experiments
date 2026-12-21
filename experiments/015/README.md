# 015 · Sharp degree bounds for fields of squared distances in complete bipartite configurations

[PDF](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Lean sources and replay](lean/README.md) · [Review of draft 1](reviews/Review-015-Claude.md)

Andreas Bernhard · AI-assisted working draft 3 · 21 December 2026. No independent human peer review. No priority claim is made. The finite checks do not prove the theorems.

## Question and reference

Suppose two sets each affinely span Euclidean r-space and all squared distances between the two sets are rational. Which field can the squared distances of the whole configuration generate? The question grew out of [Experiment 008](../008/) ([certxiv:2612.00060](https://certxiv.org/abs/certxiv:2612.00060)) on rational distances between two planar point sets; it does not resolve the seven-anchor question there.

## Result

Let δ(S) be the dimension of the space of polynomials of degree at most two vanishing on S.

- **Theorem 1.** If δ = 0 on one of the two sets, the field is ℚ. If δ = 1 on the first set, the field is a totally real number field of degree at most 1 + min(r, δ) with δ taken on the second set.
- **Theorem 2.** Conversely every totally real number field within this bound occurs, for finite sets.
- **Theorem 3.** If δ ≥ 2 on both sets there is no such bound: the field can contain transcendental numbers.
- **Theorem 4.** In the plane, two regular hexagons with integer cross-distances 7, 13 and 17 generate a quadratic field, and a family of such pairs gives infinitely many quadratic fields.
- Open: whether degree three occurs at ranks (5,4) with rational cross-distances themselves. The explicit cubic example of Section 9 cannot do it, by an obstruction modulo 16.

## Novelty and prior art

The full-rank case (δ = 0) is in essence the linear solution of metric unfolding by Schönemann (1970) and Gold (1973). The quadric condition is that of Bolker and Roth (1980) and Whiteley (1984) for bipartite frameworks; Connelly and Gortler, Connelly, Gortler and Theran, Maehara and Tokushige, Dixon, and Jackson and Owen are cited and compared in Section 1 of the paper. No statement matching Theorems 1 to 3 was identified in the material checked. The search was targeted and not exhaustive, and the full texts of Schönemann, Gold, Bolker and Roth, and Whiteley have not been read; the comparison rests on abstracts and secondary descriptions.

## Verification status

- **Theorem 1 is formally verified in Lean 4 with Mathlib, in full, for point sets**: `DistanceFields.Paper.theorem_1_part_1`, `theorem_1` and `theorem_1_euclidean` in [lean/DistanceFields.lean](lean/DistanceFields.lean). The statements depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The package was rebuilt and its nine modules replayed with `leanchecker` ([transcripts](lean/logs/README.md)); Mathlib itself was not replayed.
- Also in Lean: the real-root lemma for symmetric pencils (Lemma 3.2), and for the hexagon example the cross-values, their multiplicities and the irrationality of the internal squared distances.
- **Written proofs only:** Theorems 2 and 3, the explicit family of Section 6, the field, ranks and infinite family of Theorem 4, and the cubic example. Exact finite checks in [lean/checks](lean/checks) cover small cases of these; they prove nothing beyond the cases run.
- [Review of draft 1](reviews/Review-015-Claude.md) (AI, in German): no mathematical error found; major revisions of exposition, attribution and coverage requested, which drafts 2 and 3 carry out. Sections 3, 5 and 7, added in draft 2, have had no independent review. No human review.

## Limitations

The Lean theorems give the containment of the distance field in ℚ(t) and the conclusions of Theorem 1; the equality with ℚ(t) of Proposition 3.4 is on paper. The converse and the unboundedness result rest on written proofs. The literature comparison is incomplete as stated above.

## Reproduction

Needs [elan](https://github.com/leanprover/elan), Git, Python 3.10 or later (standard library only) and, for the paper, Tectonic. Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```sh
cd lean
sh verify.sh
tectonic ../note.tex
```

`verify.sh` runs the three Python checks, fetches the Mathlib build cache, builds the package, checks the axioms of the main statements and replays the package with `leanchecker`. The directory [lean](lean/) is a copy of the standalone repository `andebians/experiment-015-lean` at commit `3d733f9825236feaf28acaefe92d3163f8a1a2f5`, which is laid out for certXiv; that repository is private at the time of writing, and nothing has been submitted to certXiv.

## Revision history

- Draft 3, 21 December 2026: Theorem 1 formalised in full for point sets; Lean package split into modules; author line.
- Draft 2, 21 December 2026: total realness, the converse (Theorem 2), unboundedness (Theorem 3), attribution of the full-rank case, coverage table, answer to the review of draft 1.
- Draft 1, December 2026: degree bound, hexagon example, first Lean file.
