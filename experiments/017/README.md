# 017 · Curves of genus at most one on distance varieties: a formally verified classification

[PDF](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Lean sources and checks](lean/README.md) · [Detailed proof along the Lean files](lean/paper/companion.pdf)

Andreas Bernhard · AI-generated version 1 · 1 January 2027. No independent human review. No priority claim is made.

## Question and reference

[Experiment 008](../008/) classifies the irreducible curves of geometric genus at most one on the distance variety X_A of a set A of at least eight points of the plane (Theorem 1.2 of [certxiv:2612.00060v8](https://certxiv.org/abs/certxiv:2612.00060v8)). Some steps of the proof were formally verified there, among them the final count for Möbius maps, but not the theorem itself. Can the whole theorem be stated and proved in Lean?

## Result

Yes. X_A ⊂ ℂⁿ is the set of all r with r_i² = (x − x_i)² + (y − y_i)² for some (x, y) ∈ ℂ², where (x_i, y_i) are the n ≥ 8 points of A. Lean 4 with Mathlib checks the following statements about irreducible curves in ℂⁿ, given by their prime ideals.

- **Theorem 1(a).** If A is not contained in a line, an irreducible curve on X_A has geometric genus at most one if and only if it lies over a real line or circle Γ to which A is adapted: the points of A outside the line Γ belong to at most two pairs of mirror images, or the points of A outside the circle Γ and different from its centre belong to at most one pair of inverse points.
- **Theorem 1(b).** If A is contained in a line, these curves are 2ⁿ explicit lines.
- **Theorem 1(c).** If no line contains n − 4 or more points of A and no circle n − 3 or more, there are no such curves.
- **Theorem 2.** Every finite extension of ℂ(t) is the function field of a smooth proper curve, and its genus, defined through its valuation rings, is the dimension of the space of global differentials on this curve. It is at most one if and only if there is a nonzero global vector field.
- **Theorem 3.** If A is not contained in a line, there are curves on X_A over every line and circle, and for n ≥ 8 also curves of genus at least two.

## Novelty and prior art

- Theorem 1 is Theorem 1.2 of Experiment 008. Part (b) is due to Vojta (2000) and Pasten (2012); the proof given here is theirs, written with a vector field.
- New as far as we found: the proof that in (a) there are no other curves. It works on the smooth model of the curve with a global vector field, nine marked fibres and interpolation by polynomials of low degree. It does not use the Riemann–Hurwitz formula or the singularities of the projected curve. Not all of its steps are new. The count of common marked values is a special case of an inequality of Grivaux, Restrepo Velasquez and Rousseau (2018) and is also in Henriksson (2026) and Experiment 008; auxiliary polynomials are used by Pasten (2017) and Henriksson.
- Theorem 2 is classical. Smooth proper models of function fields and the comparison of differentials have been formalised in Lean before.
- The main contribution is the formal verification. Curves of genus at most one have been treated in Lean before on other surfaces: Fermat surfaces (Alpöge and others), the perfect cuboid surface (Sato) and the surface of 3 × 3 magic squares of squares (Lavault). No earlier formal proof of Theorem 1 was found.

The literature search was limited; the sources and what was read of them are listed in [lean/SOURCES.md](lean/SOURCES.md).

## Verification status

- All theorems are proved in Lean 4 with Mathlib: [lean/DistanceCurves.lean](lean/DistanceCurves.lean), namespace `DistanceCurves.Paper`, with the definitions in [lean/DistanceCurves/Definitions.lean](lean/DistanceCurves/Definitions.lean). Standard axioms only; `leanchecker` replayed all modules of the package, not Mathlib itself.
- Two Python programs compute genera and Möbius maps for examples independently and agree with the definitions. They prove nothing.
- Not formalised: the comparison with the literature, the fact that eight cannot be replaced by seven (Experiment 008), and the arithmetic consequences.
- On 1 January 2027 an AI audit of an earlier state of the Lean files ([direct](direct/), commit [06136e92](https://github.com/andebians/math-experiments/commit/06136e928adc02de25a79b0b6cf343fd5c372c62068b02b66f752cca09dc1bbb)) found no error in the proof. Its main reservation was that the theorem was then proved only for an abstract smooth curve, without the passage from curves on X_A. This passage, the existence of the smooth model and the comparison of the genera are now part of the Lean proof.
- Two AI instances that had not written the article checked a draft of version 1. One compared the Lean statements with the article and found that they agree; it corrected two sentences on the scope of the verification and supplied a stronger form of Theorem 1(b). The other one rechecked the written proof and found it correct; one lemma lacked a hypothesis in its wording, and the sketch in Section 10.2 lacked three reasons. All points are corrected in version 1.

## Reproduction

Needs Python 3, and for Lean [elan](https://github.com/leanprover/elan) and Git. Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The PDF files are built with Tectonic.

```sh
cd lean
sh verify.sh
sh tools/verify_lean.sh
```

The directory [lean](lean/) is a copy of [andebians/experiment-017-lean](https://github.com/andebians/experiment-017-lean) at commit `5f773957b29549070574b1dab3286946fb77b624`.

## Development files

- [direct](direct/) holds the files in which the proof for a smooth proper curve was developed, with notes on the intermediate steps. The finished package merges them.
- [formulation](formulation/) is the first formulation of the two statements for a smooth proper curve, with eight supporting lemmas.

## Publication on certXiv

Version 1 is published as [certxiv:2701.00006v1](https://certxiv.org/abs/certxiv:2701.00006v1) (1 January 2027), bound to commit `5f77395` of the Lean repository. certXiv's own Lean replay of this commit passed (TCB-0). The automated review there by GPT-6.3 Astra, which is not human peer review, gave 86 of 100 (1 January 2027) and found no substantive defect in the classification argument. Its points concern the presentation: the remark on Faltings's theorem in the introduction omits the step to a number field, Proposition 7.1 is printed as one implication while Lean proves the equivalence, the comparison with the inequality of Grivaux, Restrepo Velasquez and Rousseau is not spelled out, and the results of the two test programs are not stated in the article.

## Revision history

- Version 1, 1 January 2027.
