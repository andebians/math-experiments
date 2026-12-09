/-
A target for future work.  NOTHING IN THIS FILE IS PROVED.

`RationalCurveTarget` is a proposition (a definition of type `Prop`), not a theorem and not an
axiom; no theorem of the package refers to it.  It states the case of rational curves of the
classification of Section 4 of the note: a non-constant rational curve on the surface `W_A`,
given by rational functions `z`, `w` of one variable such that all functions
`(z - a_i) (w - conj a_i)` are squares, lies over a line or circle to which the set of anchors is
adapted.  For anchors that are not on a line this is the case of genus zero of Theorem 1.2(a) of
the note.  Unlike Theorem 1.2(a) it can be stated without the genus of a curve.  A proof along the
lines of the note needs the Riemann–Hurwitz formula for the maps `z` and `w` and the bound for
the number of multiple points of a curve on `ℙ¹ × ℙ¹` in terms of its bidegree (see
FORMALIZATION.md); the remaining steps are `FibreData.bidegree_one_of_le` and
`moebius_classification`.

This file imports Mathlib, `CrossDist/Moebius.lean` and `CrossDist/RealCircles.lean` only.
-/
import CrossDist.RealCircles

set_option autoImplicit false

open scoped ComplexConjugate

namespace CrossDist

namespace Roadmap

/-- NOT PROVED.  The classification of the rational curves on the distance surface of `n ≥ 8`
anchors: if `z`, `w` are rational functions, not both constant, and `(z - a_i) (w - conj a_i)`
is a square of a rational function for every `i`, then `w = M_Γ z` for a line or circle `Γ` to
which the set of anchors is adapted. -/
def RationalCurveTarget : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℂ), 8 ≤ n → Function.Injective a →
    ∀ z w : RatFunc ℂ,
      ¬ (∃ c d : ℂ, z = RatFunc.C c ∧ w = RatFunc.C d) →
      (∀ i, IsSquare ((z - RatFunc.C (a i)) * (w - RatFunc.C (conj (a i))))) →
      ∃ Γ : LineOrCircle, Γ.Adapted (Set.range a) ∧
        (RatFunc.C Γ.toMob.γ * z + RatFunc.C Γ.toMob.δ) * w =
          RatFunc.C Γ.toMob.α * z + RatFunc.C Γ.toMob.β

end Roadmap

end CrossDist
