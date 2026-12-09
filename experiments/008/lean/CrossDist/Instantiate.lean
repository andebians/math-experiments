/-
Instantiation of the component `Lang` of the announced statement
`UniformBombieriLang.Statement` at the field of complex numbers and the field of rational
numbers.

The statement is imported, unmodified, from the pinned mirror (see `lakefile.toml`).  Nothing
in this file uses the declaration `UniformBombieriLang.statement` (which is `sorry` upstream):
the component only occurs as a hypothesis `h`.

Since revision 3 the hypothesis of `rational_cover` is the component
`UniformBombieriLang.UniformPoints.PointBounds.Lang`, which is all that the proof uses, and no
longer the whole conjunction `UniformBombieriLang.Statement`; `lang_of_statement` records that
it is a component of the announced statement.
-/
import Statements.UniformBombieriLang

set_option autoImplicit false

open MvPolynomial IntermediateField Set
open UniformBombieriLang UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

namespace CrossDist

/-- The points of `X` all of whose coordinates are rational numbers. -/
def ratPoints {N : ℕ} (X : Set (Fin N → ℂ)) : Set (Fin N → ℂ) :=
  {x | x ∈ X ∧ ∀ i, ∃ q : ℚ, x i = (q : ℂ)}

/-- The second component of the announced statement (called `Lang` upstream), read at the
algebraically closed field `ℂ`, the empty set of transcendentals and the smallest intermediate
field: the rational points of a subset `X` of `ℂ^N` cut out by polynomials of degree at most `σ`
(with `N ≤ σ`) are covered by at most `ack 23 (σ + 1)` irreducible closed subsets of `X`, none of
which dominates a positive-dimensional variety of general type. -/
theorem rational_cover (h : UniformBombieriLang.UniformPoints.PointBounds.Lang) {σ N : ℕ}
    (hN : N ≤ σ) (hσ : 1 ≤ σ) (X : Set (Fin N → ℂ)) (hX : CutOutInWeight σ X) :
    ∃ 𝒵 : Set (Set (Fin N → ℂ)), 𝒵.encard ≤ (ack 23 (σ + 1) : ℕ) ∧ ratPoints X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight (ack 23 (σ + 1)) Z ∧ ∀ e, ¬ Dominates e Z := by
  have hind : AlgebraicIndepOn ℚ id (∅ : Set ℂ) := by
    unfold AlgebraicIndepOn
    exact algebraicIndependent_empty_type
  have hrank : Module.rank (adjoin ℚ (∅ : Set ℂ)) (⊥ : IntermediateField (adjoin ℚ (∅ : Set ℂ)) ℂ)
      ≤ (σ : Cardinal) := by
    rw [IntermediateField.rank_bot]
    exact_mod_cast hσ
  obtain ⟨𝒵, hcard, hcov, hZ⟩ := h ℂ σ N hN ∅ hind ⊥ hrank X hX
  refine ⟨𝒵, hcard, ?_, hZ⟩
  intro x hx
  apply hcov
  refine ⟨hx.1, fun i => ?_⟩
  obtain ⟨q, hq⟩ := hx.2 i
  rw [hq]
  exact SubfieldClass.ratCast_mem _ q

/-- `Lang` is the second component of the announced statement `UniformBombieriLang.Statement`. -/
theorem lang_of_statement (hS : UniformBombieriLang.Statement) :
    UniformBombieriLang.UniformPoints.PointBounds.Lang :=
  hS.2.1

end CrossDist
