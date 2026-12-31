import Balance017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem simple_test (p : Pt) (u : K) (nu : u ≠ 0) (ou : (valAt p).o u = -1) :
    (∃ f : K, SimplePole f p) ↔ ∀ ell, ResidueRelations C ell → ell p u = 0 := by
  classical
  have h := interpolation_iff C {p} (fun _ => u)
  exact (simple_iff_solvable C p u nu ou).trans
    (by simpa only [Finset.sum_singleton] using h :
      atOne C p u ∈ solvable C ↔ ∀ ell, ResidueRelations C ell → ell p u = 0)

theorem obstruction_at (p : Pt) (h : ¬ ∃ f : K, SimplePole f p) :
    ∃ (ell : Pt → K →ₗ[ℂ] ℂ) (u : K), ResidueRelations C ell ∧
      u ≠ 0 ∧ (valAt p).o u = -1 ∧ ell p u ≠ 0 := by
  obtain ⟨t,n,o⟩ := (valAt p).param
  have ot : (valAt p).o t⁻¹ = -1 := by rw [LocalOrder.invO _ n,o]
  rw [simple_test C p _ (inv_ne_zero n) ot] at h
  push Not at h
  obtain ⟨ell,b,e⟩ := h
  exact ⟨ell,t⁻¹,b,inv_ne_zero n,ot,e⟩
end Geometry017.Direct
