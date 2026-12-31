import Alternative017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
local notation "d" => KaehlerDifferential.D ℂ K

/-- A residue functional annihilates regular multiples of exact regular forms. -/
def KillsRegular (p : Pt) (R : Ω[K⁄ℂ] →ₗ[ℂ] ℂ) : Prop :=
  ∀ a f : K, inStalk C p a → inStalk C p f → R (a • d f) = 0

omit [IsProper C.hom] in
lemma differential_ratio {α β : Ω[K⁄ℂ]} (nb : β ≠ 0) :
    ∃ a : K, a • β = α := by
  let e := coordinate C
  refine ⟨e α / e β,e.injective ?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ((map_ne_zero_iff e e.injective).mpr nb)]

theorem detect_covers (p : Pt) (u : K) (nu : u ≠ 0) (ou : (valAt p).o u = -1)
    (R : Ω[K⁄ℂ] →ₗ[ℂ] ℂ) (reg : KillsRegular p R)
    (ω : Ω[K⁄ℂ]) (det : R (u • ω) ≠ 0) (f : K) (mf : inStalk C p f) :
    ∃ a : K, inStalk C p a ∧ a • ω = d f := by
  by_cases z : d f = 0
  · refine ⟨0,?_,by simp [z]⟩
    simpa using scalar_stalk p 0
  obtain ⟨a,e⟩ := differential_ratio (α := ω) z
  have na : a ≠ 0 := by
    intro h
    apply det
    simp [← e,h]
  have bound : (valAt p).o a ≤ 0 := by
    by_contra! h
    have m : inStalk C p (u*a) := by
      apply (actual_mem (smooth_dvr C) p _).mpr
      intro _
      change 0 ≤ (valAt p).o (u*a)
      rw [LocalOrder.product _ nu na,ou]
      omega
    apply det
    rw [← e,← mul_smul]
    exact reg _ _ m mf
  refine ⟨a⁻¹,?_,by rw [← e,inv_smul_smul₀ na]⟩
  apply (actual_mem (smooth_dvr C) p _).mpr
  intro _
  change 0 ≤ (valAt p).o a⁻¹
  rw [LocalOrder.invO _ na]
  omega
end Geometry017.Direct
