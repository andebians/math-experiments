import Cotangent017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

/-- A rational differential which generates a lattice containing every regular differential. -/
def Covers (ω : Ω[K⁄ℂ]) : Prop :=
  ∀ p f, inStalk C p f → ∃ a, inStalk C p a ∧ a • ω = KaehlerDifferential.D ℂ K f

variable [SmoothOfRelativeDimension 1 C.hom]
def coordinate : Ω[K⁄ℂ] ≃ₗ[K] K :=
  LinearEquiv.ofRankEq _ _ ((generic_rank C).trans (Module.rank_self K).symm)

theorem vector_of_covers (ω : Ω[K⁄ℂ]) (nz : ω ≠ 0) (h : Covers C ω) :
    Nonempty (VectorField C) := by
  let e := coordinate C
  have ne : e ω ≠ 0 := (map_ne_zero_iff e e.injective).mpr nz
  let l := (e ω)⁻¹ • e.toLinearMap
  have u : l ω = 1 := inv_mul_cancel₀ ne
  let D := l.compDer (KaehlerDifferential.D ℂ K)
  have n : D ≠ 0 := by
    intro z
    have t : l = 0 := Derivation.liftKaehlerDifferential_unique l 0 (by
      rw [show l.compDer (KaehlerDifferential.D ℂ K) = 0 from z]
      ext x
      rfl)
    rw [t,LinearMap.zero_apply] at u
    exact zero_ne_one u
  refine ⟨⟨D,n,?_⟩⟩
  intro p f hf
  obtain ⟨a,ha,eq⟩ := h p f hf
  change inStalk C p (l (KaehlerDifferential.D ℂ K f))
  rw [← eq,map_smul,u,smul_eq_mul,mul_one]
  exact ha
end Geometry017.Direct
