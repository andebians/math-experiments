import Dual017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

theorem derivation_exists : ∃ D : Derivation ℂ K K, D ≠ 0 := by
  let e := coordinate C
  refine ⟨e.toLinearMap.compDer (KaehlerDifferential.D ℂ K),fun z => ?_⟩
  have t : e.toLinearMap = 0 := Derivation.liftKaehlerDifferential_unique _ _ (by
    rw [z]
    ext x
    rfl)
  have k : e.toLinearMap (e.symm 1) = 1 := e.apply_symm_apply 1
  rw [t,LinearMap.zero_apply] at k
  exact zero_ne_one k

theorem normalized_derivation (x : K) :
    ∃ D : Derivation ℂ K K, D ≠ 0 ∧ (D x = 0 ∨ D x = 1) := by
  obtain ⟨D,n⟩ := derivation_exists C
  by_cases h : D x = 0
  · exact ⟨D,n,.inl h⟩
  let E := (D x)⁻¹ • D
  have t : E x = 1 := inv_mul_cancel₀ h
  exact ⟨E,fun z => one_ne_zero (t.symm.trans (by rw [z];rfl)),.inr t⟩

theorem covers_nonzero [IsProper C.hom] (ω : Ω[K⁄ℂ]) (h : Covers C ω) : ω ≠ 0 := by
  intro zero
  obtain ⟨p⟩ := (curveDivisors C).nonempty
  let l := (coordinate C).toLinearMap
  let D := l.compDer (KaehlerDifferential.D ℂ K)
  have n : D ≠ 0 := by
    intro z
    have t : l = 0 := Derivation.liftKaehlerDifferential_unique _ _ (by
      rw [show l.compDer (KaehlerDifferential.D ℂ K) = 0 from z]
      ext x
      rfl)
    have k : l ((coordinate C).symm 1) = 1 := (coordinate C).apply_symm_apply 1
    rw [t,LinearMap.zero_apply] at k
    exact zero_ne_one k
  have van (f : K) (m : (valAt p).atLeast f 0) : D f = 0 := by
    obtain ⟨a,_,e⟩ := h p f ((actual_mem (smooth_dvr C) p f).mpr m)
    rw [zero,smul_zero] at e
    change l (KaehlerDifferential.D ℂ K f) = 0
    rw [← e,map_zero]
  apply n
  ext f
  change D f = 0
  by_cases hf : (valAt p).atLeast f 0
  · exact van f hf
  unfold LocalOrder.atLeast at hf
  push Not at hf
  have v := van f⁻¹ (fun _ => by rw [LocalOrder.invO _ hf.1];omega)
  simpa [Derivation.leibniz_inv,hf.1] using v
end Geometry017.Direct
