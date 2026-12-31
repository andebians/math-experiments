import Glue017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem positive_derivative (p : Pt) (D : Derivation ℂ K K) (n : D ≠ 0) {t : K}
    (nt : t ≠ 0) (ot : 0 < (valAt p).o t) : D t ≠ 0 := by
  intro z
  have van (f : K) (m : (valAt p).atLeast f 0) : D f = 0 := by
    by_contra h
    have v := local_derivative_test p D t nt ot ((valAt p).o (D f) + 1)
      (by simp [z,LocalOrder.atLeast]) f m h
    omega
  apply n
  ext f
  change D f = 0
  by_cases hf : (valAt p).atLeast f 0
  · exact van f hf
  unfold LocalOrder.atLeast at hf
  push Not at hf
  have v := van f⁻¹ (fun _ => by rw [LocalOrder.invO _ hf.1];omega)
  simpa [Derivation.leibniz_inv,hf.1] using v

theorem parameter_derivation (p : Pt) {t : K} (nt : t ≠ 0) (ot : (valAt p).o t = 1) :
    ∃ D : Derivation ℂ K K, D t = 1 ∧ ∀ f, inStalk C p f → inStalk C p (D f) := by
  obtain ⟨D,n,h⟩ := normalized_derivation C t
  have pos : 0 < (valAt p).o t := by omega
  have one := h.resolve_left (positive_derivative p D n nt pos)
  refine ⟨D,one,(regular_iff p D t nt pos).mpr ?_⟩
  simp [ot,one,LocalOrder.atLeast,LocalOrder.one]

omit [IsProper C.hom] in
theorem diff_coordinate {t : K}
    (D : Derivation ℂ K K) (dt : D t = 1) (ω : Ω[K⁄ℂ]) :
    D.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ K t = ω := by
  have n : KaehlerDifferential.D ℂ K t ≠ 0 := by
    intro h
    have e := D.liftKaehlerDifferential_comp_D t
    rw [h,map_zero,dt] at e
    exact zero_ne_one e
  obtain ⟨a,e⟩ := differential_ratio (α := ω) n
  rw [← e,D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential_comp_D,
    dt,smul_eq_mul,mul_one]

theorem reg_iff_derivative (p : Pt) {t : K} (nt : t ≠ 0) (ot : (valAt p).o t = 1)
    (D : Derivation ℂ K K) (dt : D t = 1) (ω : Ω[K⁄ℂ]) :
    RegDiff C p ω ↔ inStalk C p (D.liftKaehlerDifferential ω) := by
  have h := (regular_iff p D t nt (by omega)).mpr
    (by simp [ot,dt,LocalOrder.atLeast,LocalOrder.one])
  constructor
  · rintro ⟨a,f,ha,hf,rfl⟩
    rw [D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential_comp_D,smul_eq_mul]
    exact (actual_mem (smooth_dvr C) p _).mpr ((valAt p).mul
      ((actual_mem (smooth_dvr C) p _).mp ha) ((actual_mem (smooth_dvr C) p _).mp (h f hf)))
  intro m
  exact ⟨_,t,m,(actual_mem (smooth_dvr C) p _).mpr (fun _ => by
    change 0 ≤ (valAt p).o t;omega),diff_coordinate (C := C) D dt ω⟩
end Geometry017.Direct
