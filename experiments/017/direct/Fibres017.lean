import Proper017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

lemma scalar_value (p : ClosedPt C) (c : ℂ) (nc : c ≠ 0) :
    (actualOrder (smooth_dvr C) p).o (constants C c) = 0 := by
  have e := (map_ne_zero_iff _ (constants C).injective).mpr nc
  have h := (actual_mem (smooth_dvr C) p _).mp (scalar_stalk p c) e
  have k := (actual_mem (smooth_dvr C) p _).mp (scalar_stalk p c⁻¹)
  rw [map_inv₀] at k
  have u := k (inv_ne_zero e)
  rw [LocalOrder.invO _ e] at u
  omega

theorem principal_le_iff {f g : K} (nf : f ≠ 0) (ng : g ≠ 0) :
    (∀ p, principalOnCurve C g p ≤ principalOnCurve C f p) ↔
      ∃ c : ℂ, c ≠ 0 ∧ f = constants C c * g := by
  constructor
  · intro h
    have m (p : ClosedPt C) : inStalk C p (f/g) := by
      apply (actual_mem (smooth_dvr C) p _).mpr
      intro _
      rw [LocalOrder.divO _ nf ng]
      exact sub_nonneg.mpr (h p)
    obtain ⟨c,e⟩ := constant_of_all_stalks (C := C) (f/g) m
    refine ⟨c,fun z => div_ne_zero nf ng (by rw [← e,z,map_zero]),?_⟩
    rw [e,div_mul_cancel₀ _ ng]
  rintro ⟨c,nc,rfl⟩ p
  let L := actualOrder (smooth_dvr C) p
  change L.o g ≤ L.o (constants C c * g)
  rw [L.product ((map_ne_zero_iff _ (constants C).injective).mpr nc) ng,
    show L.o (constants C c) = 0 from scalar_value p c nc,zero_add]

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shift_moving {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) :
    ∀ b, constants C b ≠ f-constants C a := by
  intro b e
  apply h (b+a)
  rw [map_add,e,sub_add_cancel]

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shift_nonzero {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) :
    f - constants C a ≠ 0 := sub_ne_zero.mpr (h a).symm

theorem common_poles {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) (p : ClosedPt C) :
    min (principalOnCurve C (f-constants C a) p) 0 = min (principalOnCurve C f p) 0 := by
  by_cases z : a = 0
  · simp [z]
  let L := actualOrder (smooth_dvr C) p
  have nf : f ≠ 0 := fun e => h 0 (by rw [map_zero,e])
  have na := (map_ne_zero_iff _ (constants C).injective).mpr z
  have m : L.o (constants C a) = 0 := scalar_value p a z
  have u := L.triangle nf na (shift_nonzero h a)
  have v := L.triangle (shift_nonzero h a) (neg_ne_zero.mpr na)
    (by rw [sub_neg_eq_add,sub_add_cancel];exact nf)
  rw [L.neg,sub_neg_eq_add,sub_add_cancel] at v
  change min (L.o (f-constants C a)) 0 = min (L.o f) 0
  omega

theorem distinct_fibres {f : K} (h : ∀ c, constants C c ≠ f)
    (a b : ℂ) (p : ClosedPt C)
    (u : 0 < principalOnCurve C (f-constants C a) p)
    (v : 0 < principalOnCurve C (f-constants C b) p) : a = b := by
  by_contra ne
  let L := actualOrder (smooth_dvr C) p
  have nn := sub_ne_zero.mpr (Ne.symm ne)
  have e : (f-constants C a)-(f-constants C b) = constants C (b-a) := by rw [map_sub];ring
  have k := L.triangle (shift_nonzero h a) (shift_nonzero h b)
    (by rw [e];exact (map_ne_zero_iff _ (constants C).injective).mpr nn)
  rw [e,show L.o (constants C (b-a)) = 0 from scalar_value p _ nn] at k
  exact (not_lt.mpr k) (lt_min u v)

theorem every_fibre {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) :
    ∃ p : ClosedPt C, 0 < principalOnCurve C (f-constants C a) p :=
  zero_of_nonconstant _ (shift_moving h a)
end Geometry017.Direct
