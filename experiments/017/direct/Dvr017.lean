import AxisOnCurve
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open WithZero AlgebraicGeometry
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

def dvrOrder : LocalOrder K where
  o f := WithZero.log (Ring.ordFrac R f)
  product := by
    intro f g h k
    rw [map_mul,log_mul ((map_ne_zero _).mpr h) ((map_ne_zero _).mpr k)]
  triangle := by
    intro f g h k e
    have neg : Ring.ordFrac R (-g) = Ring.ordFrac R g := by
      have a := map_mul (Ring.ordFrac R) (-g) (-g)
      rw [neg_mul_neg,map_mul] at a
      have t := congrArg WithZero.log a
      have u : Ring.ordFrac R g ≠ 0 := (map_ne_zero _).mpr k
      have v : Ring.ordFrac R (-g) ≠ 0 := (map_ne_zero _).mpr (neg_ne_zero.mpr k)
      rw [log_mul u u,log_mul v v] at t
      have e' : WithZero.log (Ring.ordFrac R (-g)) = WithZero.log (Ring.ordFrac R g) := by omega
      exact (exp_log v).symm.trans ((congrArg WithZero.exp e').trans (exp_log u))
    have a := Ring.ordFrac_add (R := R) f (-g) (by rwa [← sub_eq_add_neg])
    rw [neg,← sub_eq_add_neg] at a
    rw [min_le_iff,log_le_log ((map_ne_zero _).mpr h) ((map_ne_zero _).mpr e),
      log_le_log ((map_ne_zero _).mpr k) ((map_ne_zero _).mpr e)]
    exact min_le_iff.mp a
  param := by
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
    exact ⟨algebraMap R K t,(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero,
      by rw [Ring.ordFrac_irreducible ht,log_exp]⟩

theorem dvr_mem (f : K) :
    (∃ a : R, algebraMap R K a = f) ↔ (dvrOrder R K).atLeast f 0 := by
  constructor
  · rintro ⟨a,rfl⟩ h
    change 0 ≤ WithZero.log (Ring.ordFrac R (algebraMap R K a))
    rw [← log_one, log_le_log one_ne_zero ((map_ne_zero _).mpr h)]
    exact Ring.ordFrac_ge_one_of_ne_zero (fun e => h (by simp [e]))
  intro h
  by_cases e : f = 0
  · exact ⟨0,by simp [e]⟩
  have k : 1 ≤ Ring.ordFrac R f := (log_le_log one_ne_zero ((map_ne_zero _).mpr e)).mp
    (by rw [log_one];exact h e)
  rw [Ring.ordFrac_eq_valuation_inv] at k
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  by_contra! lt
  exact (not_lt.mpr k) (inv_lt_one_of_one_lt₀ lt)

theorem dvr_unit {a : R} (u : IsUnit a) :
    (dvrOrder R K).o (algebraMap R K a) = 0 := by
  change WithZero.log (Ring.ordFrac R _) = 0
  rw [Ring.ordFrac_of_isUnit u,log_one]

end Geometry017.Direct
