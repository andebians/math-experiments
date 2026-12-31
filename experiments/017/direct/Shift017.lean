import Simple017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem good_shifts {x : K} {b : Pt} (hx : SimplePole x b)
    (D : Derivation ℂ K K) (dx : D x = 0 ∨ D x = 1) (p q : Pt) (ne : q ≠ p) :
    ∃ y : K, SimplePole y q ∧ (valAt p).atLeast (D y) 0 := by
  have d : (valAt p).atLeast (D x) 0 := by
    rcases dx with h|h <;> simp [LocalOrder.atLeast,h,LocalOrder.one]
  by_cases e : q = b
  · subst q;exact ⟨x,hx,d⟩
  have m := (actual_mem (smooth_dvr C) q x).mpr (fun _ => hx.away q e)
  obtain ⟨a,ha⟩ := actual_residue (smooth_dvr C) q x m
  have k := hx.shift a
  have hy := k.flip (q := q) (ha k.nz)
  refine ⟨_,hy,?_⟩
  have t : (valAt p).atLeast ((x-constants C a)⁻¹) 0 := fun _ => hy.away p ne.symm
  have t2 := (valAt p).mul t t
  have da : D (constants C a) = 0 := D.map_algebraMap a
  rw [Derivation.leibniz_inv,map_sub,da,sub_zero,smul_eq_mul,neg_mul,pow_two]
  intro h
  rw [LocalOrder.neg]
  exact (valAt p).mul t2 d (neg_ne_zero.mp h)

theorem good_powers {x : K} {b : Pt} (hx : SimplePole x b)
    (D : Derivation ℂ K K) (dx : D x = 0 ∨ D x = 1) (p q : Pt) (ne : q ≠ p) (n : ℕ) :
    ∃ y : K, y ≠ 0 ∧ (valAt q).o y = -(n:ℤ) ∧
      (∀ r, r ≠ q → 0 ≤ (valAt r).o y) ∧ (valAt p).atLeast (D y) 0 := by
  obtain ⟨y,h,dy⟩ := good_shifts hx D dx p q ne
  have a (r : Pt) (m : r ≠ q) (i : ℕ) : 0 ≤ (valAt r).o (y^i) := by
    rw [ord_power h.nz]
    exact mul_nonneg (by positivity) (h.away r m)
  refine ⟨y^n,pow_ne_zero _ h.nz,by rw [ord_power h.nz,h.ord,mul_neg_one],
    fun r m => a r m n,?_⟩
  rw [Derivation.leibniz_pow,smul_eq_mul,← Nat.cast_smul_eq_nsmul ℂ]
  exact scale_order p (n:ℂ) ((valAt p).mul (fun _ => a p ne.symm (n-1)) dy)
end Geometry017.Direct
