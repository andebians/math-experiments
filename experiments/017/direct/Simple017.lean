import Nonzero017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

structure SimplePole (x : K) (p : Pt) : Prop where
  nz : x ≠ 0
  ord : (valAt p).o x = -1
  away : ∀ q, q ≠ p → 0 ≤ (valAt q).o x

lemma SimplePole.moving {x : K} {p : Pt} (h : SimplePole x p) : ∀ c, constants C c ≠ x := by
  intro c e
  have t := scalar_value p c (fun z => h.nz (by rw [← e,z,map_zero]))
  rw [e] at t
  exact absurd (t.symm.trans h.ord) (by decide)

lemma SimplePole.shift {x : K} {p : Pt} (h : SimplePole x p) (c : ℂ) :
    SimplePole (x - constants C c) p := by
  have k (q : Pt) : min ((valAt q).o (x-constants C c)) 0 = min ((valAt q).o x) 0 :=
    common_poles h.moving c q
  refine ⟨shift_nonzero h.moving c,?_,?_⟩
  · have := k p
    have := h.ord
    omega
  · intro q n
    have := k q
    have := h.away q n
    omega

theorem SimplePole.flip {x : K} {p q : Pt} (h : SimplePole x p)
    (pos : 0 < (valAt q).o x) : SimplePole x⁻¹ q := by
  classical
  let T := (principalOnCurve C x).support
  have mp : p ∈ T := Finsupp.mem_support_iff.mpr (by
    change (valAt p).o x ≠ 0
    rw [h.ord];decide)
  have mq : q ∈ T := Finsupp.mem_support_iff.mpr (ne_of_gt pos)
  have n : q ≠ p := by intro e;rw [e,h.ord] at pos;omega
  let d := fun r : Pt => (if q = r then (1:ℤ) else 0) - (if p = r then 1 else 0)
  have lower (r) (_ : r ∈ T) : d r ≤ (valAt r).o x := by
    by_cases e : r = q
    · subst r;simp [d,Ne.symm n];omega
    by_cases b : r = p
    · subst r;simp [d,n,h.ord]
    simpa [d,Ne.symm e,Ne.symm b] using h.away r b
  have s : ∑ r ∈ T, d r = ∑ r ∈ T, (valAt r).o x := by
    have z : ∑ r ∈ T, (valAt r).o x = 0 := principal_degree C x h.nz
    simp [d,Finset.sum_sub_distrib,mp,mq,z]
  have eq := (Finset.sum_eq_sum_iff_of_le lower).mp s
  refine ⟨inv_ne_zero h.nz,?_,?_⟩
  · rw [LocalOrder.invO _ h.nz,← eq q mq]
    simp [d,Ne.symm n]
  intro r nr
  rw [LocalOrder.invO _ h.nz]
  by_cases m : r ∈ T
  · rw [← eq r m]
    simp [d,Ne.symm nr]
    split <;> decide
  · rw [outside_order m,neg_zero]
end Geometry017.Direct
