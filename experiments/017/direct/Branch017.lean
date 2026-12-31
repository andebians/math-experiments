import Quadratic017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField} {n : ℕ}

theorem square_model (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n) :
    ∃ z : K, Sole p n z ∧ z^2 ∈ polynomials x := by
  have h := sy.pow 2
  obtain ⟨a,ma,b,mb,e,t⟩ := reduce_quadratic sx sy m (2*n) le_rfl _ h.away
    (fun _ => h.ord.ge)
  let c : ℂ := 2⁻¹
  let z := y-c • b
  have bz := scale_order p c t
  have nz : z ≠ 0 := by
    intro v
    have ex : y = c • b := sub_eq_zero.mp v
    rw [← ex] at bz
    have := bz sy.nz
    have := sy.ord
    omega
  have oz : (valAt p).o z = -(n:ℤ) := by
    by_cases u : c • b = 0
    · simpa [z,u] using sy.ord
    have a := (valAt p).triangle sy.nz u nz
    have k := (valAt p).triangle nz (neg_ne_zero.mpr u)
      (by rw [sub_neg_eq_add];unfold z;rw [sub_add_cancel];exact sy.nz)
    rw [LocalOrder.neg,sub_neg_eq_add,show z+c • b = y from sub_add_cancel _ _] at k
    change min _ _ ≤ (valAt p).o z at a
    have := bz u
    have := sy.ord
    omega
  have ab : Away p b := by
    intro q ne
    obtain ⟨d,w⟩ := value_of_regular q (sx.away q ne)
    obtain ⟨_,u,_⟩ := poly_value w w mb
    exact u.reg
  refine ⟨z,⟨nz,oz,sy.away.subscale ab c⟩,?_⟩
  let A := polynomials x
  have k : constants C c ∈ A := A.algebraMap_mem c
  have eq : z^2 = a+(constants C c*b)^2 := by
    change (y-constants C c*b)^2 = _
    unfold c
    rw [map_inv₀,map_ofNat]
    linear_combination e
  rw [eq]
  exact A.add_mem ma (A.pow_mem (A.mul_mem k mb) 2)

lemma two_zeros (sx : Sole p 2 x) (q : Pt) (hq : 2 ≤ (valAt q).o x) :
    (valAt q).o x = 2 ∧ ∀ r, 0 < (valAt r).o x → r = q := by
  classical
  let T := (principalOnCurve C x).support
  have m : q ∈ T := Finsupp.mem_support_iff.mpr (show (valAt q).o x ≠ 0 by omega)
  have u : ∑ r ∈ T, zeros x r ≤ 2 := by
    apply (zeros_le_poles (C := C) x sx.nz).trans
    change ∑ r ∈ T, poles x r ≤ 2
    rw [Finset.sum_eq_single p]
    · simp [poles,sx.ord]
    · intro r _ e
      have k := sx.away r e sx.nz
      unfold poles
      omega
    intro hp
    have a := outside_order (f := x) (p := p) hp
    have := sx.ord
    omega
  have l := (Finset.single_le_sum (f := fun i => zeros x i) (fun _ _ => Nat.zero_le _) m).trans u
  constructor
  · unfold zeros at l
    omega
  intro r v
  by_contra e
  have b : r ∈ T := Finsupp.mem_support_iff.mpr (ne_of_gt v)
  have a : ({r,q} : Finset Pt) ⊆ T := Finset.insert_subset b (Finset.singleton_subset_iff.mpr m)
  have k := (Finset.sum_le_sum_of_subset (f := fun i => zeros x i) a).trans u
  rw [Finset.sum_insert (by simp [e]),Finset.sum_singleton] at k
  unfold zeros at k
  omega

theorem branch_order (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (big : 2 ≤ n) (sq : y^2 ∈ polynomials x) (q : Pt) (ne : q ≠ p)
    (hy : 0 < (valAt q).o y) {c : ℂ} (w : Value q x c) :
    (valAt q).o (x-constants C c) = 2 ∧ (valAt q).o y = 1 := by
  let z := x-constants C c
  have sz : Sole p 2 z := sx.shift_two c
  have ex : ∃ r : Pt, r ≠ p ∧ (valAt r).o y < (valAt r).o z := by
    by_contra! h
    have d : Sole p (n-2) (y/z) := by
      refine ⟨div_ne_zero sy.nz sz.nz,?_,fun r e _ => ?_⟩
      · rw [LocalOrder.divO _ sy.nz sz.nz,sy.ord,sz.ord];omega
      rw [LocalOrder.divO _ sy.nz sz.nz]
      exact sub_nonneg.mpr (h r e)
    have := m.1
    have := m.2 (n-2) (by omega) _ d
    omega
  obtain ⟨r,rp,h⟩ := ex
  have y0 := sy.away r rp sy.nz
  have v : Value r x c := ⟨sx.away r rp,fun _ => by change 1 ≤ (valAt r).o z;omega⟩
  obtain ⟨d,u,t⟩ := poly_value w v sq
  have k := u.unique ((value_zero (p := q) (x := y) (fun _ => hy)).pow 2)
  have l := t.modP
  rw [k,zero_pow (by decide : 2 ≠ 0),map_zero,sub_zero] at l
  have j := l (pow_ne_zero 2 sy.nz)
  rw [ord_power sy.nz] at j
  have b : 2 ≤ (valAt r).o z := by omega
  obtain ⟨e,only⟩ := two_zeros sz r b
  have a := only q (w.modP sz.nz)
  subst q
  exact ⟨e,by omega⟩
end Geometry017.Direct
