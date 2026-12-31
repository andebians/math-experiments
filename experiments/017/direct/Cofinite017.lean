import ExistPole017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField}

lemma pole_shift {m : ℕ} (sx : Sole p m x) (hm : 0 < m) (c : ℂ) :
    Sole p m (x-constants C c) := by
  have mov : ∀ a, constants C a ≠ x := by
    intro a h
    have b := (value_scalar p a).reg
    rw [h] at b
    have := b sx.nz
    have := sx.ord
    omega
  have k (q : Pt) : min ((valAt q).o (x-constants C c)) 0 = min ((valAt q).o x) 0 :=
    common_poles mov c q
  refine ⟨shift_nonzero mov c,?_,fun q m _ => ?_⟩
  · have := k p
    have := sx.ord
    omega
  have := k q
  have := sx.away q m sx.nz
  omega

theorem residue_one_pole {m : ℕ} (sx : Sole p m x) (hm : 0 < m) : ∃ k : ℕ, ∃ y : K, Sole p (m*k+1) y := by
  classical
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  suffices ∀ (s : Finset Pt) (f : K) (k : ℕ), f ≠ 0 → (valAt p).o f = -((m*k+1:ℕ):ℤ) →
      (∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast f 0) →
      ∃ k : ℕ, ∃ y : K, Sole p (m*k+1) y from
    this (principalOnCurve C t⁻¹).support t⁻¹ 0 (inv_ne_zero nt)
      (by rw [LocalOrder.invO _ nt,ot];norm_num)
      (fun q _ m _ => by rw [outside_order m])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f k n o h
    exact ⟨k,f,n,o,fun q ne => h q ne (by simp)⟩
  | @insert q s mq ih =>
    intro f k nf of' h
    by_cases e : q = p
    · subst q
      exact ih f k nf of' (fun r nr m => h r nr (by simp [nr,m]))
    obtain ⟨c,w⟩ := value_of_regular q (sx.away q e)
    let z := x-constants C c
    have sz := pole_shift sx hm c
    let n := poles f q
    have nz : z ≠ 0 := sz.nz
    apply ih (f*z^n) (k+n) (mul_ne_zero nf (pow_ne_zero n nz))
    · rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz,
        show (valAt p).o z = -(m:ℤ) from sz.ord,of']
      push_cast
      ring
    intro r nr mr _
    rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz]
    by_cases t : r = q
    · subst r
      have vz : 1 ≤ (valAt q).o z := w.modP nz
      have l := mul_le_mul_of_nonneg_left vz (Int.natCast_nonneg n)
      unfold n poles at *
      omega
    exact add_nonneg (h r nr (by simp [t,mr]) nf)
      (mul_nonneg (by positivity) (sz.away r nr nz))

theorem eventual_poles (p : Pt) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ f : K, Sole p n f := by
  obtain ⟨m,hm,x,sx⟩ := some_pole p
  obtain ⟨k,y,sy⟩ := residue_one_pole sx hm
  refine ⟨m*(m*k+1),?_⟩
  intro n le
  let r := n % m
  let b := n / m
  have rb : r*k ≤ b := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      r*k*m = r*(m*k) := by ring
      _ ≤ m*(m*k+1) := Nat.mul_le_mul (Nat.mod_lt _ hm).le (Nat.le_succ _)
      _ ≤ n := le
  have e : (b-r*k)*m + r*(m*k+1) = n := by
    calc
      _ = r+(b-r*k+r*k)*m := by ring
      _ = n := by rw [Nat.sub_add_cancel rb,mul_comm b];exact Nat.mod_add_div n m
  exact ⟨_,by simpa only [e] using (sx.pow (b-r*k)).mul (sy.pow r)⟩

def PoleGaps (p : Pt) : Set ℕ := {n | ¬ ∃ f : K, Sole p n f}

theorem finite_gaps (p : Pt) : (PoleGaps p).Finite := by
  obtain ⟨N,h⟩ := eventual_poles p
  exact (Set.finite_Iio N).subset (fun n m => lt_of_not_ge (fun e => m (h n e)))
end Geometry017.Direct
