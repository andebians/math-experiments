import GapAxis017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField}

lemma Sole.moving_two (sx : Sole p 2 x) : ∀ c, constants C c ≠ x := by
  intro c e
  have m := (value_scalar p c).reg
  rw [e] at m
  have := m sx.nz
  have := sx.ord
  omega

lemma Sole.shift_two (sx : Sole p 2 x) (c : ℂ) : Sole p 2 (x-constants C c) := by
  have k (q : Pt) : min ((valAt q).o (x-constants C c)) 0 = min ((valAt q).o x) 0 :=
    common_poles sx.moving_two c q
  refine ⟨shift_nonzero sx.moving_two c,?_,fun q m _ => ?_⟩
  · have := k p
    have := sx.ord
    omega
  have := k q
  have := sx.away q m sx.nz
  omega

theorem odd_exists (sx : Sole p 2 x) : ∃ n : ℕ, n % 2 = 1 ∧ ∃ y : K, Sole p n y := by
  classical
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  suffices ∀ (s : Finset Pt) (f : K) (k : ℕ), f ≠ 0 → (valAt p).o f = -((2*k+1:ℕ):ℤ) →
      (∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast f 0) →
      ∃ n : ℕ, n % 2 = 1 ∧ ∃ y : K, Sole p n y from
    this (principalOnCurve C t⁻¹).support t⁻¹ 0 (inv_ne_zero nt)
      (by rw [LocalOrder.invO _ nt,ot];norm_num)
      (fun q _ m _ => by rw [outside_order m])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f k n o h
    exact ⟨2*k+1,by omega,f,n,o,fun q ne => h q ne (by simp)⟩
  | @insert q s mq ih =>
    intro f k nf of' h
    by_cases e : q = p
    · subst q
      exact ih f k nf of' (fun r nr m => h r nr (by simp [nr,m]))
    obtain ⟨c,w⟩ := value_of_regular q (sx.away q e)
    let z := x-constants C c
    have sz := sx.shift_two c
    let n := poles f q
    have nz : z ≠ 0 := sz.nz
    apply ih (f*z^n) (k+n) (mul_ne_zero nf (pow_ne_zero n nz))
    · rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz,
        show (valAt p).o z = -2 from sz.ord]
      omega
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

def FirstOdd (p : Pt) (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ∀ m : ℕ, m % 2 = 1 → ∀ z : K, Sole p m z → n ≤ m

theorem first_odd (sx : Sole p 2 x) : ∃ n : ℕ, FirstOdd p n ∧ ∃ y : K, Sole p n y := by
  classical
  have h := odd_exists sx
  obtain ⟨odd,z⟩ := Nat.find_spec h
  exact ⟨_,⟨odd,fun m o y k => Nat.find_min' h ⟨o,y,k⟩⟩,z⟩
end Geometry017.Direct
