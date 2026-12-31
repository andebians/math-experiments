import Sole017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField}

theorem away_generated (sx : Sole p 2 x) (sy : Sole p 3 y) (no : ¬ HasSimplePole C)
    (f : K) (h : Away p f) : f ∈ IntermediateField.adjoin ℂ ({x,y} : Set K) := by
  let E := IntermediateField.adjoin ℂ ({x,y} : Set K)
  suffices ∀ n : ℕ, ∀ z : K, Away p z → (valAt p).atLeast z (-(n:ℤ)) → z ∈ E from
    this (poles f p) f h (fun _ => by unfold poles;omega)
  intro n
  induction n with
  | zero =>
    intro z hz m
    obtain ⟨c,rfl⟩ := away_constant no hz (fun nz => by have := m nz;omega)
    exact E.algebraMap_mem c
  | succ n ih =>
    intro z hz m
    by_cases e : n = 0
    · subst n
      obtain ⟨c,rfl⟩ := away_constant no hz (by simpa using m)
      exact E.algebraMap_mem c
    obtain ⟨w,mw,sw⟩ := all_orders sx sy (n+1) (by omega)
    obtain ⟨a,r,t⟩ := lower_pole hz m sw
    have h := E.add_mem (ih _ r t) (E.mul_mem (E.algebraMap_mem a) mw)
    change z-a • w+a • w ∈ E at h
    rwa [sub_add_cancel] at h

theorem poles_generate (sx : Sole p 2 x) (sy : Sole p 3 y) (no : ¬ HasSimplePole C) :
    IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤ := by
  classical
  let E := IntermediateField.adjoin ℂ ({x,y} : Set K)
  have mx : x ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have moving : ∀ c, constants C c ≠ x := by
    intro c e
    have m := (value_scalar p c).reg
    rw [e] at m
    have := m sx.nz
    have := sx.ord
    omega
  have aux (s : Finset Pt) (f : K)
      (h : ∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast f 0) : f ∈ E := by
    induction s using Finset.induction_on generalizing f with
    | empty => exact away_generated sx sy no f (fun q ne => h q ne (by simp))
    | @insert q s mq ih =>
      by_cases e : q = p
      · subst q
        exact ih f (fun r nr m => h r nr (by simp [nr,m]))
      obtain ⟨c,k⟩ := value_of_regular q (sx.away q e)
      let z := x-constants C c
      have nz : z ≠ 0 := shift_nonzero moving c
      let n := poles f q
      have mz : z^n ∈ E := pow_mem (E.sub_mem mx (E.algebraMap_mem c)) n
      have u : f*z^n ∈ E := by
        apply ih
        intro r nr mr nf
        have m := (mul_ne_zero_iff.mp nf).1
        rw [LocalOrder.product _ m (pow_ne_zero n nz),ord_power nz]
        by_cases t : r = q
        · subst r
          have vz : 1 ≤ (valAt q).o z := k.modP nz
          have l := mul_le_mul_of_nonneg_left vz (Int.natCast_nonneg n)
          unfold n poles at *
          omega
        have vz : 0 ≤ (valAt r).o z :=
          ((value_of_regular r (sx.away r nr)).choose_spec.sub (value_scalar r c)).reg nz
        exact add_nonneg (h r nr (by simp [t,mr]) m)
          (mul_nonneg (by positivity) vz)
      simpa only [mul_div_cancel_right₀ _ (pow_ne_zero n nz)] using E.div_mem u mz
  apply top_unique
  intro f _
  exact aux (principalOnCurve C f).support f (fun q _ m _ => by rw [outside_order m])
end Geometry017.Direct
