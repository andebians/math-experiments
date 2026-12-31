import Odd017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField} {n : ℕ}

def polynomials {F : Type} [Field F] [Algebra ℂ F] (x : F) := Algebra.adjoin ℂ ({x} : Set F)

theorem reduce_quadratic (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (k : ℕ) (le : k ≤ 2*n) (f : K) (hf : Away p f) (of' : (valAt p).atLeast f (-(k:ℤ))) :
    ∃ a ∈ polynomials x, ∃ b ∈ polynomials x, f = a+b*y ∧ (valAt p).atLeast b (1-(n:ℤ)) := by
  let A := polynomials x
  have mx : x ∈ A := Algebra.subset_adjoin (by simp : x ∈ ({x} : Set K))
  have ca (c : ℂ) : constants C c ∈ A := A.algebraMap_mem c
  induction k generalizing f with
  | zero =>
    obtain ⟨c,rfl⟩ := constant_of_all_stalks f (fun q => by
      apply (actual_mem (smooth_dvr C) q _).mpr
      by_cases h : q = p
      · subst q;simpa using of'
      exact hf q h)
    exact ⟨_,ca c,0,A.zero_mem,by simp,by simp [LocalOrder.atLeast]⟩
  | succ k ih =>
    by_cases ev : (k+1)%2 = 0
    · let i := (k+1)/2
      have hi : i*2 = k+1 := by unfold i;omega
      have h : Sole p (k+1) (x^i) := by simpa only [hi] using sx.pow i
      obtain ⟨c,g,v⟩ := lower_pole hf of' h
      obtain ⟨a,ma,b,mb,e,t⟩ := ih (by omega) _ g v
      refine ⟨_,A.add_mem ma (A.mul_mem (ca c) (A.pow_mem mx i)),b,mb,?_,t⟩
      change f-constants C c*x^i = a+b*y at e
      linear_combination e
    by_cases short : k+1 < n
    · apply ih (by omega) f hf
      intro nf
      have b := of' nf
      by_contra! lt
      have e : (valAt p).o f = -((k+1:ℕ):ℤ) := by omega
      exact short.not_ge (m.2 (k+1) (by omega) f ⟨nf,e,hf⟩)
    let i := (k+1-n)/2
    have odd := m.1
    have hi : i*2+n = k+1 := by unfold i;omega
    have h : Sole p (k+1) (x^i*y) := by simpa only [hi] using (sx.pow i).mul sy
    obtain ⟨c,g,v⟩ := lower_pole hf of' h
    obtain ⟨a,ma,b,mb,e,t⟩ := ih (by omega) _ g v
    refine ⟨a,ma,_,A.add_mem mb (A.mul_mem (ca c) (A.pow_mem mx i)),?_,?_⟩
    · change f-constants C c*(x^i*y) = a+b*y at e
      linear_combination e
    apply (valAt p).add t
    apply scale_order p c
    intro _
    rw [(sx.pow i).ord]
    omega

lemma poly_value {q : Pt} {c : ℂ} (h : Value p x c) (k : Value q x c)
    {z : K} (m : z ∈ polynomials x) : ∃ a, Value p z a ∧ Value q z a := by
  unfold polynomials at m
  induction m using Algebra.adjoin_induction with
  | mem z e =>
    obtain rfl := Set.mem_singleton_iff.mp e
    exact ⟨c,h,k⟩
  | algebraMap d => exact ⟨d,value_scalar p d,value_scalar q d⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨u,a,b⟩ := ha
    obtain ⟨v,d,e⟩ := hb
    exact ⟨u+v,a.add d,b.add e⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨u,a,b⟩ := ha
    obtain ⟨v,d,e⟩ := hb
    exact ⟨u*v,a.mul d,b.mul e⟩
end Geometry017.Direct
