import Models017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def Away (p : Pt) (x : K) := ∀ q : Pt, q ≠ p → (valAt q).atLeast x 0
structure Sole (p : Pt) (n : ℕ) (x : K) : Prop where
  nz : x ≠ 0
  ord : (valAt p).o x = -(n:ℤ)
  away : Away p x

variable {p : ClosedPt C} {x y : C.left.functionField} {n m : ℕ}
lemma Sole.mul (h : Sole p n x) (k : Sole p m y) : Sole p (n+m) (x*y) := by
  refine ⟨mul_ne_zero h.nz k.nz,?_,fun q ne => (valAt q).mul (h.away q ne) (k.away q ne)⟩
  rw [LocalOrder.product _ h.nz k.nz,h.ord,k.ord];omega

lemma Sole.pow (h : Sole p n x) (i : ℕ) : Sole p (i*n) (x^i) := by
  refine ⟨pow_ne_zero i h.nz,?_,fun q ne _ => ?_⟩
  · rw [ord_power h.nz,h.ord];push_cast;ring
  rw [ord_power h.nz]
  exact mul_nonneg (by positivity) (h.away q ne h.nz)

lemma Away.subscale (h : Away p x) (k : Away p y) (a : ℂ) : Away p (x-a • y) := by
  intro q e
  rw [sub_eq_add_neg,← neg_smul]
  exact (valAt q).add (h q e) (scale_order q (-a) (k q e))

lemma lower_pole (h : Away p x) (hx : (valAt p).atLeast x (-((n+1:ℕ):ℤ)))
    (k : Sole p (n+1) y) :
    ∃ a : ℂ, Away p (x-a • y) ∧ (valAt p).atLeast (x-a • y) (-(n:ℤ)) := by
  obtain ⟨a,r⟩ := cancel_lead p k.nz (f := x) (by rw [k.ord];exact hx)
  refine ⟨a,h.subscale k.away a,?_⟩
  rwa [k.ord,show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at r

lemma away_constant (no : ¬ HasSimplePole C) (h : Away p x)
    (hx : (valAt p).atLeast x (-1)) : ∃ c, constants C c = x := by
  apply constant_of_all_stalks
  intro q
  apply (actual_mem (smooth_dvr C) q _).mpr
  by_cases e : q = p
  · subst q
    intro nz
    change 0 ≤ (valAt p).o x
    by_contra! lt
    have a := hx nz
    exact no ⟨x,p,nz,by omega,fun r m => h r m nz⟩
  exact h q e

lemma all_orders (sx : Sole p 2 x) (sy : Sole p 3 y) (n : ℕ) (hn : 2 ≤ n) :
    ∃ z ∈ IntermediateField.adjoin ℂ ({x,y} : Set K), Sole p n z := by
  let E := IntermediateField.adjoin ℂ ({x,y} : Set K)
  have a : x ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have b : y ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  by_cases e : n % 2 = 0
  · exact ⟨_,pow_mem a (n/2 : ℕ),by simpa only [show n/2*2=n by omega] using sx.pow (n/2)⟩
  exact ⟨_,E.mul_mem (pow_mem a ((n-3)/2 : ℕ)) b,by
    simpa only [show (n-3)/2*2+3=n by omega] using (sx.pow ((n-3)/2)).mul sy⟩
end Geometry017.Direct
