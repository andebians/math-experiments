import TestD017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def planeRing {F : Type} [Field F] [Algebra ℂ F] (x y : F) :=
  Algebra.adjoin ℂ ({x,y} : Set F)

def StepAt {F : Type} [Field F] [Algebra ℂ F] (A : Subalgebra ℂ F) (Q t z : F) : Prop :=
  ∃ c : ℂ, ∃ r ∈ A, Q*(z-algebraMap ℂ F c) = t*r

lemma polynomial_step {F : Type} [Field F] [Algebra ℂ F] {x y Q t : F}
    (sx : StepAt (planeRing x y) Q t x) (sy : StepAt (planeRing x y) Q t y)
    {z : F} (hz : z ∈ planeRing x y) : StepAt (planeRing x y) Q t z := by
  let A := planeRing x y
  unfold planeRing at hz
  induction hz using Algebra.adjoin_induction with
  | mem z h =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact sx
    · exact sy
  | algebraMap c => exact ⟨c,0,A.zero_mem,by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,r,m,e⟩ := ha
    obtain ⟨d,s,n,u⟩ := hb
    refine ⟨c+d,r+s,A.add_mem m n,?_⟩
    rw [map_add]
    linear_combination e + u
  | mul a b _ mb ha hb =>
    obtain ⟨c,r,m,e⟩ := ha
    obtain ⟨d,s,n,u⟩ := hb
    refine ⟨c*d,r*b+algebraMap ℂ F c*s,A.add_mem (A.mul_mem m mb)
      (A.mul_mem (A.algebraMap_mem c) n),?_⟩
    rw [map_mul]
    linear_combination b*e + (algebraMap ℂ F c)*u

lemma plane_regular (p : Pt) {x y : K}
    (mx : (valAt p).atLeast x 0) (my : (valAt p).atLeast y 0)
    {z : K} (hz : z ∈ planeRing x y) : (valAt p).atLeast z 0 := by
  unfold planeRing at hz
  induction hz using Algebra.adjoin_induction with
  | mem z h =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact mx
    · exact my
  | algebraMap c => exact (actual_mem (smooth_dvr C) p _).mp (scalar_stalk p c)
  | add _ _ _ _ ha hb => exact (valAt p).add ha hb
  | mul _ _ _ _ ha hb => exact (valAt p).mul ha hb

lemma scalar_positive (p : Pt) (c : ℂ) (h : (valAt p).atLeast (constants C c) 1) :
    c = 0 := by
  by_contra n
  have k := h ((map_ne_zero_iff _ (constants C).injective).mpr n)
  have y : (valAt p).o (constants C c) = 0 := scalar_value p c n
  omega

lemma positive_sub (p : Pt) {x y : K} (a : (valAt p).atLeast x 1)
    (b : (valAt p).atLeast y 1) : (valAt p).atLeast (x-y) 1 := by
  rw [sub_eq_add_neg]
  exact (valAt p).add a (fun n => by rw [LocalOrder.neg];exact b (neg_ne_zero.mp n))
end Geometry017.Direct
