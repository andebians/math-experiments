import One017
import Shift017
import Partial017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem vector_of_simple_pole {x : K} {b : Pt} (h : SimplePole x b) :
    Nonempty (VectorField C) := by
  obtain ⟨D,n,d⟩ := normalized_derivation C x
  refine ⟨⟨D,n,?_⟩⟩
  intro p f mf
  by_cases z : f = 0
  · simpa [z] using mf
  have m : 0 ≤ (valAt p).o f := (actual_mem (smooth_dvr C) p f).mp mf z
  apply (actual_mem (smooth_dvr C) p _).mpr
  apply partial_fractions D p (good_powers h D d p) (principalOnCurve C f).support (poles f)
  · intro q mq
    unfold poles
    rw [outside_order mq]
    simp
  · unfold poles
    omega
  · intro q _
    unfold poles
    omega

def HasSimplePole (X : Model) [IsIntegral X.left] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] : Prop :=
  ∃ (x : X.left.functionField) (p : ClosedPt X), SimplePole x p

def ZeroCase : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X = 0 → HasSimplePole X

def OneCase : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X = 1 → ∀ w : forms X, w ≠ 0 → LocalFrame X w

theorem vector_cases (z : ZeroCase) (o : OneCase) : VectorGoal := by
  intro X i pr sm g
  rcases g.eq_or_lt with e|lt
  · exact vector_one X e (o X e)
  obtain ⟨x,p,h⟩ := z X (Cardinal.lt_one_iff.mp lt)
  exact vector_of_simple_pole h

theorem axis_simple {m : ℕ} (a : Fin m → ℝ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → K) (model : PresentsCurve C r) (x q : K)
    (eq : ∀ i, r i^2 = (x-constants C (a i))^2+q) (h : HasSimplePole C) : q = 0 := by
  obtain ⟨t,p,ht⟩ := h
  obtain ⟨V⟩ := vector_of_simple_pole ht
  exact curve_axis (curveDivisors C) V a hm ha r model x q eq
end Geometry017.Direct
