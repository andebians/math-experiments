import Gap017
import PoleGen017
import Equation017
import Short017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem vector_of_two_three {p : Pt} {x y : K} (sx : Sole p 2 x) (sy : Sole p 3 y) :
    Nonempty (VectorField C) := by
  by_cases h : HasSimplePole C
  · obtain ⟨f,q,t⟩ := h
    exact vector_of_simple_pole t
  obtain ⟨a,b,c,d,e,f,na,eq⟩ := cubic_equation sx sy h
  exact vector_general_cubic (poles_generate sx sy h) na eq

theorem vector_small_gap (p : Pt) (g : gapRank p ≤ 1) : Nonempty (VectorField C) := by
  by_cases h : HasSimplePole C
  · obtain ⟨f,q,t⟩ := h
    exact vector_of_simple_pole t
  obtain ⟨x,sx⟩ := small_gap_poles p g h 2 le_rfl
  obtain ⟨y,sy⟩ := small_gap_poles p g h 3 (by decide)
  exact vector_of_two_three sx sy

theorem axis_two_three {m : ℕ} (a : Fin m → ℝ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → K) (model : PresentsCurve C r) (x q : K)
    (eq : ∀ i, r i^2 = (x-constants C (a i))^2+q)
    {p : Pt} {u v : K} (su : Sole p 2 u) (sv : Sole p 3 v) : q = 0 := by
  obtain ⟨V⟩ := vector_of_two_three su sv
  exact curve_axis (curveDivisors C) V a hm ha r model x q eq

def GapGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → ∃ p : ClosedPt X, gapRank p ≤ 1

theorem vector_gap (h : GapGoal) : VectorGoal := by
  intro X i pr sm g
  obtain ⟨p,t⟩ := h X g
  exact vector_small_gap p t
theorem axis_of_gap (h : GapGoal) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_of_vector (vector_gap h)
end Geometry017.Direct
