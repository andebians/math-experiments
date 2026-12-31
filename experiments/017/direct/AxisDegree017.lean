import Degree017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

def curveDivisors : Divisors C :=
  have := noeth_of_proper C
  divisorsOfDegree (smooth_dvr C) (principal_degree C)

theorem inputs_from_vector (V : VectorField C) : FibreInput V.D ∧ PlaneInput V.D :=
  curve_inputs (curveDivisors C) V

def VectorGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → Nonempty (VectorField X)

theorem smooth_of_vector (h : VectorGoal) : SmoothGeometry := by
  intro X inst pr sm g
  exact ⟨principal_degree X,h X g⟩

theorem axis_of_vector (h : VectorGoal) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_smooth (smooth_of_vector h)
end Geometry017.Direct
