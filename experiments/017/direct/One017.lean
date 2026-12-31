import Frame017
import Nonzero017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

theorem vector_of_frame (w : forms C) (h : LocalFrame C w) : Nonempty (VectorField C) := by
  obtain ⟨ω,eq⟩ := common_value C w
  have cov : Covers C ω := frame_coefficient C w h ω eq
  exact vector_of_covers C ω (covers_nonzero C ω cov) cov

theorem vector_one (g : genus C = 1) (h : ∀ w : forms C, w ≠ 0 → LocalFrame C w) :
    Nonempty (VectorField C) := by
  obtain ⟨w,n⟩ := form_exists C g
  exact vector_of_frame C w (h w n)
end Geometry017.Direct
