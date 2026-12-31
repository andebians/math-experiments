import CurveBridge
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory

attribute [local instance] scalarField zeroChar

theorem curve_inputs {C : Model} [IsIntegral C.left] (A : Divisors C) (V : VectorField C) :
    FibreInput V.D ∧ PlaneInput V.D :=
  ⟨(A.orders V).fibres,(A.orders V).plane⟩

theorem curve_axis {C : Model} [IsIntegral C.left] (A : Divisors C) (V : VectorField C)
    {m : ℕ} (a : Fin m → ℝ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → C.left.functionField) (model : PresentsCurve C r)
    (x q : C.left.functionField) (eq : ∀ i, r i^2 = (x-constants C (a i))^2+q) : q = 0 := by
  let E := IntermediateField.adjoin ℂ (Set.range r)
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro y (⟨c,rfl⟩ | h)
    · exact E.algebraMap_mem c
    · exact IntermediateField.subset_adjoin ℂ (Set.range r) h
  rw [model.2.2.2] at sub
  have gen : E = ⊤ := top_unique (fun y _ => sub (Subfield.mem_top y))
  exact (A.orders V).axis V.nz hm x q (fun i => constants C (a i)) r
    (fun i => V.D.map_algebraMap (a i)) ((constants C).injective.comp
      (Complex.ofReal_injective.comp ha)) gen eq

def GeometricInput : Prop :=
  ∀ (C : Model) [IsIntegral C.left], IsProper C.hom → SmoothOfRelativeDimension 1 C.hom →
    genus C ≤ 1 → Nonempty (Divisors C) ∧ Nonempty (VectorField C)

theorem axis_of_geometry (h : GeometricInput) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField),
    PresentsCurve C r → ∀ x q : C.left.functionField,
    (∀ i, r i^2 = (x-constants C (a i))^2+q) → genus C ≤ 1 → q = 0 := by
  intro m a hm ha C inst r model x q eq g
  obtain ⟨⟨A⟩,⟨V⟩⟩ := h C model.1 model.2.1 g
  exact curve_axis A V a hm ha r model x q eq
end Geometry017.Direct
