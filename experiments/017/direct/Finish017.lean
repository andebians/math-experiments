import AxisDegree017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar

theorem signed_of_vector (h : VectorGoal) (m : ℕ) (a : Fin m → ℝ)
    (hm : 8 ≤ m) (ha : Function.Injective a)
    (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField)
    (model : PresentsCurve C r)
    (lift : ∃ x q : C.left.functionField, ∀ i, r i ^ 2 = (x - constants C (a i))^2 + q)
    (g : genus C ≤ 1) : Signed (fun i => constants C (a i)) r := by
  obtain ⟨x,q,eq⟩ := lift
  have zero := axis_of_vector h m a hm ha C r model x q eq g
  rw [signed_iff]
  exact ⟨x,fun i => by simpa [zero] using eq i⟩

theorem graph_from_vector {C : Model} [IsIntegral C.left] (V : VectorField C)
    {m : ℕ} (hm : 8 ≤ m) (a b : Fin m → ℂ) (ia : Function.Injective a)
    (ib : Function.Injective b) (r : Fin m → C.left.functionField) (model : PresentsCurve C r)
    (z w : C.left.functionField)
    (eq : ∀ i, r i^2 = (z-constants C (a i))*(w-constants C (b i))) :
    V.D z ≠ 0 ∧ V.D w ≠ 0 := by
  have := model.1
  have := model.2.1
  let E := IntermediateField.adjoin ℂ (Set.range r)
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro y (⟨c,rfl⟩ | h)
    · exact E.algebraMap_mem c
    · exact IntermediateField.subset_adjoin ℂ (Set.range r) h
  rw [model.2.2.2] at sub
  have gen : E = ⊤ := top_unique (fun y _ => sub (Subfield.mem_top y))
  exact graph_general V.nz (inputs_from_vector C V).1 hm z w
    (constants C ∘ a) (constants C ∘ b) r
    (fun i => V.D.map_algebraMap (a i)) (fun i => V.D.map_algebraMap (b i))
    ((constants C).injective.comp ia) ((constants C).injective.comp ib) gen eq
end Geometry017.Direct
