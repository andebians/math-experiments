import Models017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

lemma generate_by_one {F : Type} [Field F] [Algebra ℂ F] {x y t : F}
    (g : IntermediateField.adjoin ℂ ({x,y} : Set F) = ⊤)
    (hx : x ∈ IntermediateField.adjoin ℂ ({t} : Set F))
    (hy : y ∈ IntermediateField.adjoin ℂ ({t} : Set F)) :
    IntermediateField.adjoin ℂ ({t} : Set F) = ⊤ := by
  apply top_unique
  rw [← g,IntermediateField.adjoin_le_iff]
  intro z m
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl
  · exact hx
  · exact hy

theorem vector_short {x y : K} {a b : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (eq : y^2 = x^3+constants C a*x+constants C b) : Nonempty (VectorField C) := by
  by_cases sm : SmoothCubic a b
  · exact cubic_vector gen eq sm
  unfold SmoothCubic at sm
  push Not at sm
  obtain ⟨c,ec,dc⟩ := sm
  have e := congrArg (constants C) ec
  have d := congrArg (constants C) dc
  simp only [map_pow,map_add,map_mul,map_zero,map_ofNat] at e d
  let r := constants C c
  have fac : y^2 = (x-r)^2*(x+2*r) := by
    unfold r
    linear_combination eq + e + (x-constants C c)*d
  by_cases z : x-r = 0
  · apply single_generator (C := C) (x := y)
    apply generate_by_one gen
    · rw [sub_eq_zero.mp z]
      exact IntermediateField.algebraMap_mem _ c
    exact IntermediateField.subset_adjoin ℂ _ (by simp)
  let t := y/(x-r)
  let E := IntermediateField.adjoin ℂ ({t} : Set K)
  have mt : t ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have mr : r ∈ E := E.algebraMap_mem c
  have u : t^2 = x+2*r := by
    unfold t
    rw [div_pow,fac,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 z)]
  have mx : x ∈ E := by
    rw [show x = t^2-(r+r) by rw [u];ring]
    exact E.sub_mem (pow_mem mt 2) (E.add_mem mr mr)
  have my : y ∈ E := by
    rw [show y = t*(x-r) from (div_mul_cancel₀ y z).symm]
    exact E.mul_mem mt (E.sub_mem mx mr)
  exact single_generator (C := C) (x := t) (generate_by_one gen mx my)
end Geometry017.Direct
