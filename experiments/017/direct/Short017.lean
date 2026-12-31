import Singular017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

set_option maxHeartbeats 1000000 in
theorem vector_general_cubic {x y : K} {a b c d e f : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (na : a ≠ 0)
    (eq : y^2 = constants C a*x^3 + constants C b*(x*y) + constants C c*x^2 +
      constants C d*y + constants C e*x + constants C f) : Nonempty (VectorField C) := by
  let r := (c+b^2/4)/3
  let A := a*(e+b*d/2)-3*r^2
  let B := a^2*(f+d^2/4)-r^3-A*r
  let X := constants C a*x+constants C r
  let Y := constants C a*(y-(constants C b*x+constants C d)/2)
  have h : Y^2 = X^3+constants C A*X+constants C B := by
    unfold X Y B A r
    simp only [map_sub,map_add,map_mul,map_pow,map_div₀,map_ofNat]
    linear_combination (constants C a)^2 * eq
  let E := IntermediateField.adjoin ℂ ({X,Y} : Set K)
  have mx : X ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have my : Y ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have s (z : ℂ) : constants C z ∈ E := E.algebraMap_mem z
  have n : constants C a ≠ 0 := (map_ne_zero_iff _ (constants C).injective).mpr na
  have m : x ∈ E := by
    have k := E.div_mem (E.sub_mem mx (s r)) (s a)
    simpa only [X,add_sub_cancel_right,mul_div_cancel_left₀ _ n] using k
  have t : y ∈ E := by
    have t2 : (2:K) ∈ E := by simpa only [map_ofNat] using s 2
    have z := E.add_mem (E.div_mem my (s a)) (E.div_mem (E.add_mem (E.mul_mem (s b) m) (s d)) t2)
    simpa only [Y,mul_div_cancel_left₀ _ n,sub_add_cancel] using z
  apply vector_short (C := C) _ h
  apply top_unique
  rw [← gen,IntermediateField.adjoin_le_iff]
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact m
  · exact t
end Geometry017.Direct
