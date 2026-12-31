import Infinity017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

theorem cubic_derivation {x y : K} {a b : ℂ}
    (eq : y^2 = x^3+constants C a*x+constants C b) (ny : y ≠ 0) :
    ∃ (D : Derivation ℂ K K) (e : ℂ), D ≠ 0 ∧
      D x = constants C e * (2*y) ∧ D y = constants C e * (3*x^2+constants C a) := by
  obtain ⟨T,n,d⟩ := normalized_derivation C x
  obtain ⟨e,he⟩ : ∃ e : ℂ, T x = constants C e := by
    rcases d with z|z
    · exact ⟨0,by rw [z,map_zero]⟩
    · exact ⟨1,by rw [z,map_one]⟩
  let D := (2*y) • T
  have dx : D x = constants C e * (2*y) := by
    change 2*y*T x = _
    rw [he,mul_comm]
  refine ⟨D,e,smul_ne_zero (mul_ne_zero two_ne_zero ny) n,dx,?_⟩
  have k := congrArg D eq
  rw [map_add,map_add,Derivation.leibniz_pow,Derivation.leibniz_pow,Derivation.leibniz,
    show D (constants C a) = 0 from D.map_algebraMap a,
    show D (constants C b) = 0 from D.map_algebraMap b,dx] at k
  simp only [nsmul_eq_mul,smul_eq_mul] at k
  norm_num at k
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K) ≠ 0) ny)
  linear_combination k

omit [SmoothOfRelativeDimension 1 C.hom] in
lemma cubic_ratio {x y : K} {a b e : ℂ} (eq : y^2 = x^3+constants C a*x+constants C b)
    (ny : y ≠ 0) (D : Derivation ℂ K K)
    (dx : D x = constants C e * (2*y)) (dy : D y = constants C e * (3*x^2+constants C a)) :
    D (x/y) = constants C e * (2*constants C a*(x/y)*y⁻¹ + 3*constants C b*(y⁻¹)^2 - 1) := by
  rw [Derivation.leibniz_div,dx,dy,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp
  linear_combination 3 * constants C e * eq

variable [IsProper C.hom]
theorem cubic_vector_nonzero {x y : K} {a b : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (eq : y^2 = x^3+constants C a*x+constants C b) (sm : SmoothCubic a b)
    (ny : y ≠ 0) : Nonempty (VectorField C) := by
  obtain ⟨D,e,n,dx,dy⟩ := cubic_derivation eq ny
  refine ⟨⟨D,n,?_⟩⟩
  intro p
  let s := value_scalar p
  have two : Value p 2 2 := by simpa only [map_ofNat] using value_scalar p 2
  have three : Value p 3 3 := by simpa only [map_ofNat] using value_scalar p 3
  have one : Value p 1 1 := by simpa using value_scalar p 1
  rcases cubic_charts p eq ny with ⟨mx,my⟩|⟨hu,hv⟩
  · obtain ⟨c,v⟩ := value_of_regular p mx
    obtain ⟨d,w⟩ := value_of_regular p my
    apply finite_cubic p gen eq sm mx my D
    · rw [dx];exact ((s e).mul (two.mul w)).reg
    · rw [dy];exact ((s e).mul ((three.mul (v.pow 2)).add (s a))).reg
  · apply infinity_cubic p gen eq ny hu hv D
    rw [cubic_ratio eq ny D dx dy]
    exact ((s e).mul (((((two.mul (s a)).mul hu).mul hv).add
      ((three.mul (s b)).mul (hv.pow 2))).sub one)).reg
end Geometry017.Direct
