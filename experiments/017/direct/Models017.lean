import CubicD017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem preserves_at_pole (p : Pt) (D : Derivation ℂ K K) (x : K)
    (h : ¬ (valAt p).atLeast x 0) (dx : (valAt p).atLeast (D x) 0) :
    ∀ f, inStalk C p f → inStalk C p (D f) := by
  unfold LocalOrder.atLeast at h
  push Not at h
  obtain ⟨nx,ox⟩ := h
  have e := LocalOrder.invO (valAt p) nx
  apply (regular_iff p D x⁻¹ (inv_ne_zero nx) (by omega)).mpr
  rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul]
  intro n
  have m := mul_ne_zero_iff.mp (neg_ne_zero.mp n)
  rw [LocalOrder.neg,LocalOrder.product _ m.1 m.2,ord_power (inv_ne_zero nx)]
  have := dx m.2
  omega

theorem single_generator {x : K}
    (gen : IntermediateField.adjoin ℂ ({x} : Set K) = ⊤) : Nonempty (VectorField C) := by
  obtain ⟨D,n,d⟩ := normalized_derivation C x
  refine ⟨⟨D,n,?_⟩⟩
  intro p
  have dx : (valAt p).atLeast (D x) 0 := by
    rcases d with h|h <;> simp [LocalOrder.atLeast,h,LocalOrder.one]
  by_cases m : (valAt p).atLeast x 0
  · obtain ⟨c,hc⟩ := value_of_regular p m
    have g : IntermediateField.adjoin ℂ ({x,x} : Set K) = ⊤ := by simpa using gen
    have one : Value p 1 1 := by simpa using value_scalar p 1
    have s : StepAt (planeRing x x) 1 (x-constants C c) x :=
      ⟨c,1,(planeRing x x).one_mem,by rw [one_mul,mul_one];rfl⟩
    apply chart_preserves p g m m one one_ne_zero hc.modP s s D
    rw [map_sub,show D (constants C c) = 0 from D.map_algebraMap c,sub_zero]
    exact dx
  exact preserves_at_pole p D x m dx

theorem cubic_vector {x y : K} {a b : ℂ}
    (gen : IntermediateField.adjoin ℂ ({x,y} : Set K) = ⊤)
    (eq : y^2 = x^3+constants C a*x+constants C b) (sm : SmoothCubic a b) :
    Nonempty (VectorField C) := by
  by_cases n : y = 0
  · apply single_generator (C := C) (x := x)
    apply top_unique
    rw [← gen,IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact IntermediateField.subset_adjoin ℂ _ (by simp)
    · rw [n];exact zero_mem _
  exact cubic_vector_nonzero gen eq sm n

def CubicModel (X : Model) [IsIntegral X.left] : Prop :=
  ∃ (x y : X.left.functionField) (a b : ℂ),
    IntermediateField.adjoin ℂ ({x,y} : Set X.left.functionField) = ⊤ ∧
    y^2 = x^3+constants X a*x+constants X b ∧ SmoothCubic a b

theorem vector_from_cubic (h : CubicModel C) : Nonempty (VectorField C) := by
  obtain ⟨x,y,a,b,gen,e,sm⟩ := h
  exact cubic_vector gen e sm

theorem axis_cubic {m : ℕ} (a : Fin m → ℝ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → K) (model : PresentsCurve C r) (x q : K)
    (eq : ∀ i, r i^2 = (x-constants C (a i))^2+q) (h : CubicModel C) : q = 0 := by
  obtain ⟨V⟩ := vector_from_cubic h
  exact curve_axis (curveDivisors C) V a hm ha r model x q eq

theorem graph_cubic (h : CubicModel C)
    {m : ℕ} (hm : 8 ≤ m) (a b : Fin m → ℂ) (ia : Function.Injective a)
    (ib : Function.Injective b) (r : Fin m → K) (model : PresentsCurve C r)
    (z w : K) (eq : ∀ i, r i^2 = (z-constants C (a i))*(w-constants C (b i))) :
    (∀ c, z ≠ constants C c) ∧ (∀ c, w ≠ constants C c) := by
  obtain ⟨V⟩ := vector_from_cubic h
  obtain ⟨l,u⟩ := graph_from_vector V hm a b ia ib r model z w eq
  constructor
  · intro c e;apply l;rw [e];exact V.D.map_algebraMap c
  · intro c e;apply u;rw [e];exact V.D.map_algebraMap c
end Geometry017.Direct
