import Vector017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

/-- A global form generating the differential module on a small affine around p.
The witness may depend on the neighbourhood. -/
def GeneratedAt (p : ClosedPt C) : Prop :=
  ∀ (W : C.left.Opens), p.val ∈ W →
    ∃ (U : C.left.affineOpens) (v : forms C), v ≠ 0 ∧ p.val ∈ U.val ∧ U.val ≤ W ∧
      ∀ x : Ω[Fn C U.val⁄ℂ], ∃ a : Fn C U.val, a • v.val U = x

/-- The remaining one-point alternative. -/
def PointAlternative : Prop :=
  ∀ p : ClosedPt C, (∃ x : C.left.functionField, SimplePole x p) ∨ GeneratedAt C p

omit [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem frame_of_generated (g : genus C ≤ 1) (gen : ∀ p, GeneratedAt C p)
    (p : ClosedPt C) : ∃ w : forms C, LocalFrame C w := by
  obtain ⟨_,v,nv,_⟩ := gen p ⊤ trivial
  have : Nontrivial (forms C) := ⟨v,0,nv⟩
  have pos : 0 < genus C := rank_pos_iff_nontrivial.mpr this
  have one : Module.rank ℂ (forms C) = 1 := g.eq_or_lt.resolve_right
    (fun h => pos.ne (Cardinal.lt_one_iff.mp h).symm)
  obtain ⟨w,_,hw⟩ := rank_eq_one_iff.mp one
  refine ⟨w,?_⟩
  intro q W m
  obtain ⟨U,u,_,mq,i,hu⟩ := gen q W m
  obtain ⟨c,rfl⟩ := hw u
  refine ⟨U,mq,i,?_⟩
  intro x
  obtain ⟨a,ha⟩ := hu x
  refine ⟨a * algebraMap ℂ (Fn C U.val) c,?_⟩
  rw [mul_smul,IsScalarTower.algebraMap_smul]
  exact ha

theorem vector_of_alternative (g : genus C ≤ 1) (alt : PointAlternative C) :
    Nonempty (VectorField C) := by
  by_cases h : HasSimplePole C
  · obtain ⟨x,p,t⟩ := h
    exact vector_of_simple_pole t
  have gen (p : ClosedPt C) : GeneratedAt C p := (alt p).resolve_left
    (fun ⟨x,t⟩ => h ⟨x,p,t⟩)
  obtain ⟨p⟩ := (curveDivisors C).nonempty
  obtain ⟨w,f⟩ := frame_of_generated C g gen p
  exact vector_of_frame C w f

def AlternativeGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → PointAlternative X

theorem vector_reduction (h : AlternativeGoal) : VectorGoal := by
  intro X i pr sm g
  exact vector_of_alternative X g (h X g)
theorem axis_of_alternative (h : AlternativeGoal) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_of_vector (vector_reduction h)
end Geometry017.Direct

namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar

theorem graph_moving {C : Model} [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] (h : HasSimplePole C ∨ ∃ w, LocalFrame C w)
    {m : ℕ} (hm : 8 ≤ m) (a b : Fin m → ℂ) (ia : Function.Injective a)
    (ib : Function.Injective b) (r : Fin m → C.left.functionField) (model : PresentsCurve C r)
    (z w : C.left.functionField)
    (eq : ∀ i, r i^2 = (z-constants C (a i))*(w-constants C (b i))) :
    (∀ c, z ≠ constants C c) ∧ (∀ c, w ≠ constants C c) := by
  have ex : Nonempty (VectorField C) := by
    rcases h with ⟨x,p,t⟩|⟨v,f⟩
    · exact vector_of_simple_pole t
    · exact vector_of_frame C v f
  obtain ⟨V⟩ := ex
  obtain ⟨l,u⟩ := graph_from_vector V hm a b ia ib r model z w eq
  constructor
  · intro c e;apply l;rw [e];exact V.D.map_algebraMap c
  · intro c e;apply u;rw [e];exact V.D.map_algebraMap c
end Geometry017.Direct
