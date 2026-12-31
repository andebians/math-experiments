import RationalForm017
import LocalTest017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- Surjectivity only. The same global form must work at all points for a
given family. No choice of canonical residues is presupposed. -/
def ResidueRepresentation : Prop :=
  ∀ ell, ResidueRelations C ell →
    ∃ w : forms C, ∀ p : Pt, ∃ R : Ω[K⁄ℂ] →ₗ[ℂ] ℂ, KillsRegular p R ∧
      ∀ f : K, ell p f = R (f • genericForm C w)

theorem vector_of_representation (g : genus C ≤ 1) (rep : ResidueRepresentation C) :
    Nonempty (VectorField C) := by
  by_cases h : HasSimplePole C
  · obtain ⟨x,p,hx⟩ := h
    exact vector_of_simple_pole hx
  apply vector_of_seen C g
  intro p
  obtain ⟨ell,u,b,n,o,det⟩ := obstruction_at C p (fun ⟨x,t⟩ => h ⟨x,p,t⟩)
  obtain ⟨w,t⟩ := rep ell b
  obtain ⟨R,k,e⟩ := t p
  rw [e] at det
  exact ⟨w,u,R,n,o,k,det⟩

theorem pole_of_zero (g : genus C = 0) (rep : ResidueRepresentation C) (p : Pt) :
    ∃ f : K, SimplePole f p := by
  by_contra h
  obtain ⟨ell,u,b,n,o,det⟩ := obstruction_at C p h
  obtain ⟨w,t⟩ := rep ell b
  obtain ⟨R,k,e⟩ := t p
  have nw : w ≠ 0 := by
    intro z
    apply det
    rw [e,z,map_zero,smul_zero,map_zero]
  have : Nontrivial (forms C) := ⟨w,0,nw⟩
  have pos : 0 < genus C := rank_pos_iff_nontrivial.mpr this
  exact pos.ne g.symm

def DualityGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → ResidueRepresentation X

theorem vector_of_duality (h : DualityGoal) : VectorGoal := by
  intro X i pr sm g
  exact vector_of_representation X g (h X g)
theorem axis_of_duality (h : DualityGoal) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_of_vector (vector_of_duality h)
end Geometry017.Direct
