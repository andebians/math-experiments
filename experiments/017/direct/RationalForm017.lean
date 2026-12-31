import Detect017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def baseAffine : {U : C.left.affineOpens // Nonempty U.val} := by
  apply Classical.choice
  obtain ⟨A,h,m,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint C.left ∈ (⊤ : C.left.Opens) from trivial)
  exact ⟨⟨⟨A,h⟩,⟨⟨_,m⟩⟩⟩⟩

def genericForm : forms C →ₗ[ℂ] Ω[K⁄ℂ] :=
  let A := (baseAffine C).val.val
  have : Nonempty A := (baseAffine C).property
  { toFun := fun w => atGeneric C A (w.val (baseAffine C).val)
    map_add' := by intro w v;exact map_add (atGeneric C A) _ _
    map_smul' := by
      intro c w
      change atGeneric C A (c • w.val (baseAffine C).val) = c • _
      rw [← IsScalarTower.algebraMap_smul (Fn C A) c,atGeneric_mul,AlgHom.commutes,
        IsScalarTower.algebraMap_smul] }

theorem genericForm_eq (w : forms C) (U : C.left.affineOpens) [Nonempty U.val] :
    genericForm C w = atGeneric C U.val (w.val U) := by
  obtain ⟨ω,h⟩ := common_value C w
  rw [h U]
  exact @h (baseAffine C).val (baseAffine C).property

variable [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

def Seen (p : Pt) (ω : Ω[K⁄ℂ]) : Prop :=
  ∃ (u : K) (R : Ω[K⁄ℂ] →ₗ[ℂ] ℂ), u ≠ 0 ∧ (valAt p).o u = -1 ∧
    KillsRegular p R ∧ R (u • ω) ≠ 0

theorem seen_ne (p : Pt) (ω : Ω[K⁄ℂ]) (s : Seen C p ω) : ω ≠ 0 := by
  obtain ⟨u,R,_,_,_,n⟩ := s
  intro e
  exact n (by simp [e])

theorem vector_of_seen (g : genus C ≤ 1)
    (s : ∀ p : Pt, ∃ w : forms C, Seen C p (genericForm C w)) : Nonempty (VectorField C) := by
  obtain ⟨p⟩ := (curveDivisors C).nonempty
  obtain ⟨v,hv⟩ := s p
  have nv := seen_ne C p _ hv
  have : Nontrivial (forms C) := ⟨v,0,fun e => nv (by rw [e,map_zero])⟩
  have pos : 0 < genus C := rank_pos_iff_nontrivial.mpr this
  have one : Module.rank ℂ (forms C) = 1 := g.eq_or_lt.resolve_right
    (fun h => pos.ne (Cardinal.lt_one_iff.mp h).symm)
  obtain ⟨w,_,hw⟩ := rank_eq_one_iff.mp one
  suffices cov : Covers C (genericForm C w) from
    vector_of_covers C _ (covers_nonzero C _ cov) cov
  intro q f mf
  obtain ⟨v',u,R,nu,ou,reg,det⟩ := s q
  obtain ⟨c,rfl⟩ := hw v'
  have ne : R (u • genericForm C w) ≠ 0 := by
    intro z
    apply det
    rw [(genericForm C).map_smul,smul_comm u c,R.map_smul,z,smul_zero]
  exact detect_covers q u nu ou R reg _ ne f mf
end Geometry017.Direct
