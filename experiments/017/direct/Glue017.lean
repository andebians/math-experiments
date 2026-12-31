import Inject017
import Denom017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar gAlg gTower
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

def denIdeal (U : C.left.affineOpens) [Nonempty U.val] (ω : Ω[K⁄ℂ]) : Ideal (Fn C U.val) where
  carrier := {b | ∃ z, atGeneric C U.val z = intoField C U.val b • ω}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨z,e⟩ ⟨w,h⟩
    exact ⟨z+w,by rw [map_add,e,h,map_add,add_smul]⟩
  smul_mem' := by
    rintro a b ⟨z,e⟩
    exact ⟨a • z,by rw [atGeneric_mul,e,smul_eq_mul,map_mul,mul_smul]⟩

variable [IsProper C.hom]

set_option backward.isDefEq.respectTransparency.types false in
lemma reg_on_affine (ω : Ω[K⁄ℂ]) (h : ∀ p, RegDiff C p ω)
    (U : C.left.affineOpens) [Nonempty U.val] : ∃ z, atGeneric C U.val z = ω := by
  have k : denIdeal C U ω = ⊤ := by
    by_contra t
    obtain ⟨M,m,le⟩ := Ideal.exists_le_maximal _ t
    let I : Ideal Γ(C.left,U.val) := M
    have : I.IsMaximal := m
    obtain ⟨p,hp,e⟩ := affine_closed C U I
    obtain ⟨b,n,d⟩ := clear_regular C U p hp ω (h p)
    apply n
    rw [e]
    exact le (show b ∈ denIdeal C U ω from d)
  obtain ⟨z,e⟩ := (show ∃ z, atGeneric C U.val z = intoField C U.val 1 • ω from
    (Ideal.eq_top_iff_one _).mp k)
  exact ⟨z,by simpa using e⟩

variable [SmoothOfRelativeDimension 1 C.hom]

theorem glue_regular (ω : Ω[K⁄ℂ]) (h : ∀ p, RegDiff C p ω) :
    ∃ w : forms C, genericForm C w = ω := by
  classical
  have ex (U : C.left.affineOpens) :
      ∃ z : Ω[Fn C U.val⁄ℂ], ∀ i : Nonempty U.val, @atGeneric C _ U.val i z = ω := by
    by_cases n : Nonempty U.val
    · obtain ⟨z,e⟩ := reg_on_affine C ω h U
      exact ⟨z,fun _ => e⟩
    exact ⟨0,fun i => (n i).elim⟩
  choose v hv using ex
  have m : v ∈ forms C := by
    intro U V i
    cases isEmpty_or_nonempty V.val with
    | inl t => exact (empty_forms C V).elim _ _
    | inr t =>
      have u : Nonempty U.val := t.map (fun x => ⟨x.val,i x.property⟩)
      apply generic_injective C V
      rw [atGeneric_res,hv U u,hv V t]
  let A := baseAffine C
  have := A.property
  refine ⟨⟨v,m⟩,?_⟩
  rw [genericForm_eq C _ A.val]
  exact hv A.val A.property
end Geometry017.Direct
