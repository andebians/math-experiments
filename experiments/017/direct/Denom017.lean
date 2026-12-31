import GapAxis017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar gAlg gTower
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

def RegDiff (p : ClosedPt C) (ω : Ω[K⁄ℂ]) : Prop :=
  ∃ a f : K, inStalk C p a ∧ inStalk C p f ∧ a • KaehlerDifferential.D ℂ K f = ω

set_option backward.isDefEq.respectTransparency.types false in
lemma fraction_outside (p : ClosedPt C) (U : C.left.affineOpens)
    [Nonempty U.val] (m : p.val ∈ U.val) (f : K) (hf : inStalk C p f) :
    ∃ a b : Fn C U.val, f * intoField C U.val b = intoField C U.val a ∧
      b ∉ (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal := by
  obtain ⟨z,rfl⟩ := hf
  let S := C.left.presheaf.stalk p.val
  let _ : Algebra Γ(C.left,U.val) S := (C.left.presheaf.germ U.val p.val m).hom.toAlgebra
  let M := (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal.primeCompl
  have : IsLocalization M S := U.property.isLocalization_stalk ⟨p.val,m⟩
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj M (show S from z)
  let j := (C.left.presheaf.stalkSpecializes (genericPoint_specializes p.val)).hom
  have g (x : Γ(C.left,U.val)) : j (algebraMap Γ(C.left,U.val) S x) = intoField C U.val x :=
    C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) x
  have t := congrArg j e
  rw [map_mul,g,g] at t
  exact ⟨a,b.val,t,b.property⟩

lemma clear_d {F : Type} [Field F] [Algebra ℂ F] {x b a : F} (e : x*b = a) :
    (b*b) • KaehlerDifferential.D ℂ F x =
      b • KaehlerDifferential.D ℂ F a - a • KaehlerDifferential.D ℂ F b := by
  subst a
  rw [Derivation.leibniz,smul_add,← mul_smul,← mul_smul,mul_comm b x,add_sub_cancel_left]

set_option maxHeartbeats 800000 in
lemma clear_regular (U : C.left.affineOpens) [Nonempty U.val]
    (p : ClosedPt C) (m : p.val ∈ U.val) (ω : Ω[K⁄ℂ]) (h : RegDiff C p ω) :
    ∃ b : Fn C U.val, b ∉ (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal ∧
      ∃ z, atGeneric C U.val z = intoField C U.val b • ω := by
  obtain ⟨a,f,ha,hf,rfl⟩ := h
  obtain ⟨r,s,es,ns⟩ := fraction_outside C p U m a ha
  obtain ⟨u,v,ev,nv⟩ := fraction_outside C p U m f hf
  let M := (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal.primeCompl
  refine ⟨s*(v*v),M.mul_mem ns (M.mul_mem nv nv),
    r • (v • KaehlerDifferential.D ℂ (Fn C U.val) u -
      u • KaehlerDifferential.D ℂ (Fn C U.val) v),?_⟩
  rw [atGeneric_mul,map_sub,atGeneric_mul,atGeneric_mul,atGeneric_d,atGeneric_d,
    ← clear_d ev,← es,map_mul,map_mul,← mul_smul,← mul_smul]
  rw [show a * intoField C U.val s * (intoField C U.val v * intoField C U.val v) =
    intoField C U.val s * (intoField C U.val v * intoField C U.val v) * a by ring]
end Geometry017.Direct
