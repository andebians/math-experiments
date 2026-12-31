import Finish017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
open scoped nonZeroDivisors
lemma localized_rank (A F : Type) [CommRing A] [IsDomain A] [Field F]
    [Algebra ℂ A] [Algebra ℂ F] [Algebra A F] [IsScalarTower ℂ A F]
    [IsFractionRing A F] [Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ A] :
    Module.rank F Ω[F⁄ℂ] = 1 := by
  have : Algebra.IsStandardSmooth ℂ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have : Module.Free A Ω[A⁄ℂ] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  let e₀ : A ≃ₗ[A] Ω[A⁄ℂ] := LinearEquiv.ofRankEq _ _ (by
    rw [Module.rank_self, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1]
    simp)
  let b := (Module.Basis.singleton Unit A).map e₀
  have := KaehlerDifferential.isLocalizedModule_map ℂ A F A⁰
  let e := Module.Basis.ofIsLocalizedModule F A⁰ (KaehlerDifferential.map ℂ ℂ A F) b
  rw [rank_eq_card_basis e]
  simp

variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

set_option backward.isDefEq.respectTransparency.types false in
lemma scalar_generic (U : C.left.Opens) [Nonempty U] (c : ℂ) :
    C.left.germToFunctionField U (algebraMap ℂ (Fn C U) c) = constants C c := by
  have n : Nonempty (⊤ : C.left.Opens) := ⟨⟨Classical.arbitrary C.left, trivial⟩⟩
  have e := (res C (U := ⊤) (V := U) le_top).commutes c
  rw [← e]
  exact C.left.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top))
    (genericPoint C.left) _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem generic_rank [SmoothOfRelativeDimension 1 C.hom] :
    Module.rank K Ω[K⁄ℂ] = 1 := by
  let p := genericPoint C.left
  obtain ⟨U,_,V,hV,m,e,h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) p
  have u : U = ⊤ := by
    apply top_unique
    intro y _
    have k : C.hom p ∈ U := e m
    rw [Subsingleton.elim y (C.hom p)]
    exact k
  subst U
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv
  have h' := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (n := 1) |>.cancel_left_isIso a (C.hom.appLE ⊤ V e)).mpr h
  have : Nonempty V := ⟨⟨p,m⟩⟩
  let _ : Algebra ℂ Γ(C.left,V) := instAlgebraFn C V
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ Γ(C.left,V) := h'.toAlgebra 1
  have := functionField_isFractionRing_of_isAffineOpen C.left V hV
  have : IsScalarTower ℂ Γ(C.left,V) K := IsScalarTower.of_algebraMap_eq fun c =>
    (scalar_generic C V c).symm
  exact localized_rank Γ(C.left,V) K
end Geometry017.Direct
