import NoObstruction017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma chart_basis (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ A] :
    ∃ b : Ω[A⁄ℂ], ∀ x : Ω[A⁄ℂ], ∃ a : A, a • b = x := by
  have : Algebra.IsStandardSmooth ℂ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have : Module.Free A Ω[A⁄ℂ] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  let e : A ≃ₗ[A] Ω[A⁄ℂ] := LinearEquiv.ofRankEq _ _ (by
    rw [Module.rank_self, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1]
    simp)
  exact ⟨e 1,fun x => ⟨e.symm x,by rw [← e.map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fraction_at (p : Pt) (U : C.left.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (m : p.val ∈ U) (f : K) (hf : inStalk C p f) :
    ∃ a b : Fn C U, f * intoField C U b = intoField C U a ∧
      intoField C U b ≠ 0 ∧ inStalk C p (intoField C U b)⁻¹ := by
  obtain ⟨z,rfl⟩ := hf
  let S := C.left.presheaf.stalk p.val
  let _ : Algebra Γ(C.left,U) S := (C.left.presheaf.germ U p.val m).hom.toAlgebra
  let M := (hU.primeIdealOf ⟨p.val,m⟩).asIdeal.primeCompl
  have : IsLocalization M S := hU.isLocalization_stalk ⟨p.val,m⟩
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj M (show S from z)
  obtain ⟨c,hc⟩ := (IsLocalization.map_units S b).exists_right_inv
  let j := (C.left.presheaf.stalkSpecializes (genericPoint_specializes p.val)).hom
  have g (x : Γ(C.left,U)) : j (algebraMap Γ(C.left,U) S x) = intoField C U x :=
    C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) x
  have k := congrArg j hc
  rw [map_mul,g,map_one] at k
  have n : intoField C U b.val ≠ 0 := left_ne_zero_of_mul_eq_one k
  refine ⟨a,b.val,?_,n,c,?_⟩
  · have t := congrArg j e
    rw [map_mul,g,g] at t
    exact t
  · exact (inv_eq_of_mul_eq_one_right k).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem smooth_chart [SmoothOfRelativeDimension 1 C.hom] (p : Pt) :
    ∃ U : C.left.Opens, IsAffineOpen U ∧ p.val ∈ U ∧
      ∃ b : Ω[Fn C U⁄ℂ], ∀ x : Ω[Fn C U⁄ℂ], ∃ a : Fn C U, a • b = x := by
  obtain ⟨U,_,V,hV,m,e,h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) p.val
  have u : U = ⊤ := by
    apply top_unique
    intro y _
    have k : C.hom p.val ∈ U := e m
    rw [Subsingleton.elim y (C.hom p.val)]
    exact k
  subst U
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv
  have h' := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (n := 1) |>.cancel_left_isIso a (C.hom.appLE ⊤ V e)).mpr h
  have : Nonempty V := ⟨⟨p.val,m⟩⟩
  let _ : Algebra ℂ Γ(C.left,V) := instAlgebraFn C V
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ Γ(C.left,V) := h'.toAlgebra 1
  exact ⟨V,hV,m,chart_basis Γ(C.left,V)⟩
end Geometry017.Direct
