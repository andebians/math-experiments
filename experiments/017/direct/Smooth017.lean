import Geometric017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory IsLocalRing
variable {R A : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsJacobsonRing R]
  [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra R A] [Algebra.Etale R A]

lemma etale_prime (nf : ¬IsField R) (q : Ideal A) [q.IsMaximal] :
    IsDiscreteValuationRing (Localization.AtPrime q) := by
  classical
  have flat : Module.Flat R A := by infer_instance
  have inj : Function.Injective (algebraMap R A) := FaithfulSMul.algebraMap_injective R A
  have nA : ¬IsField A := by
    intro h
    let _ := h.toField
    have : Module.Finite R A := finite_of_finite_type_of_isJacobsonRing R A
    apply nf
    apply Ring.isField_iff_maximal_bot.mpr
    have z := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (⊥ : Ideal A)
    rwa [Ideal.comap_bot_of_injective _ inj] at z
  let p := q.under R
  have : q.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have eq := ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  have nL : ¬IsField (Localization.AtPrime q) := by
    exact IsLocalization.AtPrime.not_isField A (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance nA : q ≠ ⊥) _
  apply (IsDiscreteValuationRing.TFAE _ nL).out 4 0 |>.mp
  rw [← eq]
  exact Submodule.IsPrincipal.map_ringHom _ inferInstance

end Geometry017.Direct
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory IsLocalRing

lemma affine_dvr {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (f : ℂ →+* A) (h : RingHom.IsStandardSmoothOfRelativeDimension 1 f)
    (q : Ideal A) [q.IsMaximal] : IsDiscreteValuationRing (Localization.AtPrime q) := by
  obtain ⟨g,_,et⟩ := h.exists_etale_mvPolynomial
  let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  let u : Polynomial ℂ →+* A := g.comp e.toAlgHom.toRingHom
  have eu : u.Etale := RingHom.Etale.stableUnderComposition e.toAlgHom.toRingHom g (RingHom.Etale.of_bijective (f := e.toAlgHom.toRingHom) e.bijective) et
  let _ := u.toAlgebra
  have := eu.toAlgebra
  exact etale_prime (Polynomial.not_isField ℂ) q

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem smooth_dvr (C : Model) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] : StalkDVR C := by
  have := noeth_of_proper C
  intro p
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
  let x : V := ⟨p.val,m⟩
  let q := (hV.primeIdealOf x).asIdeal
  have : Nonempty V := ⟨x⟩
  have : q.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed x p.property
  have : IsNoetherianRing Γ(C.left,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  have := affine_dvr _ h' q
  let _ : Algebra Γ(C.left,V) (C.left.presheaf.stalk p.val) :=
    (C.left.presheaf.germ V p.val m).hom.toAlgebra
  have : IsLocalization.AtPrime (C.left.presheaf.stalk p.val) q := hV.isLocalization_stalk x
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (C.left.presheaf.stalk p.val))
end Geometry017.Direct

namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory IsLocalRing
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

theorem smooth_cotangent : CotangentOne C := by
  intro p
  have := smooth_dvr C p
  exact IsLocalRing.finrank_CotangentSpace_eq_one _

def principalOnCurve (f : C.left.functionField) : ClosedPt C →₀ ℤ :=
  have := noeth_of_proper C
  actualPrincipal (smooth_dvr C) f

def PrincipalDegree : Prop :=
  ∀ f : C.left.functionField, f ≠ 0 →
    ∑ p ∈ (principalOnCurve C f).support, principalOnCurve C f p = 0

def SmoothGeometry : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → PrincipalDegree X ∧ Nonempty (VectorField X)

theorem remaining_of_smooth (h : SmoothGeometry) : RemainingGeometry := by
  intro X i pr sm g
  obtain ⟨deg,v⟩ := h X g
  exact ⟨⟨smooth_dvr X,deg⟩,v⟩

theorem axis_smooth (h : SmoothGeometry) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_reduced (remaining_of_smooth h)
end Geometry017.Direct
