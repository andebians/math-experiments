import GapAxis017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors
attribute [local instance] scalarField zeroChar gAlg gTower
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

lemma generic_inj_ring (A F : Type) [CommRing A] [IsDomain A] [Field F]
    [Algebra ℂ A] [Algebra ℂ F] [Algebra A F] [IsScalarTower ℂ A F]
    [IsFractionRing A F] [Algebra.Smooth ℂ A] :
    Function.Injective (KaehlerDifferential.map ℂ ℂ A F) := by
  have : Module.Projective A Ω[A⁄ℂ] := Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.IsTorsionFree A Ω[A⁄ℂ] := Module.Flat.isTorsionFree
  have := KaehlerDifferential.isLocalizedModule_map ℂ A F A⁰
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨s,e⟩ := (IsLocalizedModule.eq_zero_iff A⁰ _).mp h
  change (s.val : A) • x = 0 at e
  exact (smul_eq_zero.mp e).resolve_left (nonZeroDivisors.ne_zero s.property)

set_option backward.isDefEq.respectTransparency.types false in
lemma generic_injective [SmoothOfRelativeDimension 1 C.hom]
    (U : C.left.affineOpens) [Nonempty U.val] :
    Function.Injective (atGeneric C U.val) := by
  have h := HasRingHomProperty.appLE @Smooth C.hom (SmoothOfRelativeDimension.smooth 1 C.hom)
    ⟨⊤,isAffineOpen_top _⟩ U (show U.val ≤ C.hom ⁻¹ᵁ ⊤ from le_top)
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv
  have h' := (RingHom.Smooth.respectsIso |>.cancel_left_isIso a
    (C.hom.appLE ⊤ U.val le_top)).mpr h
  have : Algebra.Smooth ℂ (Fn C U.val) := h'.toAlgebra
  have : IsDomain (Fn C U.val) := inferInstanceAs (IsDomain Γ(C.left,U.val))
  have : IsFractionRing (Fn C U.val) K :=
    functionField_isFractionRing_of_isAffineOpen C.left U.val U.property
  exact generic_inj_ring (Fn C U.val) K

omit [IsIntegral C.left] in
lemma empty_forms (U : C.left.affineOpens) [hu : IsEmpty U.val] : Subsingleton Ω[Fn C U.val⁄ℂ] := by
  suffices Subsingleton (Fn C U.val) from Module.subsingleton (Fn C U.val) _
  by_contra n
  have : Nontrivial Γ(C.left,U.val) := not_subsingleton_iff_nontrivial.mp n
  obtain ⟨y⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr this
  have m : U.property.fromSpec y ∈ (U.val : Set C.left) := by
    rw [← U.property.range_fromSpec]
    exact ⟨y,rfl⟩
  exact hu.false (⟨_,m⟩ : U.val)

theorem genericForm_injective [SmoothOfRelativeDimension 1 C.hom] :
    Function.Injective (genericForm C) := by
  intro u v h
  apply Subtype.ext
  funext U
  cases isEmpty_or_nonempty U.val with
  | inl i => exact (empty_forms C U).elim _ _
  | inr i =>
    apply generic_injective C U
    rwa [genericForm_eq C u U,genericForm_eq C v U] at h

omit [IsIntegral C.left] in
lemma affine_closed [IsProper C.hom] (U : C.left.affineOpens)
    (m : Ideal Γ(C.left,U.val)) [m.IsMaximal] :
    ∃ (p : ClosedPt C) (hp : p.val ∈ U.val), (U.property.primeIdealOf ⟨p.val,hp⟩).asIdeal = m := by
  let y : ↥(Spec Γ(C.left,U.val)) := (⟨m,inferInstance⟩ : PrimeSpectrum Γ(C.left,U.val))
  let j := U.property.fromSpec
  have : IsOpenImmersion j := U.property.isOpenImmersion_fromSpec
  have e := j.isOpenEmbedding
  have c := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr (show m.IsMaximal from inferInstance)
  have a : IsLocallyClosed ({j y} : Set C.left) := by
    have h := c.isLocallyClosed.image e.isInducing e.isOpen_range.isLocallyClosed
    rw [← Set.image_singleton (f := j)]
    exact h
  have := LocallyOfFiniteType.jacobsonSpace C.hom
  have cl := isClosed_singleton_of_isLocallyClosed_singleton a
  have b : j y ∈ U.val := by
    change j y ∈ (U.val : Set C.left)
    rw [← U.property.range_fromSpec]
    exact ⟨y,rfl⟩
  refine ⟨⟨j y,cl⟩,b,?_⟩
  have eq : U.property.primeIdealOf ⟨j y,b⟩ = y :=
    e.injective (U.property.fromSpec_primeIdealOf ⟨j y,b⟩)
  exact congrArg PrimeSpectrum.asIdeal eq
end Geometry017.Direct
