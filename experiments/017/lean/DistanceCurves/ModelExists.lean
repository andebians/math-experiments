import DistanceCurves.Generic.Statement
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import DistanceCurves.Line
import DistanceCurves.DedekindSmooth

/-!
# A smooth proper model of a function field in one variable

Let `K` be a field containing `ℂ` and let `t ∈ K` be transcendental such that `K` is finite over
`ℂ(t)`. We construct an integral scheme `C`, proper and smooth of relative dimension one over `ℂ`,
with function field `K`.

The element `t` defines a morphism `g : Spec K ⟶ P` to the projective line, and `C` is the
normalization of `P` in `K` (the relative normalization of `g` in Mathlib). The line is covered by
two affine charts. Their coordinate rings `A` are polynomial rings, embedded in `K` as `ℂ[t]` and
`ℂ[t⁻¹]`, and the preimage of a chart in `C` is affine with coordinate ring `B`, the integral
closure of `A` in `K`.

* Since `K` is a finite separable extension of the fraction field `ℂ(t)` of `A`, the ring `B` is a
  Dedekind domain with fraction field `K`, it is a finite `A`-module, and it is not a field
  (`chart_algebra`).
* Hence `C ⟶ P` is finite, and `C` is proper over `ℂ` because `P` is.
* A Dedekind domain that is finitely generated over `ℂ` and not a field is smooth of relative
  dimension one (`smooth_of_dedekind`), and smoothness is local on `C`.
* The function field of `C` is the fraction field of `B`, that is `K`.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace DistanceCurves.ModelExists

/-! ## Commutative algebra: one chart -/

section Algebra
open Polynomial

/-- Adjoining `t⁻¹` gives the same field as adjoining `t`. -/
lemma adjoin_inv {K : Type} [Field K] [Algebra ℂ K] (t : K) :
    IntermediateField.adjoin ℂ {t⁻¹} = IntermediateField.adjoin ℂ {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra ℂ K]
  [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K] [IsIntegralClosure B A K]

/-- Let `A` be a polynomial ring `ℂ[X]`, embedded in `K` by `X ↦ s` with `s` transcendental and
`K` finite over `ℂ(s)`. The integral closure `B` of `A` in `K` is a Dedekind domain with fraction
field `K`; it is a finite `A`-module and not a field. -/
theorem chart_algebra (s : K) (hs : Transcendental ℂ s)
    [Module.Finite (IntermediateField.adjoin ℂ {s}) K]
    (e : ℂ[X] ≃+* A) (he : ∀ f, algebraMap A K (e f) = aeval s f) :
    IsDedekindDomain B ∧ Module.Finite A B ∧ IsFractionRing B K ∧ ¬ IsField B := by
  have inj : Function.Injective (algebraMap A K) := by
    intro a b h
    obtain ⟨f, rfl⟩ := e.surjective a
    obtain ⟨g, rfl⟩ := e.surjective b
    rw [he, he] at h
    rw [transcendental_iff_injective.mp hs h]
  have dA : IsDomain A := e.symm.toMulEquiv.isDomain ℂ[X]
  have pA : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e e.surjective
  have nA : ¬ IsField A := fun h => Polynomial.not_isField ℂ (e.toMulEquiv.isField h)
  have dB : IsDomain B :=
    (IsIntegralClosure.algebraMap_injective B A K).isDomain (algebraMap B K)
  have iB : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A K
  -- The field `L = ℂ(s)` is the fraction field of `A`.
  let L := IntermediateField.adjoin ℂ {s}
  have mem (a : A) : algebraMap A K a ∈ L.toSubfield := by
    obtain ⟨f, rfl⟩ := e.surjective a
    rw [he]
    exact IntermediateField.algebra_adjoin_le_adjoin ℂ _ (aeval_mem_adjoin_singleton ℂ s)
  let _ : Algebra A L := ((algebraMap A K).codRestrict L.toSubfield mem).toAlgebra
  have tower : IsScalarTower A L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have faith : FaithfulSMul A L := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    exact inj (congrArg (algebraMap L K) h)
  have frac : IsFractionRing A L := by
    refine IsFractionRing.of_field A L fun z => ?_
    obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ z.1).mp z.2
    refine ⟨e p, e q, (algebraMap L K).injective ?_⟩
    rw [map_div₀, ← IsScalarTower.algebraMap_apply A L K, ← IsScalarTower.algebraMap_apply A L K,
      he, he]
    exact h
  have char : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have nB : ¬ IsField B := by
    intro h
    refine nA (isField_of_isIntegral_of_isField (R := A) (S := B) ?_ h)
    refine Function.Injective.of_comp (f := algebraMap B K) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact inj
  exact ⟨IsIntegralClosure.isDedekindDomain A L K B, IsIntegralClosure.finite A L K B,
    IsIntegralClosure.isFractionRing_of_finite_extension A L K B, nB⟩

end Algebra

/-! ## The sections of the normalization over an affine open -/

section Sections
variable {K : Type} [Field K] {P : Scheme.{0}} (g : Spec (.of K) ⟶ P)
  (U : P.Opens) (h : (⊤ : (Spec (.of K)).Opens) ≤ g ⁻¹ᵁ U)

/-- The value in `K` of a section of `P` over `U`. -/
def evalBase : Γ(P, U) →+* K := (g.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

/-- The sections of `Spec K` over the preimage of `U`, which is everything, as elements of `K`. -/
def evalPreimage : Γ(Spec (.of K), g ⁻¹ᵁ U) →+* K :=
  ((Spec (.of K)).presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

/-- Every element of `K` is the value of exactly one section over the preimage of `U`. -/
lemma evalPreimage_bijective : Function.Bijective (evalPreimage g U h) := by
  have i : IsIso (homOfLE h) := ⟨homOfLE le_top, rfl, rfl⟩
  exact ConcreteCategory.bijective_of_isIso
    ((Spec (.of K)).presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso (.of K)).hom)

/-- Pulling a section of `P` back to the preimage of `U` does not change its value. -/
lemma evalPreimage_comp : (evalPreimage g U h).comp (g.app U).hom = evalBase g U h := by
  unfold evalPreimage evalBase
  rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map_assoc]

variable [QuasiCompact g] [QuasiSeparated g]

include h in
/-- The point of the normalization defined by `g` lies over `U`. -/
lemma top_le : (⊤ : (Spec (.of K)).Opens) ≤ g.toNormalization ⁻¹ᵁ g.fromNormalization ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
  exact h

/-- The value in `K` of a section of the normalization over the preimage of `U`. -/
def evalNormal : Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) →+* K :=
  (g.toNormalization.appLE (g.fromNormalization ⁻¹ᵁ U) ⊤ (top_le g U h) ≫
    (Scheme.ΓSpecIso (.of K)).hom).hom

/-- Pulling a section of `P` back to the normalization does not change its value. -/
lemma evalNormal_comp :
    (evalNormal g U h).comp (g.fromNormalization.app U).hom = evalBase g U h := by
  unfold evalNormal evalBase
  rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE_assoc]
  simp only [Scheme.Hom.toNormalization_fromNormalization]

variable (hU : IsAffineOpen U)

/-- Mathlib identifies the sections of the normalization over `U` with the integral closure of
`Γ(P, U)` in the sections of `Spec K` over the preimage of `U`. This identification is compatible
with the values in `K`. -/
lemma evalNormal_eq (b : Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U)) :
    letI := (g.app U).hom.toAlgebra
    evalNormal g U h b = evalPreimage g U h ((g.normalizationObjIso hU).hom b).1 := by
  let _ := (g.app U).hom.toAlgebra
  have k := congrArg (fun m => (m ≫ (Spec (.of K)).presheaf.map (homOfLE h).op ≫
    (Scheme.ΓSpecIso (.of K)).hom).hom b) (g.normalizationObjIso_hom_val hU)
  simp only [Scheme.Hom.appLE_map_assoc] at k
  exact k.symm

include hU in
/-- A section of the normalization over an affine open `U` is determined by its value. -/
lemma evalNormal_injective : Function.Injective (evalNormal g U h) := by
  let _ := (g.app U).hom.toAlgebra
  intro a b e
  rw [evalNormal_eq g U h hU, evalNormal_eq g U h hU] at e
  exact (ConcreteCategory.bijective_of_isIso (g.normalizationObjIso hU).hom).1
    (Subtype.ext ((evalPreimage_bijective g U h).1 e))

include hU in
/-- Every element of `K` that is integral over `Γ(P, U)` is the value of a section of the
normalization. -/
lemma exists_of_integral (x : K) (hx : (evalBase g U h).IsIntegralElem x) :
    ∃ b, evalNormal g U h b = x := by
  let _ := (g.app U).hom.toAlgebra
  obtain ⟨y, rfl⟩ := (evalPreimage_bijective g U h).2 x
  have hy : _root_.IsIntegral Γ(P, U) y := by
    obtain ⟨p, mp, hp⟩ := hx
    refine ⟨p, mp, (evalPreimage_bijective g U h).1 ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    rw [← evalPreimage_comp] at hp
    exact hp
  obtain ⟨b, hb⟩ :=
    (ConcreteCategory.bijective_of_isIso (g.normalizationObjIso hU).hom).2 ⟨y, hy⟩
  exact ⟨b, by rw [evalNormal_eq g U h hU, hb]⟩

include hU in
/-- The structure of the normalization over one chart `U` of the projective line: the ring of
sections is a Dedekind domain, but not a field, it is finite over `Γ(P, U)`, and its fraction field
is `K`. By the previous lemmas this is the integral closure of `Γ(P, U)` in `K`, so
`chart_algebra` applies. -/
theorem chart_normalization [Algebra ℂ K] (s : K) (hs : Transcendental ℂ s)
    [Module.Finite (IntermediateField.adjoin ℂ {s}) K] (e : Polynomial ℂ ≃+* Γ(P, U))
    (he : ∀ f, evalBase g U h (e f) = Polynomial.aeval s f) :
    IsDedekindDomain Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) ∧
      (g.fromNormalization.app U).hom.Finite ∧
      @IsFractionRing Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) _ K _
        (evalNormal g U h).toAlgebra ∧
      ¬ IsField Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) := by
  let _ : Algebra Γ(P, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) :=
    (g.fromNormalization.app U).hom.toAlgebra
  let _ : Algebra Γ(P, U) K := (evalBase g U h).toAlgebra
  let _ : Algebra Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) K := (evalNormal g U h).toAlgebra
  have tower : IsScalarTower Γ(P, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) K :=
    IsScalarTower.of_algebraMap_eq fun a => (DFunLike.congr_fun (evalNormal_comp g U h) a).symm
  have closure : IsIntegralClosure Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) Γ(P, U) K := by
    refine ⟨evalNormal_injective g U h hU, fun {x} => ⟨exists_of_integral g U h hU x, ?_⟩⟩
    rintro ⟨b, rfl⟩
    have ib : _root_.IsIntegral Γ(P, U) b := g.fromNormalization.isIntegral_app U hU b
    exact ib.algebraMap
  exact chart_algebra s hs e he

end Sections

/-! ## Global properties from the charts -/

set_option backward.isDefEq.respectTransparency.types false in
/-- An affine morphism is finite if it is finite over the members of an affine cover. -/
lemma finite_of_charts {X Y : Scheme.{0}} (f : X ⟶ Y) [IsAffineHom f] {ι : Type}
    (U : ι → Y.affineOpens) (cover : ⨆ i, (U i).1 = ⊤)
    (fin : ∀ i, (f.app (U i).1).hom.Finite) : IsFinite f := by
  refine HasAffineProperty.of_iSup_eq_top (P := @IsFinite) U cover fun i => ⟨?_, ?_⟩
  · exact (U i).2.preimage f
  · rw [morphismRestrict_appTop]
    refine (RingHom.finite_respectsIso.cancel_right_isIso (f.app ((U i).1.ι ''ᵁ ⊤)) _).mpr ?_
    rw [Scheme.Opens.ι_image_top]
    exact fin i

/-- A scheme locally of finite type over `ℂ` is smooth of relative dimension one if it is covered
by affine open sets whose coordinate rings are Dedekind domains, but not fields. -/
lemma smooth_of_charts {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] {ι : Type}
    (V : ι → X.affineOpens) (cover : ⨆ i, (V i).1 = ⊤)
    (ded : ∀ i, IsDedekindDomain Γ(X, (V i).1)) (nf : ∀ i, ¬ IsField Γ(X, (V i).1)) :
    SmoothOfRelativeDimension 1 f := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) V cover fun i => ?_
  have ft : (f.appLE ⊤ (V i).1 le_top).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top _) (V i).2 le_top
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv
  have smooth := smooth_of_dedekind Γ(X, (V i).1) (a ≫ f.appLE ⊤ (V i).1 le_top).hom
    ((RingHom.finiteType_respectsIso.cancel_left_isIso a _).mpr ft) (nf i)
  have loc := HasRingHomProperty.Spec_iff.mp smooth
  exact ((HasRingHomProperty.isLocal_ringHomProperty
    (@SmoothOfRelativeDimension 1)).respectsIso.cancel_left_isIso a _).mp loc

/-- The constants in the function field are the germs of the constants over any open set. -/
lemma germ_constants (C : Geometry017.Model) [IsIntegral C.left] (V : C.left.Opens) [Nonempty V]
    (c : ℂ) :
    C.left.germToFunctionField V
      (C.hom.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = Geometry017.constants C c := by
  have n : Nonempty (⊤ : C.left.Opens) := ⟨⟨Classical.arbitrary C.left, trivial⟩⟩
  rw [← C.hom.appLE_map (le_top : (⊤ : C.left.Opens) ≤ C.hom ⁻¹ᵁ ⊤)
    (homOfLE (le_top : V ≤ ⊤)).op]
  exact C.left.presheaf.germ_res_apply (homOfLE (show V ≤ ⊤ from le_top))
    (genericPoint C.left) _ _

/-- At a `K`-valued point of a scheme over `ℂ` the constants have the expected values. -/
lemma constants_at_point {K : Type} [Field K] [Algebra ℂ K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of ℂ)) (q : Spec (.of K) ⟶ X)
    (hq : q ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
    (V : X.Opens) (hV : (⊤ : (Spec (.of K)).Opens) ≤ q ⁻¹ᵁ V) (e : V ≤ f ⁻¹ᵁ ⊤) (c : ℂ) :
    (q.appLE V ⊤ hV ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
      (f.appLE ⊤ V e ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = algebraMap ℂ K c := by
  have k : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appLE ⊤ V e ≫ q.appLE V ⊤ hV ≫
      (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom (algebraMap ℂ K) := by
    rw [Scheme.Hom.appLE_comp_appLE_assoc]
    simp only [hq]
    have t : (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))).appTop := Scheme.Hom.appLE_eq_app _
    rw [t, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun m => m.hom c) k

/-! ## The model -/

section Model
variable {K : Type} [Field K] [Algebra ℂ K] (P : Geometry017.Model) (g : Spec (.of K) ⟶ P.left)
  [QuasiCompact g] [QuasiSeparated g]

/-- The normalization of `P` in `K`, as a scheme over `ℂ`. -/
abbrev model : Geometry017.Model := Over.mk (g.fromNormalization ≫ P.hom)

variable (hg : g ≫ P.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))
  (U : P.left.Opens) (h : (⊤ : (Spec (.of K)).Opens) ≤ g ⁻¹ᵁ U)

include hg in
/-- The constants on a chart of the normalization have the expected values in `K`. -/
lemma evalNormal_constants (c : ℂ) :
    evalNormal g U h ((model P g).hom.appLE ⊤ (g.fromNormalization ⁻¹ᵁ U) le_top
      ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = algebraMap ℂ K c :=
  constants_at_point (g.fromNormalization ≫ P.hom) g.toNormalization
    (by rw [Scheme.Hom.toNormalization_fromNormalization_assoc, hg]) _ _ _ c

include hg in
/-- The function field of the normalization is `K`, compatibly with the constants. -/
lemma functionField_model (hU : IsAffineOpen U) [IsIntegral (model P g).left]
    (frac : @IsFractionRing Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) _ K _
      (evalNormal g U h).toAlgebra) :
    ∃ e : K ≃+* (model P g).left.functionField,
      ∀ c : ℂ, e (algebraMap ℂ K c) = Geometry017.constants (model P g) c := by
  let C := model P g
  let V : C.left.Opens := g.fromNormalization ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage g.fromNormalization
  have ne : Nonempty V :=
    ⟨⟨g.toNormalization (IsLocalRing.closedPoint K), top_le g U h trivial⟩⟩
  let _ : Algebra Γ(C.left, V) K := (evalNormal g U h).toAlgebra
  have fracK : IsFractionRing Γ(C.left, V) K := frac
  have fracC : IsFractionRing Γ(C.left, V) C.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen C.left V hV
  let e : K ≃ₐ[Γ(C.left, V)] C.left.functionField :=
    IsLocalization.algEquiv (nonZeroDivisors Γ(C.left, V)) K C.left.functionField
  refine ⟨e.toRingEquiv, fun c => ?_⟩
  rw [← evalNormal_constants P g hg U h c, ← germ_constants C V c]
  exact e.commutes _

end Model

end DistanceCurves.ModelExists

namespace DistanceCurves
open ModelExists

/-- A finite extension `K` of a rational function field `ℂ(t)` is the function field of an
integral scheme that is proper and smooth of relative dimension one over `ℂ`. The isomorphism is
compatible with the embeddings of the constants. -/
theorem exists_model (K : Type) [Field K] [Algebra ℂ K] (t : K) (ht : Transcendental ℂ t)
    [Module.Finite (IntermediateField.adjoin ℂ {t}) K] :
    ∃ (C : Geometry017.Model) (_ : IsIntegral C.left), IsProper C.hom ∧
      SmoothOfRelativeDimension 1 C.hom ∧
      ∃ e : K ≃+* C.left.functionField,
        ∀ c : ℂ, e (algebraMap ℂ K c) = Geometry017.constants C c := by
  -- The projective line `P` with its charts `U 0`, `U 1` and the point `g` given by `t`.
  obtain ⟨P, g, U, h, e, proper, hg, cover, he⟩ := exists_line K t ht
  have qs : QuasiSeparatedSpace P.left := quasiSeparatedSpace_of_quasiSeparated P.hom
  -- The coordinate of chart `i` has the value `s i`, and `K` is finite over `ℂ(s i) = ℂ(t)`.
  let s (i : Fin 2) : K := if i = 0 then t else t⁻¹
  have hs (i) : Transcendental ℂ (s i) := by
    by_cases hi : i = 0
    · simpa [s, hi] using ht
    · simpa [s, hi, Transcendental, IsAlgebraic.inv_iff] using ht
  have adj (i) : IntermediateField.adjoin ℂ {s i} = IntermediateField.adjoin ℂ {t} := by
    by_cases hi : i = 0 <;> simp [s, hi, adjoin_inv]
  have fin (i) : Module.Finite (IntermediateField.adjoin ℂ {s i}) K := by
    rw [adj i]
    infer_instance
  -- The normalization over the two charts; in particular it is finite over `P`, hence proper.
  have chart (i) := chart_normalization g (U i).1 (h i) (U i).2 (s i) (hs i) (e i) (he i)
  have finite : IsFinite g.fromNormalization :=
    finite_of_charts g.fromNormalization U cover fun i => (chart i).2.1
  have integral : IsIntegral (model P g).left := inferInstanceAs (IsIntegral g.normalization)
  have pr : IsProper (model P g).hom := inferInstanceAs (IsProper (g.fromNormalization ≫ P.hom))
  -- The preimages of the charts cover the normalization, and it is smooth on each of them.
  let V (i) : (model P g).left.affineOpens :=
    ⟨g.fromNormalization ⁻¹ᵁ (U i).1, (U i).2.preimage g.fromNormalization⟩
  have coverV : ⨆ i, (V i).1 = ⊤ := by
    change ⨆ i, g.fromNormalization ⁻¹ᵁ (U i).1 = ⊤
    rw [← Scheme.Hom.preimage_iSup, cover]
    rfl
  have smooth : SmoothOfRelativeDimension 1 (model P g).hom :=
    smooth_of_charts (model P g).hom V coverV (fun i => (chart i).1) (fun i => (chart i).2.2.2)
  exact ⟨model P g, integral, pr, smooth,
    functionField_model P g hg (U 0).1 (h 0) (U 0).2 (chart 0).2.2.1⟩

end DistanceCurves
