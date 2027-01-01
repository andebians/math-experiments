import DistanceCurves.Definitions
import DistanceCurves.Generic.LocalOrders
import DistanceCurves.Generic.GlobalForms

/-!
# Differentials of the first kind and global differentials

The genus of a function field `K` over `ℂ` was defined through its valuation rings: it is the
dimension of the space of those differentials that are regular at every valuation ring of `K`
containing the constants. This file shows that this number

* depends only on the isomorphism class of `K` over `ℂ` (`genus_congr`), and
* agrees, for the function field of a smooth proper integral curve `C`, with the dimension of the
  space of global differentials on `C` (`genus_functionField`).

For the first statement, an isomorphism `K ≃ L` transports differentials, and it preserves
regularity because the preimage of a valuation ring of `L` is a valuation ring of `K`.

For the second statement, both spaces are compared inside the differentials of the function field.
A global differential on `C` is determined by its value at the generic point, and a differential
`ω` of the function field comes from a global one if and only if it is regular at every closed
point `p`, that is, `ω = a df` with `a` and `f` in the local ring at `p` (`global_iff` in
`DistanceCurves/Generic/GlobalForms.lean`). So two facts are needed.

* Every valuation ring `O` that contains the constants contains the local ring at some closed
  point. By the valuative criterion of properness the generic point extends to a morphism
  `Spec O ⟶ C`; the local ring at the image `x` of the closed point of `Spec O` lies in `O`, and
  the local ring at a closed specialization of `x` is smaller still. Hence a differential that is
  regular at all closed points is regular at `O`.
* The local ring at a closed point is itself a valuation ring containing the constants, because
  `C` is smooth of dimension one. A differential that is regular at this valuation ring is a sum
  of terms `a df`; a local parameter `t` and the derivation `d/dt`, which preserves the local ring,
  turn this sum into a single term `b dt`.
-/

set_option autoImplicit false
noncomputable section

namespace DistanceCurves.Places

/-! ## Transport along an isomorphism of fields -/

section Transport
variable {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]

/-- The map `a db ↦ e(a) d(e(b))` on differentials induced by a homomorphism `e` of fields. -/
def pushForm (e : K →ₐ[ℂ] L) : Ω[K⁄ℂ] →ₗ[ℂ] Ω[L⁄ℂ] :=
  letI := e.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ K L := .of_algHom e
  (KaehlerDifferential.map ℂ ℂ K L).restrictScalars ℂ

lemma pushForm_d (e : K →ₐ[ℂ] L) (f : K) :
    pushForm e (KaehlerDifferential.D ℂ K f) = KaehlerDifferential.D ℂ L (e f) := by
  let _ := e.toRingHom.toAlgebra
  have : IsScalarTower ℂ K L := .of_algHom e
  exact KaehlerDifferential.map_D ℂ ℂ K L f

lemma pushForm_smul (e : K →ₐ[ℂ] L) (a : K) (ω : Ω[K⁄ℂ]) :
    pushForm e (a • ω) = e a • pushForm e ω := by
  let _ := e.toRingHom.toAlgebra
  have : IsScalarTower ℂ K L := .of_algHom e
  change KaehlerDifferential.map ℂ ℂ K L (a • ω) = _
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul L a _).symm

/-- Transport along an isomorphism is undone by transport along its inverse. -/
lemma pushForm_symm (e : K ≃ₐ[ℂ] L) (ω : Ω[K⁄ℂ]) :
    pushForm e.symm.toAlgHom (pushForm e.toAlgHom ω) = ω := by
  have m : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D ℂ K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction m using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨f, rfl⟩ := h
    simp [pushForm_d]
  | zero => simp
  | add α β _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul a ω _ h =>
    rw [pushForm_smul, pushForm_smul, h]
    simp

/-- If `ω` is regular at the preimage of the valuation ring `O`, then its image is regular
at `O`. -/
lemma pushForm_regularAt (e : K →ₐ[ℂ] L) (O : ValuationSubring L) {ω : Ω[K⁄ℂ]}
    (h : ω ∈ regularAt K (O.comap e.toRingHom)) : pushForm e ω ∈ regularAt L O := by
  unfold regularAt at h
  induction h using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨f, hf, rfl⟩ := h
    rw [pushForm_d]
    exact Submodule.subset_span ⟨e f, hf, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add α β _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul a ω _ h =>
    change pushForm e (a.val • ω) ∈ _
    rw [pushForm_smul]
    exact (regularAt L O).smul_mem (⟨e a.val, a.property⟩ : O.toSubring) h

/-- Differentials of the first kind go to differentials of the first kind. -/
lemma pushForm_firstKind (e : K →ₐ[ℂ] L) {ω : Ω[K⁄ℂ]} (h : ω ∈ firstKind K) :
    pushForm e ω ∈ firstKind L := by
  intro O hO
  refine pushForm_regularAt e O (h _ fun c => ?_)
  change e (algebraMap ℂ K c) ∈ O
  rw [e.commutes]
  exact hO c

/-- One inequality of `genus_congr`; the other one is this lemma for the inverse of `e`. -/
lemma genus_le (e : K ≃ₐ[ℂ] L) : genus K ≤ genus L := by
  let T : firstKind K →ₗ[ℂ] firstKind L :=
    (pushForm e.toAlgHom).restrict fun _ h => pushForm_firstKind e.toAlgHom h
  refine T.rank_le_of_injective fun α β h => Subtype.ext ?_
  rw [← pushForm_symm e α.val, ← pushForm_symm e β.val]
  exact congrArg (fun γ => pushForm e.symm.toAlgHom γ.val) h

end Transport

/-! ## The valuation rings of the function field of a curve -/

section Curve
open Geometry017 Geometry017.Direct AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom]
local notation "K" => C.left.functionField

set_option backward.isDefEq.respectTransparency.types false in
/-- The valuative criterion: every valuation ring of the function field that contains the
constants contains the local ring at some point of the curve. -/
lemma exists_center (O : ValuationSubring K) (hO : ∀ c : ℂ, constants C c ∈ O) :
    ∃ x : C.left, ∀ a : C.left.presheaf.stalk x,
      C.left.presheaf.stalkSpecializes (genericPoint_specializes x) a ∈ O := by
  let b : ℂ →+* O := (constants C).codRestrict O.toSubring hO
  let j := CommRingCat.ofHom (algebraMap O K)
  let η := genericPoint C.left
  -- the generic point `Spec K ⟶ C` and the structure morphism `Spec O ⟶ Spec ℂ`
  have sq : CommSq (C.left.fromSpecStalk η) (Spec.map j) C.hom
      (Spec.map (CommRingCat.ofHom b)) := by
    constructor
    rw [generic_over_base, ← Spec.map_comp]
    rfl
  have proper : IsProper C.hom := inferInstance
  rw [IsProper.eq_valuativeCriterion] at proper
  have lift : sq.HasLift := proper.1.1.1.existence (ValuativeCommSq.mk O K _ _ sq)
  let g := sq.lift
  -- the centre of `O` on the curve
  let x := g (IsLocalRing.closedPoint O)
  have eq : Scheme.stalkClosedPointTo g ≫ j =
      C.left.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    apply Spec.map_injective
    apply (cancel_mono (C.left.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    change Spec.map j ≫ Spec.map (Scheme.stalkClosedPointTo g) ≫
      C.left.fromSpecStalk (g (IsLocalRing.closedPoint O)) = _
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact sq.fac_left
  refine ⟨x, fun a => ?_⟩
  rw [← eq]
  exact (Scheme.stalkClosedPointTo g a).property

/-- Every valuation ring of the function field that contains the constants contains the local
ring at some closed point of the curve. -/
lemma exists_closed_center (O : ValuationSubring K) (hO : ∀ c : ℂ, constants C c ∈ O) :
    ∃ p : ClosedPt C, ∀ f : K, inStalk C p f → f ∈ O := by
  obtain ⟨x, hx⟩ := exists_center C O hO
  have := noeth_of_proper C
  obtain ⟨y, m, cl⟩ := (isClosed_closure (s := ({x} : Set C.left))).exists_closed_singleton
    ⟨x, subset_closure (Set.mem_singleton _)⟩
  have s : x ⤳ y := specializes_iff_mem_closure.mpr m
  refine ⟨⟨y, cl⟩, ?_⟩
  rintro f ⟨a, rfl⟩
  have e : C.left.presheaf.stalkSpecializes (genericPoint_specializes x)
      (C.left.presheaf.stalkSpecializes s a) =
      C.left.presheaf.stalkSpecializes (genericPoint_specializes y) a := by
    change (C.left.presheaf.stalkSpecializes s ≫
      C.left.presheaf.stalkSpecializes (genericPoint_specializes x)) a = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  rw [← e]
  exact hx _

variable [SmoothOfRelativeDimension 1 C.hom]

/-- The local ring at a closed point of a smooth curve, as a valuation ring of the function
field. -/
def stalkRing (p : ClosedPt C) : ValuationSubring K where
  carrier := {f | inStalk C p f}
  zero_mem' := ⟨0, map_zero _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, map_neg _ a⟩
  mem_or_inv_mem' f := by
    -- one of `f` and `f⁻¹` has nonnegative order at `p`
    change inStalk C p f ∨ inStalk C p f⁻¹
    rw [actual_mem (smooth_dvr C), actual_mem (smooth_dvr C)]
    by_cases z : f = 0
    · exact Or.inl fun n => (n z).elim
    rcases le_total 0 ((valAt p).o f) with h | h
    · exact Or.inl fun _ => h
    · refine Or.inr fun _ => ?_
      rw [LocalOrder.invO _ z]
      exact neg_nonneg.mpr h

/-- A differential that is regular at the local ring of a closed point `p` can be written as a
single term `a df` with `a` and `f` in this local ring. -/
lemma regDiff_of_regularAt (p : ClosedPt C) {ω : Ω[K⁄ℂ]}
    (h : ω ∈ regularAt K (stalkRing C p)) : RegDiff C p ω := by
  -- `t` is a local parameter at `p`, and `D` is the derivation `d/dt`
  obtain ⟨t, nt, ot⟩ := (valAt p).param
  obtain ⟨D, dt, pres⟩ := parameter_derivation p nt ot
  rw [reg_iff_derivative p nt ot D dt]
  change D.liftKaehlerDifferential ω ∈ stalkRing C p
  unfold regularAt at h
  induction h using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨f, hf, rfl⟩ := h
    rw [D.liftKaehlerDifferential_comp_D]
    exact pres f hf
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add α β _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul a ω _ h =>
    change D.liftKaehlerDifferential (a.val • ω) ∈ _
    rw [map_smul, smul_eq_mul]
    exact mul_mem a.property h

/-- The differentials of the first kind of the function field are those that are regular at
every closed point of the curve. -/
lemma mem_firstKind_iff (ω : Ω[K⁄ℂ]) : ω ∈ firstKind K ↔ ∀ p, RegDiff C p ω := by
  constructor
  · intro h p
    exact regDiff_of_regularAt C p (h _ fun c => scalar_stalk p c)
  · intro h O hO
    obtain ⟨p, hp⟩ := exists_closed_center C O hO
    obtain ⟨a, f, ha, hf, rfl⟩ := h p
    exact (regularAt K O).smul_mem (⟨a, hp a ha⟩ : O.toSubring)
      (Submodule.subset_span ⟨f, hp f hf, rfl⟩)

/-- The differentials of the first kind are exactly the values of the global differentials at
the generic point. -/
lemma range_genericForm : LinearMap.range (genericForm C) = firstKind K := by
  ext ω
  rw [mem_firstKind_iff, ← global_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl, fun _ h => genericForm_injective C h⟩
  · rintro ⟨w, h, _⟩
    exact ⟨w, h⟩

/-- The statement of `genus_functionField` with both dimensions written out. -/
lemma rank_firstKind : Module.rank ℂ (firstKind K) = Module.rank ℂ (forms C) := by
  rw [← range_genericForm]
  exact rank_range_of_injective (genericForm C) (genericForm_injective C)

end Curve
end DistanceCurves.Places

/-! ## The two theorems -/

namespace DistanceCurves
open AlgebraicGeometry CategoryTheory

/-- The genus of a function field depends only on its isomorphism class over `ℂ`. -/
theorem genus_congr {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (e : K ≃ₐ[ℂ] L) : genus K = genus L :=
  le_antisymm (Places.genus_le e) (Places.genus_le e.symm)

/-- For a smooth proper integral curve `C` over `ℂ`, the genus of the function field, defined by
its valuation rings, is the dimension of the space of global differentials on `C`. -/
theorem genus_functionField (C : Geometry017.Model) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] :
    letI : Algebra ℂ C.left.functionField := (Geometry017.constants C).toAlgebra
    genus C.left.functionField = Geometry017.genus C :=
  Places.rank_firstKind C

end DistanceCurves
