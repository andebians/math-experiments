import Smooth017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C : Model} [IsIntegral C.left]
local notation "K" => C.left.functionField

set_option backward.isDefEq.respectTransparency.types false in
lemma generic_over_base (C : Model) [IsIntegral C.left] :
    C.left.fromSpecStalk (genericPoint C.left) ≫ C.hom =
      Spec.map (CommRingCat.ofHom (constants C)) := by
  have app : C.hom.appLE ⊤ ⊤ le_top = C.hom.appTop := Scheme.Hom.appLE_eq_app C.hom
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv
  have eq : CommRingCat.ofHom (constants C) =
      a ≫ C.hom.appTop ≫ C.left.presheaf.germ ⊤ (genericPoint C.left) trivial := by
    unfold constants
    rw [app]
    rfl
  rw [eq,Spec.map_comp,Spec.map_comp]
  simp only [← Scheme.fromSpecStalk_toSpecΓ,Category.assoc]
  rw [← Category.assoc C.left.toSpecΓ,
      ← Scheme.toSpecΓ_naturality]
  simp [a,← SpecMap_ΓSpecIso_hom,← Spec.map_comp]

lemma stalk_of_closed (f : K) (h : ∀ p, inStalk C p f) [IsProper C.hom] (x : C.left) :
    ∃ a : C.left.presheaf.stalk x,
      C.left.presheaf.stalkSpecializes (genericPoint_specializes x) a = f := by
  have := noeth_of_proper C
  obtain ⟨y,m,cl⟩ := (isClosed_closure (s := ({x} : Set C.left))).exists_closed_singleton
    ⟨x,subset_closure (Set.mem_singleton _)⟩
  have e : x ⤳ y := specializes_iff_mem_closure.mpr m
  obtain ⟨b,hb⟩ := h ⟨y,cl⟩
  refine ⟨C.left.presheaf.stalkSpecializes e b,?_⟩
  change (C.left.presheaf.stalkSpecializes e ≫
    C.left.presheaf.stalkSpecializes (genericPoint_specializes x)) b = f
  rw [TopCat.Presheaf.stalkSpecializes_comp]
  exact hb

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
lemma integral_at_valuation [IsProper C.hom] (f : K) (h : ∀ p, inStalk C p f)
    (V : ValuationSubring K) (inc : (constants C).range ≤ V.toSubring) : f ∈ V := by
  let b : ℂ →+* V := (constants C).codRestrict V.toSubring (fun c => inc ⟨c,rfl⟩)
  let j := CommRingCat.ofHom (algebraMap V K)
  let η := genericPoint C.left
  have sq : CommSq (C.left.fromSpecStalk η) (Spec.map j) C.hom
      (Spec.map (CommRingCat.ofHom b)) := by
    constructor
    rw [generic_over_base,← Spec.map_comp]
    rfl
  have proper : IsProper C.hom := inferInstance
  rw [IsProper.eq_valuativeCriterion] at proper
  have lift : sq.HasLift := proper.1.1.1.existence
    (ValuativeCommSq.mk V K _ _ sq)
  let g := sq.lift
  let x := g (IsLocalRing.closedPoint V)
  have eq : Scheme.stalkClosedPointTo g ≫ j =
      C.left.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    apply Spec.map_injective
    apply (cancel_mono (C.left.fromSpecStalk x)).mp
    rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    change Spec.map j ≫ Spec.map (Scheme.stalkClosedPointTo g) ≫
      C.left.fromSpecStalk (g (IsLocalRing.closedPoint V)) = _
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact sq.fac_left
  obtain ⟨a,ha⟩ := stalk_of_closed f h x
  rw [← ha,← eq]
  exact (Scheme.stalkClosedPointTo g a).property

set_option backward.isDefEq.respectTransparency.types false in
lemma constant_of_all_stalks [IsProper C.hom] (f : K) (h : ∀ p, inStalk C p f) :
    ∃ c : ℂ, constants C c = f := by
  let R := (constants C).range
  have m : f ∈ (integralClosure R K).toSubring := by
    have e := iInf_valuationSubring_superset (s := (R : Set K))
    rw [Subring.closure_eq] at e
    rw [← e, Subring.mem_iInf]
    intro V
    exact integral_at_valuation f h V.val V.property
  let e : ℂ ≃+* R := RingEquiv.ofBijective (constants C).rangeRestrict
    ⟨fun _ _ he => (constants C).injective (congrArg Subtype.val he),
      (constants C).rangeRestrict_surjective⟩
  let _ : Algebra R ℂ := e.symm.toRingHom.toAlgebra
  let _ : Algebra ℂ K := (constants C).toAlgebra
  have : IsScalarTower R ℂ K := IsScalarTower.of_algebraMap_eq (fun r =>
    congrArg Subtype.val (e.apply_symm_apply r).symm)
  have i : _root_.IsIntegral R f := m
  exact i.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

end Geometry017.Direct

namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

theorem pole_of_nonconstant (f : K) (h : ∀ c : ℂ, constants C c ≠ f) :
    ∃ p : ClosedPt C, principalOnCurve C f p < 0 := by
  by_contra! hn
  obtain ⟨c,hc⟩ := constant_of_all_stalks f (fun p =>
    (actual_mem (smooth_dvr C) p f).mpr (fun _ => hn p))
  exact h c hc

theorem zero_of_nonconstant (f : K) (h : ∀ c : ℂ, constants C c ≠ f) :
    ∃ p : ClosedPt C, 0 < principalOnCurve C f p := by
  have nf : f ≠ 0 := fun e => h 0 (by rw [map_zero,e])
  obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) f⁻¹ (by
    intro c e
    exact h c⁻¹ (by rw [map_inv₀,e,inv_inv]))
  let L := actualOrder (smooth_dvr C) p
  change L.o f⁻¹ < 0 at hp
  rw [L.invO nf] at hp
  exact ⟨p,neg_neg_iff_pos.mp hp⟩
end Geometry017.Direct
