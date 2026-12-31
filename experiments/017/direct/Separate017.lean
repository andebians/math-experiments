import Fibres017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory TopologicalSpace

lemma lift_range {A B F : Type} [CommRing A] [CommRing B] [Field F]
    (i : A →+* F) (j : B →+* F) (inj : Function.Injective j)
    (h : ∀ a, ∃ b, j b = i a) : ∃ g : A →+* B, j.comp g = i := by
  choose u hu using h
  let g : A →+* B := {
    toFun := u
    map_one' := inj (by simp [hu])
    map_zero' := inj (by simp [hu])
    map_add' := fun x y => inj (by simp [hu])
    map_mul' := fun x y => inj (by simp [hu]) }
  exact ⟨g,RingHom.ext hu⟩

lemma spec_left_cancel {A B R : CommRingCat} (i : A ⟶ B) (inj : Function.Injective i.hom)
    {u v : Spec A ⟶ Spec R} (e : Spec.map i ≫ u = Spec.map i ≫ v) : u = v := by
  have k : Spec.preimage u ≫ i = Spec.preimage v ≫ i := by
    apply Spec.map_injective
    rwa [Spec.map_comp,Spec.map_comp,Spec.map_preimage,Spec.map_preimage]
  have eq : Spec.preimage u = Spec.preimage v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply inj
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom k) x
  exact (Spec.map_preimage u).symm.trans ((congrArg Spec.map eq).trans (Spec.map_preimage v))

variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem separate (p q : ClosedPt C) (ne : p ≠ q) :
    ∃ f : K, inStalk C q f ∧ ¬inStalk C p f := by
  by_contra! h
  let A := C.left.presheaf.stalk p.val
  let B := C.left.presheaf.stalk q.val
  have := smooth_dvr C p
  let i := CommRingCat.ofHom (algebraMap A K)
  have inj := IsFractionRing.injective A K
  obtain ⟨u,hu⟩ := lift_range (algebraMap B K) (algebraMap A K) inj
    (fun a => h _ ⟨a,rfl⟩)
  let g := Spec.map (CommRingCat.ofHom u) ≫ C.left.fromSpecStalk q.val
  let η := C.left.fromSpecStalk (genericPoint C.left)
  let l := C.left.fromSpecStalk p.val
  have eq : Spec.map i ≫ g = η := by
    have j : CommRingCat.ofHom u ≫ i =
        C.left.presheaf.stalkSpecializes (genericPoint_specializes q.val) :=
      CommRingCat.hom_ext hu
    unfold g
    rw [← Category.assoc,← Spec.map_comp,j,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have el : Spec.map i ≫ l = η :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes p.val)
  have sq : CommSq η (Spec.map i) C.hom (l ≫ C.hom) := by
    constructor
    rw [← Category.assoc,el]
  have ge : g ≫ C.hom = l ≫ C.hom := by
    apply spec_left_cancel i inj
    rw [← Category.assoc (Spec.map i) g C.hom,eq,← Category.assoc (Spec.map i) l C.hom,el]
  have ss : Subsingleton sq.LiftStruct := IsSeparated.valuativeCriterion C.hom
    (ValuativeCommSq.mk A K _ _ sq)
  have gl : g = l := congrArg CommSq.LiftStruct.l
    (ss.elim ⟨g,eq,ge⟩ ⟨l,el,rfl⟩)
  have m : p.val ∈ Set.range (C.left.fromSpecStalk q.val) := by
    refine ⟨Spec.map (CommRingCat.ofHom u) (IsLocalRing.closedPoint A),?_⟩
    change g (IsLocalRing.closedPoint A) = p.val
    rw [gl]
    exact Scheme.fromSpecStalk_closedPoint
  rw [Scheme.range_fromSpecStalk] at m
  have sp : p.val ⤳ q.val := m
  exact ne (Subtype.ext (Eq.symm (sp.mem_closed p.property (Set.mem_singleton _))))
end Geometry017.Direct
