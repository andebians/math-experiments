import Germ017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

theorem common_value (w : forms C) :
    ∃ ω : Ω[K⁄ℂ], ∀ (U : C.left.affineOpens) [Nonempty U.val],
      atGeneric C U.val (w.val U) = ω := by
  let η := genericPoint C.left
  obtain ⟨A,hA,m,_⟩ := exists_isAffineOpen_mem_and_subset
    (show η ∈ (⊤ : C.left.Opens) from trivial)
  have : Nonempty A := ⟨⟨η,m⟩⟩
  refine ⟨atGeneric C A (w.val ⟨A,hA⟩),?_⟩
  intro U i
  let x := Classical.choice i
  have t : η ∈ U.val ⊓ A := ⟨(genericPoint_specializes x.val).mem_open U.val.isOpen x.property,m⟩
  obtain ⟨V,hV,mV,s⟩ := exists_isAffineOpen_mem_and_subset t
  have : Nonempty V := ⟨⟨η,mV⟩⟩
  have u : V ≤ U.val := fun y hy => (s hy).1
  have a : V ≤ A := fun y hy => (s hy).2
  rw [← atGeneric_res C u,← atGeneric_res C a,w.property U ⟨V,hV⟩ u,
    w.property ⟨A,hA⟩ ⟨V,hV⟩ a]

/-- The form generates the differential module on arbitrarily small affine neighbourhoods. -/
def LocalFrame (w : forms C) : Prop :=
  ∀ (p : ClosedPt C) (W : C.left.Opens), p.val ∈ W →
    ∃ U : C.left.affineOpens, p.val ∈ U.val ∧ U.val ≤ W ∧
      ∀ x : Ω[Fn C U.val⁄ℂ], ∃ a : Fn C U.val, a • w.val U = x

omit [IsIntegral C.left] in
theorem form_exists (g : genus C = 1) : ∃ w : forms C, w ≠ 0 := by
  have : Nontrivial (forms C) := rank_pos_iff_nontrivial.mp
    (show 0 < genus C by rw [g];exact zero_lt_one)
  exact exists_ne 0

set_option backward.isDefEq.respectTransparency.types false in
lemma frame_coefficient (w : forms C) (h : LocalFrame C w)
    (ω : Ω[K⁄ℂ]) (eq : ∀ (U : C.left.affineOpens) [Nonempty U.val],
      atGeneric C U.val (w.val U) = ω)
    (p : ClosedPt C) (f : K) (hf : inStalk C p f) :
    ∃ a, inStalk C p a ∧ a • ω = KaehlerDifferential.D ℂ K f := by
  obtain ⟨b,rfl⟩ := hf
  obtain ⟨W,m,s,rfl⟩ := C.left.presheaf.exists_germ_eq b
  obtain ⟨U,u,i,gen⟩ := h p W m
  have : Nonempty U.val := ⟨⟨p.val,u⟩⟩
  let t : Fn C U.val := res C i s
  obtain ⟨a,ha⟩ := gen (KaehlerDifferential.D ℂ (Fn C U.val) t)
  have germ (x : Fn C U.val) :
      C.left.presheaf.stalkSpecializes (genericPoint_specializes p.val)
        (C.left.presheaf.germ U.val p.val u x) = intoField C U.val x :=
    C.left.presheaf.germ_stalkSpecializes_apply u (genericPoint_specializes p.val) x
  refine ⟨intoField C U.val a,⟨_,germ a⟩,?_⟩
  have et : C.left.presheaf.germ U.val p.val u t = C.left.presheaf.germ W p.val m s :=
    C.left.presheaf.germ_res_apply (homOfLE i) p.val u s
  rw [← et,germ,← eq U,← atGeneric_mul,ha,atGeneric_d]
end Geometry017.Direct
