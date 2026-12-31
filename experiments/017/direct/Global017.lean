import LocalDiff017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar gAlg gTower
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma generic_regular (p : Pt) (w : forms C) : RegDiff C p (genericForm C w) := by
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  obtain ⟨D,dt,pres⟩ := parameter_derivation p nt ot
  rw [reg_iff_derivative p nt ot D dt]
  obtain ⟨U,hU,m,_⟩ := exists_isAffineOpen_mem_and_subset
    (show p.val ∈ (⊤ : C.left.Opens) from trivial)
  have : Nonempty U := ⟨⟨p.val,m⟩⟩
  have reg (a : Fn C U) : inStalk C p (intoField C U a) :=
    ⟨C.left.presheaf.germ U p.val m a,
      C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) a⟩
  rw [genericForm_eq C w ⟨U,hU⟩]
  suffices ∀ z : Ω[Fn C U⁄ℂ], (valAt p).atLeast
      (D.liftKaehlerDifferential (atGeneric C U z)) 0 from
    (actual_mem (smooth_dvr C) p _).mpr (this _)
  intro z
  have v : z ∈ Submodule.span (Fn C U) (Set.range (KaehlerDifferential.D ℂ (Fn C U))) := by
    rw [KaehlerDifferential.span_range_derivation];trivial
  induction v using Submodule.span_induction with
  | mem a h =>
    obtain ⟨f,rfl⟩ := h
    rw [atGeneric_d,D.liftKaehlerDifferential_comp_D]
    exact (actual_mem (smooth_dvr C) p _).mp (pres _ (reg f))
  | zero => simp [LocalOrder.atLeast]
  | add a b _ _ ha hb => rw [map_add,map_add];exact (valAt p).add ha hb
  | smul a z _ ih =>
    rw [atGeneric_mul,D.liftKaehlerDifferential.map_smul,smul_eq_mul]
    exact (valAt p).mul ((actual_mem (smooth_dvr C) p _).mp (reg a)) ih

theorem global_iff (ω : Ω[K⁄ℂ]) :
    (∃! w : forms C, genericForm C w = ω) ↔ ∀ p, RegDiff C p ω := by
  constructor
  · rintro ⟨w,rfl,_⟩ p
    exact generic_regular C p w
  intro h
  obtain ⟨w,e⟩ := glue_regular C ω h
  exact ⟨w,e,fun v f => genericForm_injective C (f.trans e.symm)⟩

theorem only_scalar_multiple (g : genus C ≤ 1) {ω : Ω[K⁄ℂ]} (n : ω ≠ 0)
    (h : ∀ p, RegDiff C p ω) (x : K) (k : ∀ p, RegDiff C p (x • ω)) :
    ∃ c, constants C c = x := by
  obtain ⟨w,e⟩ := glue_regular C ω h
  obtain ⟨v,f⟩ := glue_regular C _ k
  have nw : w ≠ 0 := fun z => n (by rw [← e,z,map_zero])
  have : Nontrivial (forms C) := ⟨w,0,nw⟩
  have pos : 0 < genus C := rank_pos_iff_nontrivial.mpr this
  have one : Module.rank ℂ (forms C) = 1 := g.eq_or_lt.resolve_right
    (fun h => pos.ne (Cardinal.lt_one_iff.mp h).symm)
  obtain ⟨u,_,hu⟩ := rank_eq_one_iff.mp one
  obtain ⟨a,r⟩ := hu w
  obtain ⟨b,s⟩ := hu v
  have na : a ≠ 0 := fun z => nw (by rw [← r,z,zero_smul])
  have l : (b/a) • w = v := by rw [← r,smul_smul,div_mul_cancel₀ _ na,s]
  rw [← l,(genericForm C).map_smul,e,← IsScalarTower.algebraMap_smul K] at f
  exact ⟨b/a,smul_left_injective K n f⟩
end Geometry017.Direct
