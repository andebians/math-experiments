import DistanceCurves.Generic.Cubic

/-!
# Which differentials of the function field are global

`global_iff`: a differential of the function field is the value of a (unique) global differential if
and only if it has the form `a df` with `a` and `f` in the local ring, at every closed point.
-/

set_option autoImplicit false

/-! ### Inject017 -/

section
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
end
end

/-! ### Denom017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar gAlg gTower
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

def RegDiff (p : ClosedPt C) (ω : Ω[K⁄ℂ]) : Prop :=
  ∃ a f : K, inStalk C p a ∧ inStalk C p f ∧ a • KaehlerDifferential.D ℂ K f = ω

set_option backward.isDefEq.respectTransparency.types false in
lemma fraction_outside (p : ClosedPt C) (U : C.left.affineOpens)
    [Nonempty U.val] (m : p.val ∈ U.val) (f : K) (hf : inStalk C p f) :
    ∃ a b : Fn C U.val, f * intoField C U.val b = intoField C U.val a ∧
      b ∉ (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal := by
  obtain ⟨z,rfl⟩ := hf
  let S := C.left.presheaf.stalk p.val
  let _ : Algebra Γ(C.left,U.val) S := (C.left.presheaf.germ U.val p.val m).hom.toAlgebra
  let M := (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal.primeCompl
  have : IsLocalization M S := U.property.isLocalization_stalk ⟨p.val,m⟩
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj M (show S from z)
  let j := (C.left.presheaf.stalkSpecializes (genericPoint_specializes p.val)).hom
  have g (x : Γ(C.left,U.val)) : j (algebraMap Γ(C.left,U.val) S x) = intoField C U.val x :=
    C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) x
  have t := congrArg j e
  rw [map_mul,g,g] at t
  exact ⟨a,b.val,t,b.property⟩

lemma clear_d {F : Type} [Field F] [Algebra ℂ F] {x b a : F} (e : x*b = a) :
    (b*b) • KaehlerDifferential.D ℂ F x =
      b • KaehlerDifferential.D ℂ F a - a • KaehlerDifferential.D ℂ F b := by
  subst a
  rw [Derivation.leibniz,smul_add,← mul_smul,← mul_smul,mul_comm b x,add_sub_cancel_left]

set_option maxHeartbeats 800000 in
lemma clear_regular (U : C.left.affineOpens) [Nonempty U.val]
    (p : ClosedPt C) (m : p.val ∈ U.val) (ω : Ω[K⁄ℂ]) (h : RegDiff C p ω) :
    ∃ b : Fn C U.val, b ∉ (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal ∧
      ∃ z, atGeneric C U.val z = intoField C U.val b • ω := by
  obtain ⟨a,f,ha,hf,rfl⟩ := h
  obtain ⟨r,s,es,ns⟩ := fraction_outside C p U m a ha
  obtain ⟨u,v,ev,nv⟩ := fraction_outside C p U m f hf
  let M := (U.property.primeIdealOf ⟨p.val,m⟩).asIdeal.primeCompl
  refine ⟨s*(v*v),M.mul_mem ns (M.mul_mem nv nv),
    r • (v • KaehlerDifferential.D ℂ (Fn C U.val) u -
      u • KaehlerDifferential.D ℂ (Fn C U.val) v),?_⟩
  rw [atGeneric_mul,map_sub,atGeneric_mul,atGeneric_mul,atGeneric_d,atGeneric_d,
    ← clear_d ev,← es,map_mul,map_mul,← mul_smul,← mul_smul]
  rw [show a * intoField C U.val s * (intoField C U.val v * intoField C U.val v) =
    intoField C U.val s * (intoField C U.val v * intoField C U.val v) * a by ring]
end Geometry017.Direct
end
end

/-! ### Glue017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar gAlg gTower
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

def denIdeal (U : C.left.affineOpens) [Nonempty U.val] (ω : Ω[K⁄ℂ]) : Ideal (Fn C U.val) where
  carrier := {b | ∃ z, atGeneric C U.val z = intoField C U.val b • ω}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨z,e⟩ ⟨w,h⟩
    exact ⟨z+w,by rw [map_add,e,h,map_add,add_smul]⟩
  smul_mem' := by
    rintro a b ⟨z,e⟩
    exact ⟨a • z,by rw [atGeneric_mul,e,smul_eq_mul,map_mul,mul_smul]⟩

variable [IsProper C.hom]

set_option backward.isDefEq.respectTransparency.types false in
lemma reg_on_affine (ω : Ω[K⁄ℂ]) (h : ∀ p, RegDiff C p ω)
    (U : C.left.affineOpens) [Nonempty U.val] : ∃ z, atGeneric C U.val z = ω := by
  have k : denIdeal C U ω = ⊤ := by
    by_contra t
    obtain ⟨M,m,le⟩ := Ideal.exists_le_maximal _ t
    let I : Ideal Γ(C.left,U.val) := M
    have : I.IsMaximal := m
    obtain ⟨p,hp,e⟩ := affine_closed C U I
    obtain ⟨b,n,d⟩ := clear_regular C U p hp ω (h p)
    apply n
    rw [e]
    exact le (show b ∈ denIdeal C U ω from d)
  obtain ⟨z,e⟩ := (show ∃ z, atGeneric C U.val z = intoField C U.val 1 • ω from
    (Ideal.eq_top_iff_one _).mp k)
  exact ⟨z,by simpa using e⟩

variable [SmoothOfRelativeDimension 1 C.hom]

theorem glue_regular (ω : Ω[K⁄ℂ]) (h : ∀ p, RegDiff C p ω) :
    ∃ w : forms C, genericForm C w = ω := by
  classical
  have ex (U : C.left.affineOpens) :
      ∃ z : Ω[Fn C U.val⁄ℂ], ∀ i : Nonempty U.val, @atGeneric C _ U.val i z = ω := by
    by_cases n : Nonempty U.val
    · obtain ⟨z,e⟩ := reg_on_affine C ω h U
      exact ⟨z,fun _ => e⟩
    exact ⟨0,fun i => (n i).elim⟩
  choose v hv using ex
  have m : v ∈ forms C := by
    intro U V i
    cases isEmpty_or_nonempty V.val with
    | inl t => exact (empty_forms C V).elim _ _
    | inr t =>
      have u : Nonempty U.val := t.map (fun x => ⟨x.val,i x.property⟩)
      apply generic_injective C V
      rw [atGeneric_res,hv U u,hv V t]
  let A := baseAffine C
  have := A.property
  refine ⟨⟨v,m⟩,?_⟩
  rw [genericForm_eq C _ A.val]
  exact hv A.val A.property
end Geometry017.Direct
end
end

/-! ### LocalDiff017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem positive_derivative (p : Pt) (D : Derivation ℂ K K) (n : D ≠ 0) {t : K}
    (nt : t ≠ 0) (ot : 0 < (valAt p).o t) : D t ≠ 0 := by
  intro z
  have van (f : K) (m : (valAt p).atLeast f 0) : D f = 0 := by
    by_contra h
    have v := local_derivative_test p D t nt ot ((valAt p).o (D f) + 1)
      (by simp [z,LocalOrder.atLeast]) f m h
    omega
  apply n
  ext f
  change D f = 0
  by_cases hf : (valAt p).atLeast f 0
  · exact van f hf
  unfold LocalOrder.atLeast at hf
  push Not at hf
  have v := van f⁻¹ (fun _ => by rw [LocalOrder.invO _ hf.1];omega)
  simpa [Derivation.leibniz_inv,hf.1] using v

theorem parameter_derivation (p : Pt) {t : K} (nt : t ≠ 0) (ot : (valAt p).o t = 1) :
    ∃ D : Derivation ℂ K K, D t = 1 ∧ ∀ f, inStalk C p f → inStalk C p (D f) := by
  obtain ⟨D,n,h⟩ := normalized_derivation C t
  have pos : 0 < (valAt p).o t := by omega
  have one := h.resolve_left (positive_derivative p D n nt pos)
  refine ⟨D,one,(regular_iff p D t nt pos).mpr ?_⟩
  simp [ot,one,LocalOrder.atLeast,LocalOrder.one]

omit [IsProper C.hom] in
theorem diff_coordinate {t : K}
    (D : Derivation ℂ K K) (dt : D t = 1) (ω : Ω[K⁄ℂ]) :
    D.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ K t = ω := by
  have n : KaehlerDifferential.D ℂ K t ≠ 0 := by
    intro h
    have e := D.liftKaehlerDifferential_comp_D t
    rw [h,map_zero,dt] at e
    exact zero_ne_one e
  obtain ⟨a,e⟩ := differential_ratio (α := ω) n
  rw [← e,D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential_comp_D,
    dt,smul_eq_mul,mul_one]

theorem reg_iff_derivative (p : Pt) {t : K} (nt : t ≠ 0) (ot : (valAt p).o t = 1)
    (D : Derivation ℂ K K) (dt : D t = 1) (ω : Ω[K⁄ℂ]) :
    RegDiff C p ω ↔ inStalk C p (D.liftKaehlerDifferential ω) := by
  have h := (regular_iff p D t nt (by omega)).mpr
    (by simp [ot,dt,LocalOrder.atLeast,LocalOrder.one])
  constructor
  · rintro ⟨a,f,ha,hf,rfl⟩
    rw [D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential_comp_D,smul_eq_mul]
    exact (actual_mem (smooth_dvr C) p _).mpr ((valAt p).mul
      ((actual_mem (smooth_dvr C) p _).mp ha) ((actual_mem (smooth_dvr C) p _).mp (h f hf)))
  intro m
  exact ⟨_,t,m,(actual_mem (smooth_dvr C) p _).mpr (fun _ => by
    change 0 ≤ (valAt p).o t;omega),diff_coordinate (C := C) D dt ω⟩
end Geometry017.Direct
end
end

/-! ### Global017 -/

section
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
end
end
