import Mathlib.RingTheory.TotallySplit
import DistanceCurves.Generic.Degree

/-!
# Differentials at the generic point and regular derivations

The differentials of the function field have dimension one over it (`generic_rank`). A global
differential is determined by its value at the generic point (`genericForm_eq`). A derivation of the
function field preserves the local ring at a closed point if it does not lower the order of one
function of positive order by more than one (`regular_iff`).
-/

set_option autoImplicit false

/-! ### Cotangent017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
open scoped nonZeroDivisors
lemma localized_rank (A F : Type) [CommRing A] [IsDomain A] [Field F]
    [Algebra ℂ A] [Algebra ℂ F] [Algebra A F] [IsScalarTower ℂ A F]
    [IsFractionRing A F] [Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ A] :
    Module.rank F Ω[F⁄ℂ] = 1 := by
  have : Algebra.IsStandardSmooth ℂ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have : Module.Free A Ω[A⁄ℂ] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  let e₀ : A ≃ₗ[A] Ω[A⁄ℂ] := LinearEquiv.ofRankEq _ _ (by
    rw [Module.rank_self, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1]
    simp)
  let b := (Module.Basis.singleton Unit A).map e₀
  have := KaehlerDifferential.isLocalizedModule_map ℂ A F A⁰
  let e := Module.Basis.ofIsLocalizedModule F A⁰ (KaehlerDifferential.map ℂ ℂ A F) b
  rw [rank_eq_card_basis e]
  simp

variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

set_option backward.isDefEq.respectTransparency.types false in
lemma scalar_generic (U : C.left.Opens) [Nonempty U] (c : ℂ) :
    C.left.germToFunctionField U (algebraMap ℂ (Fn C U) c) = constants C c := by
  have n : Nonempty (⊤ : C.left.Opens) := ⟨⟨Classical.arbitrary C.left, trivial⟩⟩
  have e := (res C (U := ⊤) (V := U) le_top).commutes c
  rw [← e]
  exact C.left.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top))
    (genericPoint C.left) _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem generic_rank [SmoothOfRelativeDimension 1 C.hom] :
    Module.rank K Ω[K⁄ℂ] = 1 := by
  let p := genericPoint C.left
  obtain ⟨U,_,V,hV,m,e,h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) p
  have u : U = ⊤ := by
    apply top_unique
    intro y _
    have k : C.hom p ∈ U := e m
    rw [Subsingleton.elim y (C.hom p)]
    exact k
  subst U
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv
  have h' := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    (n := 1) |>.cancel_left_isIso a (C.hom.appLE ⊤ V e)).mpr h
  have : Nonempty V := ⟨⟨p,m⟩⟩
  let _ : Algebra ℂ Γ(C.left,V) := instAlgebraFn C V
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ Γ(C.left,V) := h'.toAlgebra 1
  have := functionField_isFractionRing_of_isAffineOpen C.left V hV
  have : IsScalarTower ℂ Γ(C.left,V) K := IsScalarTower.of_algebraMap_eq fun c =>
    (scalar_generic C V c).symm
  exact localized_rank Γ(C.left,V) K
end Geometry017.Direct
end
end

/-! ### Germ017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

def intoField (U : C.left.Opens) [Nonempty U] : Fn C U →ₐ[ℂ] K :=
  { (C.left.germToFunctionField U).hom with
    commutes' := scalar_generic C U }

local instance gAlg (U : C.left.Opens) [Nonempty U] : Algebra (Fn C U) K :=
  (intoField C U).toAlgebra
local instance gTower (U : C.left.Opens) [Nonempty U] : IsScalarTower ℂ (Fn C U) K :=
  IsScalarTower.of_algHom (intoField C U)

def atGeneric (U : C.left.Opens) [Nonempty U] : Ω[Fn C U⁄ℂ] →ₗ[Fn C U] Ω[K⁄ℂ] :=
  KaehlerDifferential.map ℂ ℂ (Fn C U) K

lemma atGeneric_d (U : C.left.Opens) [Nonempty U] (f : Fn C U) :
    atGeneric C U (KaehlerDifferential.D ℂ (Fn C U) f) =
      KaehlerDifferential.D ℂ K (intoField C U f) :=
  KaehlerDifferential.map_D ℂ ℂ (Fn C U) K f

lemma atGeneric_mul (U : C.left.Opens) [Nonempty U] (a : Fn C U) (x : Ω[Fn C U⁄ℂ]) :
    atGeneric C U (a • x) = intoField C U a • atGeneric C U x := by
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul K a _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma generic_res {U V : C.left.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (a : Fn C U) : intoField C V (res C h a) = intoField C U a :=
  C.left.presheaf.germ_res_apply (homOfLE h) (genericPoint C.left) _ a

omit [IsIntegral C.left] in
lemma res_d {U V : C.left.Opens} (h : V ≤ U) (a : Fn C U) :
    resForm C h (KaehlerDifferential.D ℂ (Fn C U) a) =
      KaehlerDifferential.D ℂ (Fn C V) (res C h a) := by
  let _ := (res C h).toAlgebra
  have : IsScalarTower ℂ (Fn C U) (Fn C V) := .of_algHom (res C h)
  exact KaehlerDifferential.map_D ℂ ℂ (Fn C U) (Fn C V) a

omit [IsIntegral C.left] in
lemma res_mul {U V : C.left.Opens} (h : V ≤ U) (a : Fn C U) (x : Ω[Fn C U⁄ℂ]) :
    resForm C h (a • x) = res C h a • resForm C h x := by
  let _ := (res C h).toAlgebra
  have : IsScalarTower ℂ (Fn C U) (Fn C V) := .of_algHom (res C h)
  change KaehlerDifferential.map ℂ ℂ (Fn C U) (Fn C V) (a • x) = _
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul (Fn C V) a (resForm C h x)).symm

theorem atGeneric_res {U V : C.left.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (x : Ω[Fn C U⁄ℂ]) : atGeneric C V (resForm C h x) = atGeneric C U x := by
  have m : x ∈ Submodule.span (Fn C U) (Set.range (KaehlerDifferential.D ℂ (Fn C U))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction m using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    rw [res_d,atGeneric_d,atGeneric_d,generic_res]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul a y _ ih => rw [res_mul,atGeneric_mul,atGeneric_mul,generic_res,ih]
end Geometry017.Direct
end
end

/-! ### Frame017 -/

section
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

end Geometry017.Direct
end
end

/-! ### Dual017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField

variable [SmoothOfRelativeDimension 1 C.hom]
def coordinate : Ω[K⁄ℂ] ≃ₗ[K] K :=
  LinearEquiv.ofRankEq _ _ ((generic_rank C).trans (Module.rank_self K).symm)

end Geometry017.Direct
end
end

/-! ### Nonzero017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

theorem derivation_exists : ∃ D : Derivation ℂ K K, D ≠ 0 := by
  let e := coordinate C
  refine ⟨e.toLinearMap.compDer (KaehlerDifferential.D ℂ K),fun z => ?_⟩
  have t : e.toLinearMap = 0 := Derivation.liftKaehlerDifferential_unique _ _ (by
    rw [z]
    ext x
    rfl)
  have k : e.toLinearMap (e.symm 1) = 1 := e.apply_symm_apply 1
  rw [t,LinearMap.zero_apply] at k
  exact zero_ne_one k

theorem normalized_derivation (x : K) :
    ∃ D : Derivation ℂ K K, D ≠ 0 ∧ (D x = 0 ∨ D x = 1) := by
  obtain ⟨D,n⟩ := derivation_exists C
  by_cases h : D x = 0
  · exact ⟨D,n,.inl h⟩
  let E := (D x)⁻¹ • D
  have t : E x = 1 := inv_mul_cancel₀ h
  exact ⟨E,fun z => one_ne_zero (t.symm.trans (by rw [z];rfl)),.inr t⟩

end Geometry017.Direct
end
end

/-! ### Simple017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

structure SimplePole (x : K) (p : Pt) : Prop where
  nz : x ≠ 0
  ord : (valAt p).o x = -1
  away : ∀ q, q ≠ p → 0 ≤ (valAt q).o x

lemma SimplePole.moving {x : K} {p : Pt} (h : SimplePole x p) : ∀ c, constants C c ≠ x := by
  intro c e
  have t := scalar_value p c (fun z => h.nz (by rw [← e,z,map_zero]))
  rw [e] at t
  exact absurd (t.symm.trans h.ord) (by decide)

lemma SimplePole.shift {x : K} {p : Pt} (h : SimplePole x p) (c : ℂ) :
    SimplePole (x - constants C c) p := by
  have k (q : Pt) : min ((valAt q).o (x-constants C c)) 0 = min ((valAt q).o x) 0 :=
    common_poles h.moving c q
  refine ⟨shift_nonzero h.moving c,?_,?_⟩
  · have := k p
    have := h.ord
    omega
  · intro q n
    have := k q
    have := h.away q n
    omega

theorem SimplePole.flip {x : K} {p q : Pt} (h : SimplePole x p)
    (pos : 0 < (valAt q).o x) : SimplePole x⁻¹ q := by
  classical
  let T := (principalOnCurve C x).support
  have mp : p ∈ T := Finsupp.mem_support_iff.mpr (by
    change (valAt p).o x ≠ 0
    rw [h.ord];decide)
  have mq : q ∈ T := Finsupp.mem_support_iff.mpr (ne_of_gt pos)
  have n : q ≠ p := by intro e;rw [e,h.ord] at pos;omega
  let d := fun r : Pt => (if q = r then (1:ℤ) else 0) - (if p = r then 1 else 0)
  have lower (r) (_ : r ∈ T) : d r ≤ (valAt r).o x := by
    by_cases e : r = q
    · subst r;simp [d,Ne.symm n];omega
    by_cases b : r = p
    · subst r;simp [d,n,h.ord]
    simpa [d,Ne.symm e,Ne.symm b] using h.away r b
  have s : ∑ r ∈ T, d r = ∑ r ∈ T, (valAt r).o x := by
    have z : ∑ r ∈ T, (valAt r).o x = 0 := principal_degree C x h.nz
    simp [d,Finset.sum_sub_distrib,mp,mq,z]
  have eq := (Finset.sum_eq_sum_iff_of_le lower).mp s
  refine ⟨inv_ne_zero h.nz,?_,?_⟩
  · rw [LocalOrder.invO _ h.nz,← eq q mq]
    simp [d,Ne.symm n]
  intro r nr
  rw [LocalOrder.invO _ h.nz]
  by_cases m : r ∈ T
  · rw [← eq r m]
    simp [d,Ne.symm nr]
    split <;> decide
  · rw [outside_order m,neg_zero]
end Geometry017.Direct
end
end

/-! ### Shift017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem good_shifts {x : K} {b : Pt} (hx : SimplePole x b)
    (D : Derivation ℂ K K) (dx : D x = 0 ∨ D x = 1) (p q : Pt) (ne : q ≠ p) :
    ∃ y : K, SimplePole y q ∧ (valAt p).atLeast (D y) 0 := by
  have d : (valAt p).atLeast (D x) 0 := by
    rcases dx with h|h <;> simp [LocalOrder.atLeast,h,LocalOrder.one]
  by_cases e : q = b
  · subst q;exact ⟨x,hx,d⟩
  have m := (actual_mem (smooth_dvr C) q x).mpr (fun _ => hx.away q e)
  obtain ⟨a,ha⟩ := actual_residue (smooth_dvr C) q x m
  have k := hx.shift a
  have hy := k.flip (q := q) (ha k.nz)
  refine ⟨_,hy,?_⟩
  have t : (valAt p).atLeast ((x-constants C a)⁻¹) 0 := fun _ => hy.away p ne.symm
  have t2 := (valAt p).mul t t
  have da : D (constants C a) = 0 := D.map_algebraMap a
  rw [Derivation.leibniz_inv,map_sub,da,sub_zero,smul_eq_mul,neg_mul,pow_two]
  intro h
  rw [LocalOrder.neg]
  exact (valAt p).mul t2 d (neg_ne_zero.mp h)

theorem good_powers {x : K} {b : Pt} (hx : SimplePole x b)
    (D : Derivation ℂ K K) (dx : D x = 0 ∨ D x = 1) (p q : Pt) (ne : q ≠ p) (n : ℕ) :
    ∃ y : K, y ≠ 0 ∧ (valAt q).o y = -(n:ℤ) ∧
      (∀ r, r ≠ q → 0 ≤ (valAt r).o y) ∧ (valAt p).atLeast (D y) 0 := by
  obtain ⟨y,h,dy⟩ := good_shifts hx D dx p q ne
  have a (r : Pt) (m : r ≠ q) (i : ℕ) : 0 ≤ (valAt r).o (y^i) := by
    rw [ord_power h.nz]
    exact mul_nonneg (by positivity) (h.away r m)
  refine ⟨y^n,pow_ne_zero _ h.nz,by rw [ord_power h.nz,h.ord,mul_neg_one],
    fun r m => a r m n,?_⟩
  rw [Derivation.leibniz_pow,smul_eq_mul,← Nat.cast_smul_eq_nsmul ℂ]
  exact scale_order p (n:ℂ) ((valAt p).mul (fun _ => a p ne.symm (n-1)) dy)
end Geometry017.Direct
end
end

/-! ### Partial017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- Remove one leading pole coefficient at a time away from p. -/
theorem partial_fractions (D : Derivation ℂ K K) (p : Pt)
    (gen : ∀ q : Pt, q ≠ p → ∀ n : ℕ, ∃ y : K, y ≠ 0 ∧ (valAt q).o y = -(n:ℤ) ∧
      (∀ r, r ≠ q → 0 ≤ (valAt r).o y) ∧ (valAt p).atLeast (D y) 0)
    (s : Finset Pt) (E : Pt → ℕ) (out : ∀ q ∉ s, E q = 0) (ep : E p = 0)
    (f : K) (hf : boundedBy E f) : (valAt p).atLeast (D f) 0 := by
  classical
  generalize hn : ∑ q ∈ s, E q = n
  induction n using Nat.strong_induction_on generalizing E f with
  | h n ih =>
    by_cases z : ∀ q, E q = 0
    · obtain ⟨c,rfl⟩ := constant_of_all_stalks f (fun q =>
        (actual_mem (smooth_dvr C) q _).mpr (by simpa [z] using hf q))
      change (valAt p).atLeast (D (algebraMap ℂ K c)) 0
      simp [D.map_algebraMap,LocalOrder.atLeast]
    push Not at z
    obtain ⟨q,hq⟩ := z
    have m : q ∈ s := Classical.byContradiction fun h => hq (out q h)
    have ne : q ≠ p := fun e => hq (e.symm ▸ ep)
    let F := fun r => E r - if r = q then 1 else 0
    have step : (∑ r ∈ s, F r) + 1 = n := by
      have eq : E = fun r => F r + (if r = q then 1 else 0) := by
        funext r
        by_cases e : r = q
        · subst r; simp [F,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]
        simp [F,e]
      conv at hn => lhs; arg 2; rw [eq]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos m] at hn
      exact hn
    obtain ⟨y,ny,oy,ay,dy⟩ := gen q ne (E q)
    obtain ⟨a,ha⟩ := cancel_lead q ny (f := f) (by rw [oy];exact hf q)
    have by' : boundedBy E y := by
      intro r _
      by_cases e : r = q
      · subst r; exact oy.ge
      have := ay r e
      omega
    have smaller : boundedBy F (f-a • y) := by
      intro r
      by_cases e : r = q
      · subst r
        intro k
        have v := ha k
        rw [oy] at v
        simp only [F,if_true]
        omega
      simpa [F,e] using bounded_sub hf by' a r
    have u := ih (∑ r ∈ s, F r) (by omega) F
      (fun r mr => by simp [F,out r mr]) (by simp [F,ep]) _ smaller rfl
    rw [map_sub,show D (a • y) = a • D y from D.toLinearMap.map_smul a y] at u
    have v := (valAt p).add u (scale_order p a dy)
    rwa [sub_add_cancel] at v
end Geometry017.Direct
end
end

/-! ### Vector017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem vector_of_simple_pole {x : K} {b : Pt} (h : SimplePole x b) :
    Nonempty (VectorField C) := by
  obtain ⟨D,n,d⟩ := normalized_derivation C x
  refine ⟨⟨D,n,?_⟩⟩
  intro p f mf
  by_cases z : f = 0
  · simpa [z] using mf
  have m : 0 ≤ (valAt p).o f := (actual_mem (smooth_dvr C) p f).mp mf z
  apply (actual_mem (smooth_dvr C) p _).mpr
  apply partial_fractions D p (good_powers h D d p) (principalOnCurve C f).support (poles f)
  · intro q mq
    unfold poles
    rw [outside_order mq]
    simp
  · unfold poles
    omega
  · intro q _
    unfold poles
    omega

def HasSimplePole (X : Model) [IsIntegral X.left] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] : Prop :=
  ∃ (x : X.left.functionField) (p : ClosedPt X), SimplePole x p

end Geometry017.Direct
end
end

/-! ### Detect017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
local notation "d" => KaehlerDifferential.D ℂ K

omit [IsProper C.hom] in
lemma differential_ratio {α β : Ω[K⁄ℂ]} (nb : β ≠ 0) :
    ∃ a : K, a • β = α := by
  let e := coordinate C
  refine ⟨e α / e β,e.injective ?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ((map_ne_zero_iff e e.injective).mpr nb)]

end Geometry017.Direct
end
end

/-! ### RationalForm017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def baseAffine : {U : C.left.affineOpens // Nonempty U.val} := by
  apply Classical.choice
  obtain ⟨A,h,m,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint C.left ∈ (⊤ : C.left.Opens) from trivial)
  exact ⟨⟨⟨A,h⟩,⟨⟨_,m⟩⟩⟩⟩

def genericForm : forms C →ₗ[ℂ] Ω[K⁄ℂ] :=
  let A := (baseAffine C).val.val
  have : Nonempty A := (baseAffine C).property
  { toFun := fun w => atGeneric C A (w.val (baseAffine C).val)
    map_add' := by intro w v;exact map_add (atGeneric C A) _ _
    map_smul' := by
      intro c w
      change atGeneric C A (c • w.val (baseAffine C).val) = c • _
      rw [← IsScalarTower.algebraMap_smul (Fn C A) c,atGeneric_mul,AlgHom.commutes,
        IsScalarTower.algebraMap_smul] }

theorem genericForm_eq (w : forms C) (U : C.left.affineOpens) [Nonempty U.val] :
    genericForm C w = atGeneric C U.val (w.val U) := by
  obtain ⟨ω,h⟩ := common_value C w
  rw [h U]
  exact @h (baseAffine C).val (baseAffine C).property

variable [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

end Geometry017.Direct
end
end

/-! ### PrincipalParts017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- A family of representatives which agrees with one rational function modulo
the regular germs. Only the principal parts are prescribed. -/
def solvable : Submodule ℂ (Pt → K) where
  carrier := {u | ∃ f : K, ∀ p : Pt, (valAt p).atLeast (u p - f) 0}
  zero_mem' := ⟨0,fun p => by simp [LocalOrder.atLeast]⟩
  add_mem' := by
    rintro u v ⟨f,h⟩ ⟨g,k⟩
    refine ⟨f+g,fun p => ?_⟩
    rw [Pi.add_apply,add_sub_add_comm]
    exact (valAt p).add (h p) (k p)
  smul_mem' := by
    rintro a u ⟨f,h⟩
    refine ⟨a • f,fun p => ?_⟩
    rw [Pi.smul_apply,← smul_sub]
    exact scale_order p a (h p)

open Classical in
def atOne (p : Pt) : K →ₗ[ℂ] (Pt → K) where
  toFun f q := if q = p then f else 0
  map_add' := by intro x y;ext q;simp;split <;> simp
  map_smul' := by intro a x;ext q;simp

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
@[simp] lemma atOne_here (p : Pt) (f : K) : atOne C p f p = f := by simp [atOne]
omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
@[simp] lemma atOne_away (p q : Pt) (h : q ≠ p) (f : K) : atOne C p f q = 0 := by
  simp [atOne,h]

lemma solvable_single (p : Pt) (u : K) (nu : u ≠ 0) (hu : (valAt p).o u = -1)
    (s : atOne C p u ∈ solvable C) : ∃ f : K, SimplePole f p := by
  obtain ⟨f,h⟩ := s
  have m := h p
  rw [atOne_here] at m
  have nf : f ≠ 0 := by
    intro e
    rw [e,sub_zero] at m
    have := m nu
    omega
  refine ⟨f,nf,?_,?_⟩
  · by_cases e : u-f = 0
    · rwa [← sub_eq_zero.mp e]
    have a := m e
    have b := (valAt p).triangle nu e (by rw [sub_sub_cancel];exact nf)
    rw [sub_sub_cancel] at b
    have c := (valAt p).triangle nf (neg_ne_zero.mpr e)
      (by rw [sub_neg_eq_add,add_sub_cancel];exact nu)
    rw [LocalOrder.neg,sub_neg_eq_add,add_sub_cancel] at c
    omega
  intro q nq
  have k := h q
  rw [atOne_away C p q nq,zero_sub] at k
  simpa only [LocalOrder.neg] using k (neg_ne_zero.mpr nf)

end Geometry017.Direct
end
end

/-! ### NoObstruction017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem simple_everywhere (h : HasSimplePole C) (p : Pt) : ∃ x : K, SimplePole x p := by
  obtain ⟨x,q,hx⟩ := h
  by_cases e : p = q
  · exact ⟨x,e.symm ▸ hx⟩
  have m := (actual_mem (smooth_dvr C) p x).mpr (fun _ => hx.away p e)
  obtain ⟨a,ha⟩ := actual_residue (smooth_dvr C) p x m
  have k := hx.shift a
  exact ⟨_,k.flip (q := p) (ha k.nz)⟩

end Geometry017.Direct
end
end

/-! ### Chart017 -/

section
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
end
end

/-! ### BoundD017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

set_option backward.isDefEq.respectTransparency.types false in
lemma derivative_bound (p : Pt) (D : Derivation ℂ K K) :
    ∃ k : ℤ, ∀ f : K, (valAt p).atLeast f 0 → (valAt p).atLeast (D f) k := by
  let L := valAt p
  obtain ⟨U,hU,m,b,hb⟩ := smooth_chart C p
  have : Nonempty U := ⟨⟨p.val,m⟩⟩
  let v : K := D.liftKaehlerDifferential (atGeneric C U b)
  let k := L.o v
  have bd (a : Fn C U) : L.atLeast (D (intoField C U a)) k := by
    obtain ⟨c,hc⟩ := hb (KaehlerDifferential.D ℂ (Fn C U) a)
    have cm : inStalk C p (intoField C U c) :=
      ⟨C.left.presheaf.germ U p.val m c,
        C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) c⟩
    have ca : L.atLeast (intoField C U c) 0 := (actual_mem (smooth_dvr C) p _).mp cm
    rw [← D.liftKaehlerDifferential_comp_D,← atGeneric_d,← hc,atGeneric_mul,
      D.liftKaehlerDifferential.map_smul,smul_eq_mul]
    simpa only [zero_add] using L.mul ca (show L.atLeast v k from fun _ => le_rfl)
  refine ⟨k,?_⟩
  intro f hf
  obtain ⟨a,b',e,n,h⟩ := fraction_at C p U hU m f ((actual_mem (smooth_dvr C) p _).mpr hf)
  have ib := (actual_mem (smooth_dvr C) p _).mp h
  have fd : D f = (intoField C U b')⁻¹ *
      (D (intoField C U a) + -(f * D (intoField C U b'))) := by
    have y := congrArg D e
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at y
    apply mul_left_cancel₀ n
    rw [mul_inv_cancel_left₀ n]
    linear_combination y
  rw [fd]
  have neg : L.atLeast (-(f * D (intoField C U b'))) k := by
    intro nz
    rw [L.neg]
    simpa only [zero_add] using L.mul hf (bd b') (neg_ne_zero.mp nz)
  simpa only [zero_add] using L.mul ib (L.add (bd a) neg)
end Geometry017.Direct
end
end

/-! ### Raise017 -/

section
noncomputable section
namespace Geometry017.Direct.LocalOrder
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}
variable (L : LocalOrder K)

lemma raise_bound
    (res : ∀ g, L.atLeast g 0 → ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1)
    (cn : ∀ n : ℕ, n ≠ 0 → L.o (n:K) = 0)
    (f : K) (nf : f ≠ 0) (pos : 0 < L.o f) (k : ℤ)
    (df : L.atLeast (D f) (L.o f + k))
    (ih : ∀ g, L.atLeast g 0 → L.atLeast (D g) k) :
    ∀ g, L.atLeast g 0 → L.atLeast (D g) (k+1) := by
  obtain ⟨t,nt,ot⟩ := L.param
  obtain ⟨n,hn⟩ : ∃ n : ℕ, L.o f = (n:ℤ)+1 := ⟨(L.o f-1).toNat,by omega⟩
  let u := f/t^(n+1)
  have nu : u ≠ 0 := div_ne_zero nf (pow_ne_zero _ nt)
  have ou : L.o u = 0 := by
    rw [show u = f/t^(n+1) from rfl,L.divO nf (pow_ne_zero _ nt),L.parameter_pow nt ot]
    omega
  have identity : D t * (((n+1:ℕ):K)*u) = D f/t^n + -(t*D u) := by
    have e : t^(n+1)*u = f := mul_div_cancel₀ _ (pow_ne_zero _ nt)
    have y := congrArg D e
    rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,
        nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ] at y
    apply mul_left_cancel₀ (pow_ne_zero n nt)
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero n nt)]
    linear_combination y
  have dt : L.atLeast (D t) (k+1) := by
    intro e
    have a : L.atLeast (D f/t^n) (k+1) := by
      intro nz
      have b : D f ≠ 0 := fun z => nz (by rw [z,zero_div])
      rw [L.divO b (pow_ne_zero n nt),L.parameter_pow nt ot]
      have := df b
      omega
    have b : L.atLeast (-(t*D u)) (k+1) := by
      intro nz
      rw [L.neg,add_comm]
      exact L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih u (fun _ => ou.ge)) (neg_ne_zero.mp nz)
    have c := L.add a b
    rw [← identity] at c
    have ne : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have z := c (mul_ne_zero e (mul_ne_zero ne nu))
    rw [L.product e (mul_ne_zero ne nu),L.product ne nu,cn _ (Nat.succ_ne_zero n),ou] at z
    omega
  intro g hg
  obtain ⟨c,hc⟩ := res g hg
  let b := (g-algebraMap ℂ K c)/t
  have hb : L.atLeast b 0 := by
    intro nb
    have e : g-algebraMap ℂ K c ≠ 0 := fun z => nb (by simp [b,z])
    rw [show b = (g-algebraMap ℂ K c)/t from rfl,L.divO e nt,ot]
    exact sub_nonneg.mpr (hc e)
  have dg : D g = t*D b + b*D t := by
    have eb : t*b = g-algebraMap ℂ K c := mul_div_cancel₀ _ nt
    have h := congrArg D eb
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,D.map_algebraMap,sub_zero] at h
    exact h.symm
  rw [dg]
  apply L.add
  · simpa only [add_comm (1:ℤ)] using L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih b hb)
  · simpa only [zero_add] using L.mul hb dt
end Geometry017.Direct.LocalOrder
end
end

/-! ### TestD017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem local_derivative_test (p : Pt) (D : Derivation ℂ K K) (f : K)
    (nf : f ≠ 0) (pos : 0 < (valAt p).o f) (b : ℤ)
    (df : (valAt p).atLeast (D f) ((valAt p).o f - 1 + b)) :
    ∀ g, (valAt p).atLeast g 0 → (valAt p).atLeast (D g) b := by
  let L := valAt p
  have res (g) (m : L.atLeast g 0) : ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1 :=
    actual_residue (smooth_dvr C) p g ((actual_mem (smooth_dvr C) p _).mpr m)
  have cn (n : ℕ) (hn : n ≠ 0) : L.o (n:K) = 0 := by
    simpa only [map_natCast] using scalar_value p (n:ℂ) (Nat.cast_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := derivative_bound p D
  have lift (n : ℕ) (le : k + n ≤ b) : ∀ g, L.atLeast g 0 → L.atLeast (D g) (k+n) := by
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      apply L.raise_bound res cn f nf pos _ _ (ih (by omega))
      intro h
      have y : L.o f - 1 + b ≤ L.o (D f) := df h
      omega
  intro g m n
  by_cases h : k ≤ b
  · have u := lift (b-k).toNat (by omega) g m n
    change b ≤ L.o (D g)
    omega
  exact (le_of_not_ge h).trans (hk g m n)

theorem regular_iff (p : Pt) (D : Derivation ℂ K K) (f : K)
    (nf : f ≠ 0) (pos : 0 < (valAt p).o f) :
    (∀ g, inStalk C p g → inStalk C p (D g)) ↔
    (valAt p).atLeast (D f) ((valAt p).o f - 1) := by
  simp only [actual_mem (smooth_dvr C)]
  constructor
  · intro h
    have e : (((valAt p).o f).toNat:ℤ) = (valAt p).o f := Int.toNat_of_nonneg pos.le
    have k := (valAt p).lose_one h ((valAt p).o f).toNat f (fun _ => e.le)
    rwa [e] at k
  intro h
  exact local_derivative_test p D f nf pos 0 (by simpa using h)
end Geometry017.Direct
end
end
