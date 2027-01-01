import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Unramified.LocalRing
import DistanceCurves.Generic.Statement
import DistanceCurves.Generic.Derivations

/-!
# Orders at the closed points of a smooth proper curve

The local ring at a closed point is a discrete valuation ring (`smooth_dvr`), every nonzero rational
function has finitely many zeros and poles (`actual_finite`), a function without poles is constant
(`constant_of_all_stalks`, by the valuative criterion), and a derivation that preserves the local
rings lowers a positive order by at most one (`LocalOrder.lose_one`). `VectorField C` is the type of
nonzero derivations of the function field that preserve all local rings at closed points.
-/

set_option autoImplicit false

/-! ### LocalOrder -/

section
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

/-- An additive discrete order, extended arbitrarily at zero. -/
structure LocalOrder (K : Type) [Field K] where
  o : K → ℤ
  product : ∀ {f g}, f ≠ 0 → g ≠ 0 → o (f*g) = o f + o g
  triangle : ∀ {f g}, f ≠ 0 → g ≠ 0 → f-g ≠ 0 → min (o f) (o g) ≤ o (f-g)
  param : ∃ t, t ≠ 0 ∧ o t = 1

namespace LocalOrder
variable (L : LocalOrder K)
omit [Algebra ℂ K] in
lemma one : L.o 1 = 0 := by
  have h := L.product one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega
omit [Algebra ℂ K] in
lemma neg (f : K) : L.o (-f) = L.o f := by
  by_cases e : f = 0
  · simp [e]
  have k := L.product (neg_ne_zero.mpr e) (neg_ne_zero.mpr e)
  rw [neg_mul_neg,L.product e e] at k
  omega

def atLeast (f : K) (n : ℤ) := f ≠ 0 → n ≤ L.o f
lemma add {f g : K} {n : ℤ} (a : L.atLeast f n) (b : L.atLeast g n) :
    L.atLeast (f+g) n := by
  by_cases u : f = 0
  · simpa [u] using b
  by_cases v : g = 0
  · simpa [v] using a
  intro h
  have e := L.triangle u (neg_ne_zero.mpr v) (by simpa using h)
  rw [L.neg,sub_neg_eq_add] at e
  exact (le_min (a u) (b v)).trans e

omit [Algebra ℂ K] in
lemma mul {f g : K} {m n : ℤ} (a : L.atLeast f m) (b : L.atLeast g n) :
    L.atLeast (f*g) (m+n) := by
  intro h
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp h
  rw [L.product u v]
  exact add_le_add (a u) (b v)

lemma lose_one (pres : ∀ f, L.atLeast f 0 → L.atLeast (D f) 0)
    (n : ℕ) (f : K) (h : L.atLeast f n) : L.atLeast (D f) ((n:ℤ)-1) := by
  induction n generalizing f with
  | zero =>
    intro e
    have := pres f h e
    omega
  | succ n ih =>
    by_cases hf : f = 0
    · simp [hf,atLeast]
    obtain ⟨t,nt,ot⟩ := L.param
    let g := f/t
    have eg : t*g = f := mul_div_cancel₀ f nt
    have ng : g ≠ 0 := div_ne_zero hf nt
    have hg : L.atLeast g n := by
      intro _
      have k := L.product nt ng
      rw [eg,ot] at k
      have := h hf
      omega
    rw [← eg,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    apply L.add
    · have k := L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih g hg)
      convert k using 1
      omega
    · have k := L.mul hg (pres t (fun _ => by omega))
      convert k using 1
      omega
end LocalOrder
end Geometry017.Direct
end
end

/-! ### Kernel017 -/

section
noncomputable section
namespace Geometry017.Direct.LocalOrder
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}
variable (L : LocalOrder K)

omit [Algebra ℂ K] [CharZero K] in
lemma divO {f g : K} (nf : f ≠ 0) (ng : g ≠ 0) : L.o (f/g) = L.o f - L.o g := by
  have e := L.product (div_ne_zero nf ng) ng
  rw [div_mul_cancel₀ f ng] at e
  omega

omit [Algebra ℂ K] [CharZero K] in
lemma invO {f : K} (nf : f ≠ 0) : L.o f⁻¹ = -L.o f := by
  simpa [L.one] using L.divO one_ne_zero nf

omit [Algebra ℂ K] [CharZero K] in
lemma parameter_pow {t : K} (nt : t ≠ 0) (ot : L.o t = 1) (n : ℕ) :
    L.o (t^n) = (n:ℤ) := by
  induction n with
  | zero => simp [L.one]
  | succ n ih => rw [pow_succ,L.product (pow_ne_zero n nt) nt,ot,ih]; omega

theorem no_positive (nz : D ≠ 0)
    (pres : ∀ g, L.atLeast g 0 → L.atLeast (D g) 0)
    (res : ∀ g, L.atLeast g 0 → ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1)
    (cn : ∀ n : ℕ, n ≠ 0 → L.o (n:K) = 0)
    (f : K) (nf : f ≠ 0) (df : D f = 0) (pos : 0 < L.o f) : False := by
  obtain ⟨t,nt,ot⟩ := L.param
  obtain ⟨n,hn⟩ : ∃ n : ℕ, L.o f = (n:ℤ)+1 := ⟨(L.o f-1).toNat,by omega⟩
  let u := f/t^(n+1)
  have nu : u ≠ 0 := div_ne_zero nf (pow_ne_zero _ nt)
  have ou : L.o u = 0 := by
    rw [show u = f/t^(n+1) from rfl,L.divO nf (pow_ne_zero _ nt),L.parameter_pow nt ot]
    omega
  have identity : D t * (((n+1:ℕ):K)*u) = -(t*D u) := by
    have e : t^(n+1)*u = f := mul_div_cancel₀ _ (pow_ne_zero _ nt)
    have d : D (t^(n+1)*u) = 0 := by rw [e,df]
    rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,
        nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ] at d
    apply mul_left_cancel₀ (pow_ne_zero n nt)
    linear_combination d
  have lift (k : ℕ) : ∀ g, L.atLeast g 0 → L.atLeast (D g) k := by
    induction k with
    | zero => simpa using pres
    | succ k ih =>
      have dt : L.atLeast (D t) ((k:ℤ)+1) := by
        intro e
        have a := L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih u (fun _ => ou.ge))
        have ne : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h := L.product e (mul_ne_zero ne nu)
        rw [identity,L.neg,L.product ne nu,cn _ (Nat.succ_ne_zero n),ou] at h
        have q : t*D u ≠ 0 := by
          intro z
          exact mul_ne_zero e (mul_ne_zero ne nu) (by rw [identity,z,neg_zero])
        have := a q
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
      rw [dg,Nat.cast_succ]
      apply L.add
      · simpa only [add_comm (1:ℤ)] using L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih b hb)
      · simpa only [zero_add] using L.mul hb dt
  have van (g : K) (hg : L.atLeast g 0) : D g = 0 := by
    by_contra h
    have := lift ((L.o (D g)).toNat+1) g hg h
    omega
  apply nz
  apply Derivation.ext
  intro g
  change D g = 0
  by_cases h : L.atLeast g 0
  · exact van g h
  unfold atLeast at h
  push Not at h
  have v := van g⁻¹ (fun _ => by rw [L.invO h.1];omega)
  simpa [Derivation.leibniz_inv,h.1] using v
end Geometry017.Direct.LocalOrder
end
end

/-! ### CurveBridge -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory

abbrev ClosedPt (C : Model) := {p : C.left // IsClosed ({p} : Set C.left)}

variable (C : Model) [IsIntegral C.left]
local notation "K" => C.left.functionField
local instance scalarField : Algebra ℂ K := (constants C).toAlgebra
local instance zeroChar : CharZero K := charZero_of_injective_ringHom (constants C).injective

def inStalk (p : ClosedPt C) (f : K) : Prop :=
  ∃ a : C.left.presheaf.stalk p.val,
    (C.left.presheaf.stalkSpecializes (genericPoint_specializes p.val)) a = f

structure Divisors where
  atPoint : ClosedPt C → LocalOrder K
  nonempty : Nonempty (ClosedPt C)
  compat : ∀ p f, inStalk C p f ↔ (atPoint p).atLeast f 0
  residue : ∀ p f, inStalk C p f → ∃ c : ℂ, (atPoint p).atLeast (f - constants C c) 1
  principal : K → ClosedPt C →₀ ℤ
  value : ∀ f p, principal f p = (atPoint p).o f
  degree : ∀ f, f ≠ 0 → ∑ p ∈ (principal f).support, principal f p = 0

structure VectorField where
  D : Derivation ℂ K K
  nz : D ≠ 0
  preserves : ∀ p f, inStalk C p f → inStalk C p (D f)

variable {C}
lemma scalar_stalk (p : ClosedPt C) (c : ℂ) : inStalk C p (constants C c) := by
  let s := (C.hom.appLE ⊤ ⊤ le_top) ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  have m : p.val ∈ (⊤ : C.left.Opens) := by simp
  exact ⟨C.left.presheaf.germ ⊤ p.val m s,
    C.left.presheaf.germ_stalkSpecializes_apply m (genericPoint_specializes p.val) s⟩

lemma Divisors.scalars (A : Divisors C) (p : ClosedPt C) (c : ℂ) (nc : c ≠ 0) :
    (A.atPoint p).o (constants C c) = 0 := by
  have e := (map_ne_zero_iff _ (constants C).injective).mpr nc
  have h := (A.compat p _).mp (scalar_stalk p c) e
  have k := (A.compat p _).mp (scalar_stalk p c⁻¹)
  rw [map_inv₀] at k
  have u := k (inv_ne_zero e)
  rw [LocalOrder.invO _ e] at u
  omega

lemma Divisors.kernel (A : Divisors C) (V : VectorField C) (f : K) (df : V.D f = 0) :
    ∃ c, f = constants C c := by
  obtain ⟨p⟩ := A.nonempty
  let L := A.atPoint p
  have pr (g) (u : L.atLeast g 0) : L.atLeast (V.D g) 0 :=
    (A.compat p _).mp (V.preserves p g ((A.compat p _).mpr u))
  have res (g) (u : L.atLeast g 0) : ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1 :=
    A.residue p g ((A.compat p _).mpr u)
  have cn (n : ℕ) (hn : n ≠ 0) : L.o (n:K) = 0 := by
    simpa only [map_natCast] using A.scalars p (n:ℂ) (Nat.cast_ne_zero.mpr hn)
  have reg : L.atLeast f 0 := by
    intro nf
    by_contra! h
    apply L.no_positive V.nz pr res cn f⁻¹ (inv_ne_zero nf)
    · simp [Derivation.leibniz_inv,df]
    rw [L.invO nf]
    omega
  obtain ⟨c,hc⟩ := res f reg
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra ne
  apply L.no_positive V.nz pr res cn (f-algebraMap ℂ K c) ne
  · rw [map_sub,df,V.D.map_algebraMap,sub_zero]
  exact hc ne

lemma Divisors.pole (A : Divisors C) (V : VectorField C) (f : K) (df : V.D f ≠ 0) :
    ∃ p, A.principal f p < 0 := by
  by_contra! h
  obtain ⟨p⟩ := A.nonempty
  obtain ⟨c,hc⟩ := A.residue p f ((A.compat p f).mpr (fun _ => by rw [← A.value];exact h p))
  have dc : V.D (constants C c) = 0 := V.D.map_algebraMap c
  have ne : f - constants C c ≠ 0 := fun e => df (by rw [sub_eq_zero.mp e,dc])
  let g := f - constants C c
  have pos : 1 ≤ A.principal g p := by rw [A.value]; exact hc ne
  have nn (q) : 0 ≤ A.principal g q := by
    rw [A.value]
    by_cases z : c = 0
    · simp only [g,z,map_zero,sub_zero,← A.value]; exact h q
    have nf : f ≠ 0 := fun e => df (by rw [e,map_zero])
    exact le_trans (le_min (by rw [← A.value]; exact h q) (A.scalars q c z).ge)
      ((A.atPoint q).triangle nf ((map_ne_zero_iff _ (constants C).injective).mpr z) ne)
  have m : p ∈ (A.principal g).support := Finsupp.mem_support_iff.mpr (by omega)
  have u := Finset.single_le_sum (f := fun q => A.principal g q) (fun q _ => nn q) m
  rw [A.degree g ne] at u
  omega

def Divisors.orders (A : Divisors C) (V : VectorField C) : Orders V.D where
  Pt := ClosedPt C
  ord := A.principal
  mul := by
    intro f g h k p
    simp only [A.value,(A.atPoint p).product h k]
  sub := by
    intro f g h k e p
    simp only [A.value]
    exact (A.atPoint p).triangle h k e
  neg := by intro f p; rw [A.value,A.value,LocalOrder.neg]
  const := by
    intro f df nf p
    obtain ⟨c,rfl⟩ := A.kernel V f df
    rw [A.value]
    exact A.scalars _ _ (fun e => nf (by simp [e]))
  regular := by
    intro f nf df p
    rw [A.value,A.value]
    intro h
    let L := A.atPoint p
    have pr (g) (u : L.atLeast g 0) : L.atLeast (V.D g) 0 :=
      (A.compat p _).mp (V.preserves p g ((A.compat p _).mpr u))
    refine max_le (pr f (fun _ => h) df) ?_
    have k := L.lose_one pr (L.o f).toNat f (fun _ => (Int.toNat_of_nonneg h).le) df
    rw [Int.toNat_of_nonneg h] at k
    exact k
  degree := A.degree
  pole := A.pole V
end Geometry017.Direct
end
end

/-! ### AxisOnCurve -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory

attribute [local instance] scalarField zeroChar

theorem curve_inputs {C : Model} [IsIntegral C.left] (A : Divisors C) (V : VectorField C) :
    FibreInput V.D ∧ PlaneInput V.D :=
  ⟨(A.orders V).fibres,(A.orders V).plane⟩

theorem curve_axis {C : Model} [IsIntegral C.left] (A : Divisors C) (V : VectorField C)
    {m : ℕ} (a : Fin m → ℝ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → C.left.functionField) (model : PresentsCurve C r)
    (x q : C.left.functionField) (eq : ∀ i, r i^2 = (x-constants C (a i))^2+q) : q = 0 := by
  let E := IntermediateField.adjoin ℂ (Set.range r)
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro y (⟨c,rfl⟩ | h)
    · exact E.algebraMap_mem c
    · exact IntermediateField.subset_adjoin ℂ (Set.range r) h
  rw [model.2.2.2] at sub
  have gen : E = ⊤ := top_unique (fun y _ => sub (Subfield.mem_top y))
  exact (A.orders V).axis V.nz hm x q (fun i => constants C (a i)) r
    (fun i => V.D.map_algebraMap (a i)) ((constants C).injective.comp
      (Complex.ofReal_injective.comp ha)) gen eq

def GeometricInput : Prop :=
  ∀ (C : Model) [IsIntegral C.left], IsProper C.hom → SmoothOfRelativeDimension 1 C.hom →
    genus C ≤ 1 → Nonempty (Divisors C) ∧ Nonempty (VectorField C)

theorem axis_of_geometry (h : GeometricInput) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField),
    PresentsCurve C r → ∀ x q : C.left.functionField,
    (∀ i, r i^2 = (x-constants C (a i))^2+q) → genus C ≤ 1 → q = 0 := by
  intro m a hm ha C inst r model x q eq g
  obtain ⟨⟨A⟩,⟨V⟩⟩ := h C model.1 model.2.1 g
  exact curve_axis A V a hm ha r model x q eq
end Geometry017.Direct
end
end

/-! ### Dvr017 -/

section
noncomputable section
namespace Geometry017.Direct
open WithZero AlgebraicGeometry
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

def dvrOrder : LocalOrder K where
  o f := WithZero.log (Ring.ordFrac R f)
  product := by
    intro f g h k
    rw [map_mul,log_mul ((map_ne_zero _).mpr h) ((map_ne_zero _).mpr k)]
  triangle := by
    intro f g h k e
    have neg : Ring.ordFrac R (-g) = Ring.ordFrac R g := by
      have a := map_mul (Ring.ordFrac R) (-g) (-g)
      rw [neg_mul_neg,map_mul] at a
      have t := congrArg WithZero.log a
      have u : Ring.ordFrac R g ≠ 0 := (map_ne_zero _).mpr k
      have v : Ring.ordFrac R (-g) ≠ 0 := (map_ne_zero _).mpr (neg_ne_zero.mpr k)
      rw [log_mul u u,log_mul v v] at t
      have e' : WithZero.log (Ring.ordFrac R (-g)) = WithZero.log (Ring.ordFrac R g) := by omega
      exact (exp_log v).symm.trans ((congrArg WithZero.exp e').trans (exp_log u))
    have a := Ring.ordFrac_add (R := R) f (-g) (by rwa [← sub_eq_add_neg])
    rw [neg,← sub_eq_add_neg] at a
    rw [min_le_iff,log_le_log ((map_ne_zero _).mpr h) ((map_ne_zero _).mpr e),
      log_le_log ((map_ne_zero _).mpr k) ((map_ne_zero _).mpr e)]
    exact min_le_iff.mp a
  param := by
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
    exact ⟨algebraMap R K t,(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero,
      by rw [Ring.ordFrac_irreducible ht,log_exp]⟩

theorem dvr_mem (f : K) :
    (∃ a : R, algebraMap R K a = f) ↔ (dvrOrder R K).atLeast f 0 := by
  constructor
  · rintro ⟨a,rfl⟩ h
    change 0 ≤ WithZero.log (Ring.ordFrac R (algebraMap R K a))
    rw [← log_one, log_le_log one_ne_zero ((map_ne_zero _).mpr h)]
    exact Ring.ordFrac_ge_one_of_ne_zero (fun e => h (by simp [e]))
  intro h
  by_cases e : f = 0
  · exact ⟨0,by simp [e]⟩
  have k : 1 ≤ Ring.ordFrac R f := (log_le_log one_ne_zero ((map_ne_zero _).mpr e)).mp
    (by rw [log_one];exact h e)
  rw [Ring.ordFrac_eq_valuation_inv] at k
  apply IsDiscreteValuationRing.exists_lift_of_le_one
  by_contra! lt
  exact (not_lt.mpr k) (inv_lt_one_of_one_lt₀ lt)

theorem dvr_unit {a : R} (u : IsUnit a) :
    (dvrOrder R K).o (algebraMap R K a) = 0 := by
  change WithZero.log (Ring.ordFrac R _) = 0
  rw [Ring.ordFrac_of_isUnit u,log_one]

end Geometry017.Direct
end
end

/-! ### Geometric017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
variable {C : Model} [IsIntegral C.left]
def StalkDVR (C : Model) [IsIntegral C.left] : Prop :=
  ∀ p : ClosedPt C, IsDiscreteValuationRing (C.left.presheaf.stalk p.val)

attribute [local instance] specializationOrder

lemma finite_boundary [NoetherianSpace C.left] (d : StalkDVR C)
    (U : C.left.Opens) [Nonempty U] : {p : ClosedPt C | p.val ∉ U}.Finite := by
  classical
  obtain ⟨s,fs,cl,irr,cover⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    U.isOpen.isClosed_compl
  have thin (Z) (m : Z ∈ s) : {p : ClosedPt C | p.val ∈ Z}.Subsingleton := by
    let y := (irr Z m).genericPoint
    have gy : IsGenericPoint y Z := (irr Z m).isGenericPoint_genericPoint (cl Z m)
    have out : y ∉ U := by
      change y ∈ (U : Set C.left)ᶜ
      rw [cover]
      exact Set.mem_sUnion_of_mem gy.mem m
    have lt : y < genericPoint C.left := by
      refine lt_of_le_of_ne (genericPoint_specializes y) ?_
      intro e
      apply out
      rw [e]
      obtain ⟨z⟩ := (inferInstance : Nonempty U)
      exact (genericPoint_specializes z.val).mem_open U.isOpen z.property
    have eq (p : ClosedPt C) (hp : p.val ∈ Z) : p.val = y := by
      have le : p.val ≤ y := gy.specializes hp
      by_contra ne
      have := d p
      have k := ringKrullDim_stalk_eq_coheight p.val
      rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at k
      have c : coheight p.val = 1 := by exact_mod_cast k.symm
      have a := coheight_add_one_le lt
      have b := coheight_add_one_le (lt_of_le_of_ne le ne)
      rw [c] at b
      have u : (1 : ℕ∞) ≤ coheight y := le_trans (by simp) a
      have v := (add_le_add_left u 1).trans b
      exact (not_le_of_gt (ENat.lt_add_left (n := 1) (k := 1) (by simp) (by simp))) v
    exact fun p hp q hq => Subtype.ext ((eq p hp).trans (eq q hq).symm)
  have fin := fs.biUnion (fun Z m => (thin Z m).finite)
  apply fin.subset
  intro p hp
  change p.val ∈ (U : Set C.left)ᶜ at hp
  rw [cover] at hp
  obtain ⟨Z,m,h⟩ := Set.mem_sUnion.mp hp
  exact Set.mem_biUnion m h

lemma noeth_of_proper (C : Model) [IsProper C.hom] : AlgebraicGeometry.IsNoetherian C.left := by
  have : QuasiCompact C.hom := inferInstance
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  exact ⟨⟩
end Geometry017.Direct
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory WithZero
variable {C : Model} [IsIntegral C.left]

omit [IsIntegral C.left] in
set_option backward.isDefEq.respectTransparency.types false in
lemma scalar_residue [LocallyOfFiniteType C.hom] (p : ClosedPt C) :
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ C.hom.appTop ≫ C.left.presheaf.germ ⊤ p.val trivial ≫
      C.left.residue p.val = (residueFieldIsoBase C.hom p.val p.property).inv := by
  let e := (residueFieldIsoBase C.hom p.val p.property).inv
  have k := Scheme.ΓSpecIso_inv_naturality e
  have he : Spec.map e = C.left.fromSpecResidueField p.val ≫ C.hom :=
    SpecMap_residueFieldIsoBase_inv C.hom p.val p.property
  rw [he,Scheme.Hom.comp_appTop,Scheme.fromSpecResidueField,Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop] at k
  have z : (Spec (C.left.presheaf.stalk p.val)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (C.left.presheaf.stalk p.val)).Opens) ≤ ⊤)).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [z,Category.comp_id,Category.assoc,← Scheme.ΓSpecIso_inv_naturality] at k
  apply (cancel_mono (Scheme.ΓSpecIso (C.left.residueField p.val)).inv).mp
  simp only [Category.assoc]
  exact k.symm

lemma dvr_positive (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (a : R)
    (h : IsLocalRing.residue R a = 0) :
    (dvrOrder R K).atLeast (algebraMap R K a) 1 := by
  intro ne
  have nu : ¬IsUnit a := mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
    ((IsLocalRing.residue_eq_zero_iff _).mp h))
  have nn := (dvr_mem R K _).mp ⟨a,rfl⟩ ne
  have nz : (dvrOrder R K).o (algebraMap R K a) ≠ 0 := by
    intro z
    apply nu
    apply (Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing (K := K)).mpr
    change WithZero.log (Ring.ordFrac R (algebraMap R K a)) = 0 at z
    have nnz : Ring.ordFrac R (algebraMap R K a) ≠ 0 := (map_ne_zero _).mpr ne
    exact (exp_log nnz).symm.trans ((congrArg WithZero.exp z).trans exp_zero)
  omega
end Geometry017.Direct
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C : Model} [IsIntegral C.left]
local notation "K" => C.left.functionField

def actualOrder (d : StalkDVR C) (p : ClosedPt C) : LocalOrder K :=
  have := d p
  dvrOrder (C.left.presheaf.stalk p.val) K

lemma actual_mem (d : StalkDVR C) (p : ClosedPt C) (f : K) :
    inStalk C p f ↔ (actualOrder d p).atLeast f 0 := by
  have := d p
  exact dvr_mem (C.left.presheaf.stalk p.val) K f

lemma actual_finite [NoetherianSpace C.left] (d : StalkDVR C) (f : K) :
    (Function.support (fun p => (actualOrder d p).o f)).Finite := by
  classical
  by_cases e : f = 0
  · have h : (fun p => (actualOrder d p).o f) = (0 : ClosedPt C → ℤ) := by
      ext p
      have := d p
      change WithZero.log (Ring.ordFrac (C.left.presheaf.stalk p.val) f) = 0
      rw [e,map_zero,WithZero.log_zero]
    rw [h,Function.support_zero]
    exact Set.finite_empty
  obtain ⟨U,_,s,hu,eq,u⟩ := exists_isUnit_germ_eq C.left f e
  apply (finite_boundary d U).subset
  intro p hp m
  have := d p
  apply hp
  change (actualOrder d p).o f = 0
  rw [← eq]
  have unit := u.map (C.left.presheaf.germ U p.val m).hom
  have k := dvr_unit (C.left.presheaf.stalk p.val) K unit
  rw [C.left.algebraMap_germ_eq_germToFunctionField m s] at k
  exact k

def actualPrincipal [NoetherianSpace C.left] (d : StalkDVR C) (f : K) : ClosedPt C →₀ ℤ :=
  Finsupp.ofSupportFinite _ (actual_finite d f)

def DegreeZero [NoetherianSpace C.left] (d : StalkDVR C) : Prop :=
  ∀ f : K, f ≠ 0 → ∑ p ∈ (actualPrincipal d f).support, actualPrincipal d f p = 0
end Geometry017.Direct
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C : Model} [IsIntegral C.left]
local notation "K" => C.left.functionField

set_option backward.isDefEq.respectTransparency.types false in
lemma actual_residue [LocallyOfFiniteType C.hom] (d : StalkDVR C) (p : ClosedPt C)
    (f : K) (hf : inStalk C p f) :
    ∃ c : ℂ, (actualOrder d p).atLeast (f-constants C c) 1 := by
  obtain ⟨a,rfl⟩ := hf
  have := d p
  let e := residueFieldIsoBase C.hom p.val p.property
  let c : ℂ := e.hom (C.left.residue p.val a)
  let s := C.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)
  let b := C.left.presheaf.germ ⊤ p.val trivial s
  have mb : algebraMap (C.left.presheaf.stalk p.val) K b = constants C c := by
    have app : C.hom.appLE ⊤ ⊤ le_top = C.hom.appTop := Scheme.Hom.appLE_eq_app C.hom
    unfold constants
    rw [app]
    exact C.left.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := p.val) trivial
      (genericPoint_specializes p.val) s
  have m : C.left.residue p.val b = C.left.residue p.val a := by
    have k := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (scalar_residue p)) c
    change C.left.residue p.val b = e.inv c at k
    exact k.trans (e.hom_inv_id_apply _)
  refine ⟨c,?_⟩
  change (actualOrder d p).atLeast (algebraMap (C.left.presheaf.stalk p.val) K a - _) 1
  rw [← mb,← map_sub]
  apply dvr_positive
  rw [map_sub]
  exact sub_eq_zero.mpr m.symm

def divisorsOfDegree [IsProper C.hom] [NoetherianSpace C.left] [CompactSpace C.left]
    (d : StalkDVR C) (deg : DegreeZero d) : Divisors C where
  atPoint := actualOrder d
  nonempty := by
    obtain ⟨x,_,h⟩ := (isClosed_univ : IsClosed (Set.univ : Set C.left)).exists_closed_singleton
      Set.univ_nonempty
    exact ⟨⟨x,h⟩⟩
  compat := actual_mem d
  residue := actual_residue d
  principal := actualPrincipal d
  value := by intro f p; rfl
  degree := deg

def RemainingGeometry : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom], SmoothOfRelativeDimension 1 X.hom →
    genus X ≤ 1 →
    letI := noeth_of_proper X
    (∃ d : StalkDVR X, DegreeZero d) ∧ Nonempty (VectorField X)

theorem geometric_of_remaining (h : RemainingGeometry) : GeometricInput := by
  intro X inst proper smooth g
  have := noeth_of_proper X
  obtain ⟨⟨d,deg⟩,v⟩ := h X smooth g
  exact ⟨⟨divisorsOfDegree d deg⟩,v⟩
end Geometry017.Direct

namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory IsLocalRing
variable {C : Model} [IsIntegral C.left]

theorem axis_reduced (h : RemainingGeometry) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_of_geometry (geometric_of_remaining h)
end Geometry017.Direct
end
end
end
end
end

/-! ### Smooth017 -/

section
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
end
end

/-! ### Proper017 -/

section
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
end
end

/-! ### Fibres017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

lemma scalar_value (p : ClosedPt C) (c : ℂ) (nc : c ≠ 0) :
    (actualOrder (smooth_dvr C) p).o (constants C c) = 0 := by
  have e := (map_ne_zero_iff _ (constants C).injective).mpr nc
  have h := (actual_mem (smooth_dvr C) p _).mp (scalar_stalk p c) e
  have k := (actual_mem (smooth_dvr C) p _).mp (scalar_stalk p c⁻¹)
  rw [map_inv₀] at k
  have u := k (inv_ne_zero e)
  rw [LocalOrder.invO _ e] at u
  omega

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shift_moving {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) :
    ∀ b, constants C b ≠ f-constants C a := by
  intro b e
  apply h (b+a)
  rw [map_add,e,sub_add_cancel]

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shift_nonzero {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) :
    f - constants C a ≠ 0 := sub_ne_zero.mpr (h a).symm

theorem common_poles {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) (p : ClosedPt C) :
    min (principalOnCurve C (f-constants C a) p) 0 = min (principalOnCurve C f p) 0 := by
  by_cases z : a = 0
  · simp [z]
  let L := actualOrder (smooth_dvr C) p
  have nf : f ≠ 0 := fun e => h 0 (by rw [map_zero,e])
  have na := (map_ne_zero_iff _ (constants C).injective).mpr z
  have m : L.o (constants C a) = 0 := scalar_value p a z
  have u := L.triangle nf na (shift_nonzero h a)
  have v := L.triangle (shift_nonzero h a) (neg_ne_zero.mpr na)
    (by rw [sub_neg_eq_add,sub_add_cancel];exact nf)
  rw [L.neg,sub_neg_eq_add,sub_add_cancel] at v
  change min (L.o (f-constants C a)) 0 = min (L.o f) 0
  omega

theorem distinct_fibres {f : K} (h : ∀ c, constants C c ≠ f)
    (a b : ℂ) (p : ClosedPt C)
    (u : 0 < principalOnCurve C (f-constants C a) p)
    (v : 0 < principalOnCurve C (f-constants C b) p) : a = b := by
  by_contra ne
  let L := actualOrder (smooth_dvr C) p
  have nn := sub_ne_zero.mpr (Ne.symm ne)
  have e : (f-constants C a)-(f-constants C b) = constants C (b-a) := by rw [map_sub];ring
  have k := L.triangle (shift_nonzero h a) (shift_nonzero h b)
    (by rw [e];exact (map_ne_zero_iff _ (constants C).injective).mpr nn)
  rw [e,show L.o (constants C (b-a)) = 0 from scalar_value p _ nn] at k
  exact (not_lt.mpr k) (lt_min u v)

theorem every_fibre {f : K} (h : ∀ c, constants C c ≠ f) (a : ℂ) :
    ∃ p : ClosedPt C, 0 < principalOnCurve C (f-constants C a) p :=
  zero_of_nonconstant _ (shift_moving h a)
end Geometry017.Direct
end
end
