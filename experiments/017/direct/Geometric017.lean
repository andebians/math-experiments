import Dvr017
set_option autoImplicit false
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
set_option autoImplicit false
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
set_option autoImplicit false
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
set_option autoImplicit false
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

def CotangentOne (X : Model) : Prop :=
  ∀ p : ClosedPt X, Module.finrank (ResidueField (X.left.presheaf.stalk p.val))
    (CotangentSpace (X.left.presheaf.stalk p.val)) = 1

theorem dvr_of_cotangent [IsProper C.hom] (h : CotangentOne C) : StalkDVR C := by
  have := noeth_of_proper C
  intro p
  exact IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp (h p)

theorem axis_reduced (h : RemainingGeometry) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_of_geometry (geometric_of_remaining h)
end Geometry017.Direct
