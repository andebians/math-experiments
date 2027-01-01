import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Dedekind domains of finite type over `ℂ` are smooth curves

Let `A` be a Dedekind domain of finite type over `ℂ` that is not a field. We prove that
`Spec A → Spec ℂ` is smooth of relative dimension one. The argument is local at a maximal
ideal `m` of `A`.

1. Since `m ≠ 0`, the powers of `m` are distinct, so there is `π ∈ m` with `π ∉ m²`. There is no
   ideal strictly between `m²` and `m`, hence `(π) + m² = m`, and Nakayama's lemma shows that `π`
   generates the maximal ideal of `A_m` (`maximalIdeal_le_span`).
2. The map `ℂ[X] → A`, `X ↦ π`, is injective. Its kernel is a prime ideal contained in the preimage
   of `m`. If the kernel were not zero, it would be maximal and so equal to this preimage, which
   contains `X`. Then `π = 0`, which contradicts `π ∉ m²` (`coordinate_injective`). So `A` is
   torsion free, and therefore flat, over the principal ideal domain `ℂ[X]`.
3. The map is unramified at `m`: the image of `X` generates the maximal ideal of `A_m`, and by the
   Nullstellensatz the residue field of `m` is finite over `ℂ`, so that the extension of residue
   fields is algebraic in characteristic zero and thus separable (`unramifiedAt`).
4. The unramified locus is open, so `ℂ[X] → A_f` is unramified for some `f ∉ m`. This map is also
   flat and of finite presentation. Hence it is étale, that is, standard smooth of relative
   dimension zero. Its composition with `ℂ → ℂ[X]` is standard smooth of relative dimension one
   (`exists_standardSmooth_of_coordinate`).

No maximal ideal contains all these elements `f`, so they generate the unit ideal and the open sets
`Spec A_f` cover `Spec A`. The steps 1 to 4 need only that `ℂ` is a field of characteristic zero and
are stated in this generality.
-/

set_option autoImplicit false
noncomputable section

namespace DistanceCurves.DedekindSmooth
open Polynomial IsLocalRing

/-- An element of a maximal ideal `m` of a Dedekind domain that does not lie in `m²` generates the
maximal ideal of the localization at `m`. -/
lemma maximalIdeal_le_span {A : Type*} [CommRing A] [IsDedekindDomain A]
    (m : Ideal A) [m.IsMaximal] (ne : m ≠ ⊥) {π : A} (mem : π ∈ m) (notMem : π ∉ m ^ 2) :
    maximalIdeal (Localization.AtPrime m) ≤
      Ideal.span {algebraMap A (Localization.AtPrime m) π} := by
  -- There is no ideal strictly between `m ^ 2` and `m`.
  have sup : Ideal.span {π} ⊔ m ^ 2 = m := by
    have lt : m ^ (1 + 1) < Ideal.span {π} ⊔ m ^ 2 := by
      refine lt_of_le_of_ne le_sup_right fun e => notMem ?_
      rw [show (2 : ℕ) = 1 + 1 from rfl, e]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self π)
    have le : Ideal.span {π} ⊔ m ^ 2 ≤ m ^ 1 := by
      rw [pow_one]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr mem) (Ideal.pow_le_self two_ne_zero)
    simpa using Ideal.eq_prime_pow_of_succ_lt_of_le ne lt le
  -- Localize this equation and apply Nakayama's lemma.
  have eq := congrArg (Ideal.map (algebraMap A (Localization.AtPrime m))) sup
  rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
    Localization.AtPrime.map_eq_maximalIdeal] at eq
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal (Localization.AtPrime m))
    (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
  rw [smul_eq_mul, ← pow_two, eq]

/-- The polynomial ring `R[X]` is standard smooth of relative dimension one over `R`: its module of
differentials is free with basis `dX`. -/
lemma polynomial_standardSmooth (R : Type*) [CommRing R] [Nontrivial R] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R R[X] := by
  let b : Module.Basis Unit R[X] (Ω[R[X]⁄R]) :=
    .ofRepr ((KaehlerDifferential.polynomialEquiv R).trans (Module.Basis.singleton Unit R[X]).repr)
  have : Algebra.FinitePresentation R R[X] := .equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  have : Algebra.IsStandardSmooth R R[X] := .of_basis_kaehlerDifferential b (by
    rintro _ ⟨i, rfl⟩
    exact ⟨X, by simp [b]⟩)
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, rank_eq_card_basis b]
  simp

/-! ### The coordinate `X ↦ π` at a maximal ideal

The algebra structure of `A` over `k[X]` is given by an element `π = algebraMap k[X] A X`. -/

section Coordinate
variable {k A : Type*} [Field k] [CommRing A] [IsDedekindDomain A] [Algebra k[X] A]
  (m : Ideal A) [m.IsMaximal]

/-- If `π ∈ m` and `π ∉ m²`, then `k[X] → A`, `X ↦ π`, is injective. -/
lemma coordinate_injective (mem : algebraMap k[X] A X ∈ m) (notMem : algebraMap k[X] A X ∉ m ^ 2) :
    Function.Injective (algebraMap k[X] A) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra ne
  -- A kernel different from zero is maximal, hence it is the preimage of `m` and contains `X`.
  have isPrime : (RingHom.ker (algebraMap k[X] A)).IsPrime := RingHom.ker_isPrime _
  have eq : RingHom.ker (algebraMap k[X] A) = m.comap (algebraMap k[X] A) :=
    (isPrime.isMaximal ne).eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.comap_mono bot_le)
  have zero : (X : k[X]) ∈ RingHom.ker (algebraMap k[X] A) := eq ▸ mem
  exact notMem (by rw [RingHom.mem_ker.mp zero]; exact zero_mem _)

variable [CharZero k] [Algebra k A] [Algebra.FiniteType k A] [IsScalarTower k k[X] A]

/-- If `π ∈ m` and `π ∉ m²`, then `k[X] → A`, `X ↦ π`, is unramified at `m`. -/
lemma unramifiedAt (ne : m ≠ ⊥) (mem : algebraMap k[X] A X ∈ m)
    (notMem : algebraMap k[X] A X ∉ m ^ 2) : Algebra.IsUnramifiedAt k[X] m := by
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  let p := m.under k[X]
  have : m.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p m
  refine (Algebra.isUnramifiedAt_iff_map_eq k[X] p m).mpr ⟨?_, le_antisymm ?_ ?_⟩
  · -- The residue field of `m` is finite over `k`, and the characteristic is zero.
    have : Algebra.FiniteType k m.ResidueField := .trans (S := A) inferInstance inferInstance
    have : Module.Finite k m.ResidueField :=
      finite_of_finite_type_of_isJacobsonRing k m.ResidueField
    have : Algebra.IsAlgebraic p.ResidueField m.ResidueField :=
      Algebra.IsAlgebraic.tower_top (K := k) p.ResidueField
    have : CharZero p.ResidueField :=
      charZero_of_injective_algebraMap (algebraMap k p.ResidueField).injective
    infer_instance
  · refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply k[X] A (Localization.AtPrime m)]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).mpr hx
  · -- The maximal ideal of `A_m` is generated by the image of `X`.
    refine (maximalIdeal_le_span m ne mem notMem).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [← IsScalarTower.algebraMap_apply k[X] A (Localization.AtPrime m)]
    exact Ideal.mem_map_of_mem _ mem

/-- If `π ∈ m` and `π ∉ m²`, then `k[X] → A`, `X ↦ π`, is étale near `m`, and therefore `A` is
standard smooth of relative dimension one over `k` near `m`. -/
lemma exists_standardSmooth_of_coordinate (ne : m ≠ ⊥) (mem : algebraMap k[X] A X ∈ m)
    (notMem : algebraMap k[X] A X ∉ m ^ 2) :
    ∃ f ∉ m, Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away f) := by
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  have := unramifiedAt m ne mem notMem
  obtain ⟨f, hf, _⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := k[X]) m
  refine ⟨f, hf, ?_⟩
  -- `A` is torsion free and hence flat over `k[X]`; so is its localization.
  have : FaithfulSMul k[X] A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (coordinate_injective m mem notMem)
  have : Module.Flat k[X] A := inferInstance
  have : Module.Flat k[X] (Localization.Away f) := inferInstance
  have : Algebra.FinitePresentation k[X] (Localization.Away f) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have etale : Algebra.Etale k[X] (Localization.Away f) := .of_formallyUnramified_of_flat
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp etale
  have := polynomial_standardSmooth k
  exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k k[X] (Localization.Away f)

end Coordinate

/-- Let `A` be a Dedekind domain of finite type over a field `k` of characteristic zero, and not a
field. Every maximal ideal `m` of `A` has a basic open neighbourhood `Spec A_f` that is standard
smooth of relative dimension one over `k`. -/
lemma exists_standardSmooth {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDedekindDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (nf : ¬ IsField A) (m : Ideal A) [m.IsMaximal] :
    ∃ f ∉ m, Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away f) := by
  have ne : m ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance nf
  obtain ⟨π, mem, notMem⟩ :=
    Ideal.exists_mem_pow_notMem_pow_succ m ne (Ideal.IsPrime.ne_top inferInstance) 1
  rw [pow_one] at mem
  let _ : Algebra k[X] A := (aeval (R := k) π).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun c => (aeval_C π c).symm
  have coordinate : algebraMap k[X] A X = π := aeval_X π
  exact exists_standardSmooth_of_coordinate m ne (coordinate.symm ▸ mem) (coordinate.symm ▸ notMem)

end DistanceCurves.DedekindSmooth

open AlgebraicGeometry CategoryTheory

namespace DistanceCurves

/-- If `A` is a Dedekind domain of finite type over `ℂ` and not a field, then `Spec A → Spec ℂ` is
smooth of relative dimension one. -/
theorem smooth_of_dedekind (A : Type) [CommRing A] [IsDedekindDomain A]
    (φ : ℂ →+* A) (ft : φ.FiniteType) (nf : ¬ IsField A) :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom φ)) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1),
    RingHom.locally_iff_span_eq_top]
  algebraize [φ]
  -- Otherwise a maximal ideal `m` contains every `f` for which `A_f` is standard smooth.
  by_contra h
  obtain ⟨m, _, le⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨f, hf, smooth⟩ := DedekindSmooth.exists_standardSmooth (k := ℂ) nf m
  refine hf (le (Ideal.subset_span ?_))
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr smooth

end DistanceCurves
