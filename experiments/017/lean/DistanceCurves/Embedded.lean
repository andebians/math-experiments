import DistanceCurves.Definitions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-!
# Irreducible curves in affine space and their function fields

An irreducible curve `Z ⊆ ℂⁿ` is given by a prime ideal `Z.ideal` whose coordinate ring
`A = ℂ[X₁, …, Xₙ] / Z.ideal` has Krull dimension one. This file translates between `Z` and its
function field, the field of fractions of `A`, with the coordinate functions `Z.coord i`, the
classes of the variables.

* The coordinate functions generate the function field over `ℂ` (`closure_coord`), because every
  element of `A` is a polynomial in them.
* The Krull dimension of an affine domain is the transcendence degree of its field of fractions
  (`Embedded.exists_dim_eq_trdeg`). By Noether normalization the domain is integral over a
  polynomial ring in `s` variables. An injective integral extension preserves the transcendence
  degree, and it preserves the Krull dimension: chains of primes stay strict under contraction,
  and they lift by going up. Both numbers are therefore equal to `s`.
* So the function field of a curve has transcendence degree one. Hence the coordinate functions
  are not all constant (`exists_coord_ne`). A nonconstant one is transcendental, since `ℂ` is
  algebraically closed, and the function field is finite over the field that it generates
  (`exists_transcendental`).
* By the Nullstellensatz a polynomial relation holds between the coordinate functions if and only
  if it holds at every point of `Z` (`aeval_coord_eq_zero_iff`), and the points determine `Z`
  (`points_injective`).
* Conversely, let `r₁, …, rₙ` be elements of a field of transcendence degree at most one, not all
  of them algebraic over `ℂ`. The polynomials that vanish at `r` form a prime ideal, and the
  function field of its coordinate ring embeds into the given field. Its transcendence degree is
  one, so the ideal defines a curve, whose coordinate functions are the `rᵢ`
  (`exists_of_generators`).
-/

set_option autoImplicit false
noncomputable section

namespace DistanceCurves

/-! ## Krull dimension and transcendence degree -/

namespace Embedded

/-- An injective integral extension does not change the Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · -- contraction of primes is strictly monotone
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro p q h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) h
  · -- every chain of primes of `R` lifts to a chain of the same length, by going up
    refine iSup_le fun l => ?_
    obtain ⟨⟨P, hP, hl⟩⟩ := (inferInstance : Nonempty ((RelSeries.head l).asIdeal.primesOver S))
    obtain ⟨L, len, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← len]
    exact Order.LTSeries.length_le_krullDim L

/-- The Krull dimension of an affine domain `A` over a field is a natural number, and it is the
transcendence degree of the field of fractions `F` of `A`. -/
theorem exists_dim_eq_trdeg (k : Type) [Field k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (F : Type) [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    [IsScalarTower k A F] :
    ∃ s : ℕ, ringKrullDim A = s ∧ Algebra.trdeg k F = s := by
  -- Noether normalization: `A` is integral over the polynomial ring in `s` variables
  obtain ⟨s, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨int⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine ⟨s, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin s) k)]
    simp
  · -- the transcendence degree is additive, and both upper steps of the tower are algebraic
    have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
    rw [← trdeg_add_eq k A (A := F), trdeg_eq_zero (R := A), add_zero,
      ← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := A),
      trdeg_eq_zero (R := MvPolynomial (Fin s) k), add_zero]
    simp

/-- An element of an extension field of `ℂ` that is algebraic over `ℂ` is a constant. -/
theorem exists_constant {K : Type} [Field K] [Algebra ℂ K] {x : K} (hx : IsAlgebraic ℂ x) :
    ∃ c : ℂ, x = algebraMap ℂ K c := by
  have := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin ℂ {x})
  have m := IntermediateField.mem_adjoin_simple_self ℂ x
  rw [h, IntermediateField.mem_bot] at m
  obtain ⟨c, hc⟩ := m
  exact ⟨c, hc.symm⟩

end Embedded

/-! ## The coordinate functions -/

namespace AffineCurve
variable {n : ℕ} (Z : AffineCurve n)

/-- The coordinate functions on the curve, as rational functions. -/
def coord (i : Fin n) : Z.FunctionField :=
  algebraMap (MvPolynomial (Fin n) ℂ ⧸ Z.ideal) Z.FunctionField
    (Ideal.Quotient.mk Z.ideal (MvPolynomial.X i))

end AffineCurve

namespace Embedded
variable {n : ℕ} (Z : AffineCurve n)

/-- The value of a polynomial at the coordinate functions is its class modulo the ideal of the
curve. -/
theorem aeval_coord (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval Z.coord f =
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ Z.ideal) Z.FunctionField
        (Ideal.Quotient.mk Z.ideal f) := by
  have h : MvPolynomial.aeval Z.coord =
      (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ Z.ideal) Z.FunctionField).comp
        (Ideal.Quotient.mkₐ ℂ Z.ideal) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [AffineCurve.coord]
  rw [h]
  rfl

/-- The ideal of the curve consists of all polynomial relations between the coordinate
functions. -/
theorem aeval_coord_eq_zero (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval Z.coord f = 0 ↔ f ∈ Z.ideal := by
  rw [aeval_coord, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

/-- The Nullstellensatz: the ideal of the curve consists of all polynomials that vanish at its
points. -/
theorem vanishingIdeal_points : MvPolynomial.vanishingIdeal ℂ Z.points = Z.ideal :=
  MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Z.ideal

/-- The function field of a curve has transcendence degree one. -/
theorem trdeg_functionField : Algebra.trdeg ℂ Z.FunctionField = 1 := by
  obtain ⟨s, dim, tr⟩ := exists_dim_eq_trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ Z.ideal) Z.FunctionField
  rw [Z.dim_eq_one] at dim
  have one : s = 1 := by exact_mod_cast dim.symm
  rw [tr, one, Nat.cast_one]

end Embedded

/-! ## The main statements -/

namespace AffineCurve
variable {n : ℕ} (Z : AffineCurve n)

/-- The function field of a curve is generated by the constants and the coordinate functions. -/
theorem closure_coord :
    Subfield.closure (Set.range (algebraMap ℂ Z.FunctionField) ∪ Set.range Z.coord) = ⊤ := by
  set E := Subfield.closure (Set.range (algebraMap ℂ Z.FunctionField) ∪ Set.range Z.coord)
  -- `E` contains every polynomial in the coordinate functions
  have poly (f : MvPolynomial (Fin n) ℂ) : MvPolynomial.aeval Z.coord f ∈ E := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
    | add f g hf hg =>
      rw [map_add]
      exact E.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact E.mul_mem hf (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  -- and every rational function is a quotient of two of them
  refine top_unique fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin n) ℂ ⧸ Z.ideal) x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← Embedded.aeval_coord, ← Embedded.aeval_coord]
  exact E.div_mem (poly f) (poly g)

/-- Some coordinate function of a curve is not constant. Otherwise the function field would be
`ℂ`, of transcendence degree zero. -/
theorem exists_coord_ne : ∃ i, ∀ c : ℂ, Z.coord i ≠ algebraMap ℂ Z.FunctionField c := by
  by_contra! h
  have le : Subfield.closure (Set.range (algebraMap ℂ Z.FunctionField) ∪ Set.range Z.coord) ≤
      (algebraMap ℂ Z.FunctionField).fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨c, rfl⟩
    · obtain ⟨c, hc⟩ := h i
      exact ⟨c, hc.symm⟩
  rw [closure_coord] at le
  have : Algebra.IsAlgebraic ℂ Z.FunctionField := ⟨fun x => by
    obtain ⟨c, rfl⟩ := le (Subfield.mem_top x)
    exact isAlgebraic_algebraMap c⟩
  have tr := Embedded.trdeg_functionField Z
  rw [trdeg_eq_zero] at tr
  exact zero_ne_one tr

/-- The function field of a curve is a finite extension of a rational function field `ℂ(t)`.
Any nonconstant coordinate function can be taken for `t`. -/
theorem exists_transcendental : ∃ t : Z.FunctionField, Transcendental ℂ t ∧
    Module.Finite (IntermediateField.adjoin ℂ {t}) Z.FunctionField := by
  obtain ⟨i, hi⟩ := Z.exists_coord_ne
  have ht : Transcendental ℂ (Z.coord i) := fun h => by
    obtain ⟨c, hc⟩ := Embedded.exists_constant h
    exact hi c hc
  refine ⟨Z.coord i, ht, ?_⟩
  -- a transcendental element is a transcendence basis, as the transcendence degree is one
  have basis : IsTranscendenceBasis ℂ (fun _ : Unit => Z.coord i) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [Embedded.trdeg_functionField, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one])
  have alg := basis.isAlgebraic_field
  rw [Set.range_const] at alg
  -- a finitely generated algebraic extension is finite
  have : Algebra.EssFiniteType (IntermediateField.adjoin ℂ {Z.coord i}) Z.FunctionField :=
    Algebra.EssFiniteType.of_comp ℂ _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- A polynomial relation holds between the coordinate functions if and only if it holds at every
point of the curve. This is the Nullstellensatz for the prime ideal of the curve. -/
theorem aeval_coord_eq_zero_iff (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval Z.coord f = 0 ↔ ∀ r ∈ Z.points, MvPolynomial.eval r f = 0 := by
  rw [Embedded.aeval_coord_eq_zero, ← Embedded.vanishingIdeal_points Z]
  exact Iff.rfl

/-- An irreducible curve is determined by the set of its points. -/
theorem points_injective : Function.Injective (points : AffineCurve n → Set (Fin n → ℂ)) := by
  intro Z W h
  have e : Z.ideal = W.ideal := by
    rw [← Embedded.vanishingIdeal_points Z, h, Embedded.vanishingIdeal_points W]
  cases Z
  cases W
  cases e
  rfl

/-- A family of elements of a field of transcendence degree one, not all constant, is the
family of coordinate functions of an irreducible curve. -/
theorem exists_of_generators {K : Type} [Field K] [Algebra ℂ K] (r : Fin n → K)
    (tr : Algebra.trdeg ℂ K ≤ 1) (nc : ∃ i, Transcendental ℂ (r i)) :
    ∃ Z : AffineCurve n, (∀ f : MvPolynomial (Fin n) ℂ, f ∈ Z.ideal ↔ MvPolynomial.aeval r f = 0) ∧
      ∃ e : Z.FunctionField →ₐ[ℂ] K, ∀ i, e (Z.coord i) = r i := by
  -- the ideal `I` of all relations between the `r i` is prime
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K := MvPolynomial.aeval r
  let I : Ideal (MvPolynomial (Fin n) ℂ) := RingHom.ker φ
  have hI : I.IsPrime := RingHom.ker_isPrime φ
  -- its coordinate ring, and hence the field of fractions of this ring, embeds into `K`
  let g : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] K := Ideal.kerLiftAlg φ
  have hg : Function.Injective g := Ideal.kerLiftAlg_injective φ
  let e : FractionRing (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] K := IsFractionRing.liftAlgHom hg
  have he (f : MvPolynomial (Fin n) ℂ) : e (algebraMap _ _ (Ideal.Quotient.mk I f)) = φ f := by
    change IsFractionRing.lift hg _ = _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  -- its dimension `s` is the transcendence degree of this subfield of `K`
  obtain ⟨s, dim, trs⟩ := Embedded.exists_dim_eq_trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ I)
    (FractionRing (MvPolynomial (Fin n) ℂ ⧸ I))
  have le : s ≤ 1 := by
    have h := (trdeg_le_of_injective e e.injective).trans tr
    rw [trs] at h
    exact_mod_cast h
  -- which is not zero, because some `r i` is transcendental
  have pos : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := nc
    rw [Nat.cast_zero, trdeg_eq_zero_iff] at trs
    have h := (trs.isAlgebraic (algebraMap _ _ (Ideal.Quotient.mk I (MvPolynomial.X i)))).algHom e
    rw [he, MvPolynomial.aeval_X] at h
    exact hi h
  have one : s = 1 := by omega
  refine ⟨⟨I, hI, by rw [dim, one, Nat.cast_one]⟩, fun f => Iff.rfl, e, fun i => ?_⟩
  exact (he _).trans (MvPolynomial.aeval_X r i)

end AffineCurve
end DistanceCurves
