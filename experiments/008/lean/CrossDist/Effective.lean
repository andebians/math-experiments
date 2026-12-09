/-
Reduction steps for the effective statement (Section 10 of the note).

Two further announced statements are imported, unmodified, from the pinned mirror (see
`lakefile.toml`): `BombieriLangHypersurface.Statement` and `MordellPlaneCurves.Statement`.
Nothing in this file uses the declarations `BombieriLangHypersurface.statement` and
`MordellPlaneCurves.statement` (which are `sorry` upstream): the announced statements only
occur as hypotheses `h`.  Since revision 3 the hypothesis of `general_over_rational` and of the
two theorems derived from it is the component `GeneralOver` (with the function
`g ↦ ack 19 (g + 6)`) that the proof uses, and no longer the whole conjunction
`BombieriLangHypersurface.Statement`; `generalOver_of_statement` records that it is a component
of the announced statement.

Contents:
* `bounded_finite`: for fixed `n` and `b` there are only finitely many non-zero polynomials
  that are `Bounded b` in the sense of the announced file;
* `sievePoly`, `sievePoly_ne_zero`, `sievePoly_vanishes`, `sievePoly_vanishes_iff`: their
  product is a non-zero polynomial, and it vanishes at a tuple of elements of a field exactly
  if the tuple is `Exceptional b`;
* `general_over_rational`: the statement (GO) of Section 10.1 of the note follows from the
  component `GeneralOver` of the announced statement, read at the base field `ℚ` and at
  rational points (`one_le_of_algOfSize` and `algOfSize_zero` deal with the primitive element
  `0` of `ℚ`); `general_over_rational_int`: the same for coprime integer coordinates, with the
  height written out; `rational_point_alternative`: the same with the product in the first
  alternative;
* `mordell_rational`: the announced statement `MordellPlaneCurves.Statement`, read at `ℚ`;
  `mordell_rational_explicit`: the same with the heights written out;
* `pointHeight_smul`, `pointHeight_of_coprime`, `height_rat`: the heights that occur in these
  theorems are Mathlib's; three Mathlib lemmas are restated, which give the formulas for them
  that are used in Section 10.1 of the note.

In `general_over_rational` and `mordell_rational` the hypotheses of the announced statements on
the variety and on the polynomial (among them `IsGeneralType` and `HasLargeHeight`) remain
hypotheses.  They are not verified here for the varieties and curves of the note.

Origin.  The declarations `bounded_finite`, `sievePoly`, `sievePoly_ne_zero` and
`sievePoly_vanishes` are adapted, with nearly the same proofs, from the declarations
`finite_box`, `sieve`, `sieve_ne` and `catches` of a file of the earlier session whose output
was the starting point of this experiment (see the provenance page).  The theorem
`rational_point_alternative` is the case `k = F = ℚ` of the theorem `canonical_exception` of
that file, stated as an alternative, with the height bound of this case made explicit and
without the size condition for the primitive element.  The remaining declarations have no
counterpart there.  `one_le_of_algOfSize`, `algOfSize_zero`, `sievePoly_vanishes_iff`, the
statement of `general_over_rational` and the two forms with the heights written out were
proposed by a referee instance (see the audit) and are included with small changes.
-/
import Statements.BombieriLangHypersurface
import Statements.MordellPlaneCurves

set_option autoImplicit false

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm
open BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting

namespace CrossDist

/-- For fixed `n` and `b` there are only finitely many non-zero polynomials in `n` variables
with integer coefficients of total degree at most `b` whose coefficients have absolute values
summing to at most `2 ^ b`. -/
theorem bounded_finite (n b : ℕ) :
    {p : MvPolynomial (Fin n) ℤ | p ≠ 0 ∧ Bounded b p}.Finite := by
  classical
  -- exponent vectors with all entries at most `b`
  let E : Set (Fin n →₀ ℕ) := {m | ∀ i, m i ≤ b}
  have hE : E.Finite := by
    refine Set.Finite.of_injOn (f := fun m : Fin n →₀ ℕ => (m : Fin n → ℕ))
      (t := {v : Fin n → ℕ | ∀ i, v i ∈ Set.Icc 0 b}) ?_ ?_ ?_
    · exact fun m hm i => ⟨Nat.zero_le _, hm i⟩
    · exact fun _ _ _ _ h => DFunLike.coe_injective h
    · exact Set.Finite.pi' fun _ => Set.finite_Icc _ _
  have := hE.fintype
  have hsupp : ∀ p : MvPolynomial (Fin n) ℤ, Bounded b p → ∀ m ∈ p.support, m ∈ E := by
    intro p hp m hm i
    exact (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree p i).trans hp.1)
  have hcoeff : ∀ p : MvPolynomial (Fin n) ℤ, Bounded b p → ∀ m, (p.coeff m).natAbs ≤ 2 ^ b := by
    intro p hp m
    by_cases hm : m ∈ p.support
    · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs)
        (fun _ _ => Nat.zero_le _) hm).trans hp.2
    · simp [notMem_support_iff.mp hm]
  refine Set.Finite.of_injOn (f := fun p : MvPolynomial (Fin n) ℤ => fun m : E => p.coeff m.val)
    (t := {v : E → ℤ | ∀ m, v m ∈ Set.Icc (-(2 ^ b : ℤ)) (2 ^ b)}) ?_ ?_ ?_
  · intro p hp m
    have h := hcoeff p hp.2 m.val
    have h' : ((p.coeff m.val).natAbs : ℤ) ≤ 2 ^ b := by exact_mod_cast h
    have habs : |p.coeff m.val| ≤ 2 ^ b := by rwa [Int.abs_eq_natAbs]
    exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · intro p hp q hq hpq
    ext m
    by_cases hm : m ∈ E
    · exact congrFun hpq ⟨m, hm⟩
    · rw [notMem_support_iff.mp (mt (hsupp p hp.2 m) hm),
        notMem_support_iff.mp (mt (hsupp q hq.2 m) hm)]
  · exact Set.Finite.pi' fun _ => Set.finite_Icc _ _

/-- The product of all non-zero polynomials in `n` variables that are `Bounded b`. -/
noncomputable def sievePoly (n b : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ p ∈ (bounded_finite n b).toFinset, p

theorem sievePoly_ne_zero (n b : ℕ) : sievePoly n b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => ((bounded_finite n b).mem_toFinset.mp hp).1

/-- The product vanishes at every tuple that is `Exceptional b`. -/
theorem sievePoly_vanishes {F : Type} [Field F] {n b : ℕ} {t : Fin n → F}
    (h : Exceptional b t) : aeval t (sievePoly n b) = 0 := by
  obtain ⟨p, hp0, hpb, hpt⟩ := h
  unfold sievePoly
  rw [map_prod]
  exact Finset.prod_eq_zero ((bounded_finite n b).mem_toFinset.mpr ⟨hp0, hpb⟩) hpt

/-- The product vanishes at a tuple of elements of a field exactly if the tuple is
`Exceptional b`, that is, if some non-zero polynomial that is `Bounded b` vanishes at it. -/
theorem sievePoly_vanishes_iff {F : Type} [Field F] {n b : ℕ} {t : Fin n → F} :
    aeval t (sievePoly n b) = 0 ↔ Exceptional b t := by
  refine ⟨fun h => ?_, sievePoly_vanishes⟩
  unfold sievePoly at h
  rw [map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨p, hp, hpt⟩ := h
  have hp' := (bounded_finite n b).mem_toFinset.mp hp
  exact ⟨p, hp'.1, hp'.2, hpt⟩

/-- A size condition `AlgOfSize g y x` in a field of characteristic zero forces `1 ≤ g`: a
non-zero constant polynomial has no zero. -/
theorem one_le_of_algOfSize {τ K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize g y x) : 1 ≤ g := by
  obtain ⟨H, hH0, ⟨hdeg, -⟩, hHt⟩ := h
  by_contra hg
  have hg0 : g = 0 := by omega
  subst hg0
  have hC : H = C (H.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)
  rw [hC, aeval_C] at hHt
  have h1 : ((H.coeff 0 : ℤ) : K) = 0 := by simpa using hHt
  have h2 : H.coeff 0 = 0 := by exact_mod_cast h1
  exact hH0 (by rw [hC, h2, C_0])

/-- For `g ≥ 1` the element `0` satisfies the size condition, with the polynomial `X none`. -/
theorem algOfSize_zero {τ K : Type} [Field K] {g : ℕ} (hg : 1 ≤ g) (y : τ → K) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by simpa using hg, ?_⟩, by simp⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

/-- The statement (GO) of Section 10.1 of the note follows from the announced statement
`BombieriLangHypersurface.Statement`, namely from its component `GeneralOver`, read at the base
field `ℚ` (with the primitive element `0`) and at the rational points of a projective variety
`V` over `ℚ`.

Suppose that the functions `X (T l) / X b` on `V` are algebraically independent, that every
coordinate function `X i / X b` is algebraic over them of size at most `g`, that `V.M ≤ g`, and
that the function field of `V` is of general type in the sense of the announced file (with the
algebra structure over `ℚ` that the announced statement uses).  Then for every rational point
`x` of `V` with `x b ≠ 0`, either some non-zero polynomial that is `Bounded (ack 19 (g + 6))`
vanishes at the point with the coordinates `x (T l) / x b`, or the logarithmic height of `x` is
at most `ack 19 (g + 7)`.

The announced statement also asks for the size condition for the primitive element; for the
primitive element `0` it holds by `algOfSize_zero`. -/
theorem general_over_rational (h : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) (g : ℕ)
    (V : ProjVariety ℚ) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ)
    (T : Fin n → Fin (V.M + 1)) (hg : V.M ≤ g)
    (hi : AlgebraicIndependent ℚ fun l => indeterminateValues V 0 hb (some (T l)))
    (hs : ∀ i : Fin (V.M + 1), AlgOfSize g (fun l => indeterminateValues V 0 hb (some (T l)))
      (indeterminateValues V 0 hb (some i)))
    (ht : @IsGeneralType ℚ V.functionField _ _ V.functionField.algebra' n)
    (x : Fin (V.M + 1) → ℚ) (hx : V.IsPoint x) (hx₀ : x b ≠ 0) :
    (∃ F : MvPolynomial (Fin n) ℤ, F ≠ 0 ∧ Bounded (ack 19 (g + 6)) F ∧
        aeval (fun l => x (T l) / x b) F = 0) ∨
      Height.logHeight x ≤ (ack 19 (g + 7) : ℝ) := by
  have hθ : IntermediateField.adjoin ℚ ({0} : Set ℚ) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    simpa using (IntermediateField.adjoin ℚ ({0} : Set ℚ)).algebraMap_mem y
  have hs' : ∀ o, AlgOfSize g (fun l => indeterminateValues V 0 hb (some (T l)))
      (indeterminateValues V 0 hb o) := by
    intro o
    cases o with
    | some i => exact hs i
    | none =>
      have h0 : indeterminateValues V 0 hb none = 0 := by simp [indeterminateValues]
      rw [h0]
      exact algOfSize_zero (one_le_of_algOfSize (hs b)) _
  rcases h g ℚ 0 V b hb n T hθ hg hi hs' ht ℚ x hx with hz | he | hl
  · exact absurd hz hx₀
  · exact Or.inl he
  · refine Or.inr ?_
    have h1 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    have h2 : NumberField.discr ℚ = 1 := Rat.numberField_discr
    simpa [h1, h2, Nat.add_assoc] using hl

/-- `general_over_rational` for a point with coprime integer coordinates `z`, with the height
written out: it is the logarithm of the largest absolute value of a coordinate. -/
theorem general_over_rational_int (h : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) (g : ℕ)
    (V : ProjVariety ℚ) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ)
    (T : Fin n → Fin (V.M + 1)) (hg : V.M ≤ g)
    (hi : AlgebraicIndependent ℚ fun l => indeterminateValues V 0 hb (some (T l)))
    (hs : ∀ i : Fin (V.M + 1), AlgOfSize g (fun l => indeterminateValues V 0 hb (some (T l)))
      (indeterminateValues V 0 hb (some i)))
    (ht : @IsGeneralType ℚ V.functionField _ _ V.functionField.algebra' n)
    (z : Fin (V.M + 1) → ℤ) (hz : Finset.univ.gcd z = 1)
    (hx : V.IsPoint fun i => (z i : ℚ)) (hx₀ : z b ≠ 0) :
    (∃ F : MvPolynomial (Fin n) ℤ, F ≠ 0 ∧ Bounded (ack 19 (g + 6)) F ∧
        aeval (fun l => (z (T l) : ℚ) / z b) F = 0) ∨
      Real.log ↑(⨆ i, |z i|) ≤ (ack 19 (g + 7) : ℝ) := by
  have key := general_over_rational h g V b hb n T hg hi hs ht (fun i => (z i : ℚ)) hx
    (by exact_mod_cast hx₀)
  rwa [show Height.logHeight (fun i => (z i : ℚ)) = Real.log ↑(⨆ i, |z i|) from
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hz] at key

/-- `general_over_rational` with the product of all non-zero polynomials that are
`Bounded (ack 19 (g + 6))` in the first alternative. -/
theorem rational_point_alternative (h : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) (g : ℕ)
    (V : ProjVariety ℚ) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ)
    (T : Fin n → Fin (V.M + 1)) (hg : V.M ≤ g)
    (hi : AlgebraicIndependent ℚ fun l => indeterminateValues V 0 hb (some (T l)))
    (hs : ∀ i : Fin (V.M + 1), AlgOfSize g (fun l => indeterminateValues V 0 hb (some (T l)))
      (indeterminateValues V 0 hb (some i)))
    (ht : @IsGeneralType ℚ V.functionField _ _ V.functionField.algebra' n)
    (x : Fin (V.M + 1) → ℚ) (hx : V.IsPoint x) (hx₀ : x b ≠ 0) :
    aeval (fun l => x (T l) / x b) (sievePoly n (ack 19 (g + 6))) = 0 ∨
      Height.logHeight x ≤ (ack 19 (g + 7) : ℝ) := by
  rcases general_over_rational h g V b hb n T hg hi hs ht x hx hx₀ with he | hl
  · exact Or.inl (sievePoly_vanishes he)
  · exact Or.inr hl

/-- `GeneralOver`, with the function `g ↦ ack 19 (g + 6)`, is a component of the announced
statement `BombieriLangHypersurface.Statement`. -/
theorem generalOver_of_statement (hS : BombieriLangHypersurface.Statement) :
    BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6) :=
  hS.2.1.1

open MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic  in
/-- The announced statement `MordellPlaneCurves.Statement`, read at the field `ℚ`: if
`G ∈ ℚ[X, Y]` has total degree at most `δ`, coefficients of logarithmic height at most `η`, and
satisfies the hypothesis `HasLargeHeight` of the announced file (over the algebraic numbers it
is irreducible and defines a curve of genus at least two, in the sense of that file), then
every rational zero `(x, y)` of `G` satisfies
`max (h x) (h y) ≤ (15 δ) ^ (2 * 10 ^ 9) * (1 + η) + (15 δ) ^ (4 * 10 ^ 16)`. -/
theorem mordell_rational (h : MordellPlaneCurves.Statement) (δ : ℕ)
    (i : ℚ →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) ℚ) (η : ℝ)
    (hδ : G.totalDegree ≤ δ) (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G))
    (hη : ∀ m, Height.logHeight₁ (G.coeff m) ≤ η) (x y : ℚ)
    (hxy : MvPolynomial.eval ![x, y] G = 0) :
    max (Height.logHeight₁ x) (Height.logHeight₁ y) ≤
      (15 * (δ : ℝ)) ^ (2 * 10 ^ 9) * (1 + η) + (15 * (δ : ℝ)) ^ (4 * 10 ^ 16) := by
  have h1 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have h2 : NumberField.discr ℚ = 1 := Rat.numberField_discr
  have hη' : ∀ m, absoluteLogHeight (G.coeff m) ≤ η := by
    intro m
    simpa [absoluteLogHeight, h1] using hη m
  have key := h δ ℚ i G η hδ hG hη' x y hxy
  simpa [absoluteLogHeight, h1, h2] using key

open MordellPlaneCurves.AbcStatement MordellPlaneCurves.Arithmetic in
/-- `mordell_rational` with the heights written out: the height of a rational number is the
logarithm of the larger of the absolute value of its numerator and its denominator. -/
theorem mordell_rational_explicit (h : MordellPlaneCurves.Statement) (δ : ℕ)
    (i : ℚ →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) ℚ) (η : ℝ)
    (hδ : G.totalDegree ≤ δ) (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G))
    (hη : ∀ m, Real.log ↑(max (G.coeff m).num.natAbs (G.coeff m).den) ≤ η) (x y : ℚ)
    (hxy : MvPolynomial.eval ![x, y] G = 0) :
    max (Real.log ↑(max x.num.natAbs x.den)) (Real.log ↑(max y.num.natAbs y.den)) ≤
      (15 * (δ : ℝ)) ^ (2 * 10 ^ 9) * (1 + η) + (15 * (δ : ℝ)) ^ (4 * 10 ^ 16) := by
  have key := mordell_rational h δ i G η hδ hG
    (fun m => by rw [Rat.logHeight₁_eq_log_max]; exact hη m) x y hxy
  rwa [Rat.logHeight₁_eq_log_max, Rat.logHeight₁_eq_log_max] at key

/-! ### The heights

The heights in the theorems above are Mathlib's.  The following three statements are Mathlib
lemmas.  They are restated here so that the formulas for the heights that are used in
Section 10.1 of the note are part of the checked package. -/

/-- The logarithmic height of a point does not change when all coordinates are multiplied by
the same non-zero rational number. -/
theorem pointHeight_smul {ι : Type} [Finite ι] (x : ι → ℚ) {c : ℚ} (hc : c ≠ 0) :
    Height.logHeight (c • x) = Height.logHeight x :=
  Height.logHeight_smul_eq_logHeight x hc

/-- For coprime integer coordinates the logarithmic height of a point is the logarithm of the
largest absolute value of a coordinate. -/
theorem pointHeight_of_coprime {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → ℤ)
    (hz : Finset.univ.gcd z = 1) :
    Height.logHeight (fun i => (z i : ℚ)) = Real.log ↑(⨆ i, |z i|) :=
  Rat.logHeight_eq_max_abs_of_gcd_eq_one hz

/-- For a rational number the logarithmic height is the logarithm of the larger of the absolute
value of the numerator and the denominator. -/
theorem height_rat (q : ℚ) :
    Height.logHeight₁ q = Real.log ↑(max q.num.natAbs q.den) :=
  Rat.logHeight₁_eq_log_max q

end CrossDist
