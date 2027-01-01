import DistanceCurves.Embedded
import DistanceCurves.Places
import DistanceCurves.ModelExists
import DistanceCurves.Generic.Converse
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Geometry.Euclidean.Projection

/-!
# Supplements: what the definitions mean

The theorems of this file compare the definitions in `DistanceCurves/Definitions.lean` with the
usual notions. The classification of the curves of genus at most one does not depend on them.

* *Curves.* The point sets of the type `AffineCurve n` are exactly the irreducible Zariski closed
  subsets of `ℂⁿ` of dimension one (`exists_points_eq_iff`).
* *Lines.* The sets `{z : Re (ū z) = g}` with a unit vector `u` are affine subspaces of the
  Euclidean plane (`Supplements.line_points`), they have dimension one
  (`finrank_direction_of_line`), and every one-dimensional affine subspace has this form
  (`exists_line_eq`). The mirror image in such a line is the orthogonal reflection of Mathlib
  (`mirror_line_eq_reflection`).
* *Genus at most one.* A smooth proper curve has genus at most one if and only if it has a nonzero
  global vector field (`schemeGenus_le_one_iff`). A function field has genus at most one if and only
  if it has a nonzero derivation that maps every valuation ring containing the constants into itself
  (`genus_le_one_iff_exists_derivation`).
* *Genus zero.* The field `ℂ(X)` of rational functions has genus zero (`genus_ratFunc`).

The statement on a function field `K` follows from the one on a smooth proper curve `C` with the
function field `K`. A valuation ring `O` of `K` that contains the constants contains the local ring
at a closed point `p` of `C`. This is a discrete valuation ring, and no ring lies strictly between
a discrete valuation ring and its field of fractions, so `O` is the local ring at `p` or all of `K`.
Hence a derivation of `K` preserves all these valuation rings if and only if it preserves the local
rings at all closed points, that is, if and only if it is a global vector field on `C`.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate

namespace DistanceCurves

/-! ## Irreducible curves -/

open MvPolynomial in
/-- The point sets of `AffineCurve n` are exactly the irreducible Zariski closed subsets of `ℂⁿ` of
dimension one: the sets `S` that are not empty, are the zero set of an ideal, are not the union of
two smaller zero sets, and have a coordinate ring of Krull dimension one. -/
theorem exists_points_eq_iff {n : ℕ} (S : Set (Fin n → ℂ)) :
    (∃ Z : AffineCurve n, Z.points = S) ↔
      S.Nonempty ∧ (∃ I : Ideal (MvPolynomial (Fin n) ℂ), zeroLocus ℂ I = S) ∧
      (∀ I J : Ideal (MvPolynomial (Fin n) ℂ), S ⊆ zeroLocus ℂ I ∪ zeroLocus ℂ J →
        S ⊆ zeroLocus ℂ I ∨ S ⊆ zeroLocus ℂ J) ∧
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ S) = 1 := by
  constructor
  · rintro ⟨Z, rfl⟩
    have e := Embedded.vanishingIdeal_points Z
    refine ⟨?_, ⟨Z.ideal, rfl⟩, ?_, by rw [e]; exact Z.dim_eq_one⟩
    · by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at e
      exact Z.isPrime.ne_top (by
        rw [← e, Ideal.eq_top_iff_one, mem_vanishingIdeal_iff]
        intro x hx; exact hx.elim)
    · intro I J h
      have hmul : I * J ≤ Z.ideal := by
        rw [Ideal.mul_le]
        intro f hf g hg
        rw [← e, mem_vanishingIdeal_iff]
        intro x hx
        rw [map_mul]
        rcases h hx with k | k
        · rw [k f hf, zero_mul]
        · rw [k g hg, mul_zero]
      rcases Z.isPrime.mul_le.mp hmul with k | k
      · exact Or.inl fun x hx f hf => hx f (k hf)
      · exact Or.inr fun x hx f hf => hx f (k hf)
  · rintro ⟨⟨x₀, hx₀⟩, ⟨I, hI⟩, irr, dim⟩
    have prime : (vanishingIdeal ℂ S).IsPrime := by
      refine ⟨?_, ?_⟩
      · intro h
        have : (1 : MvPolynomial (Fin n) ℂ) ∈ vanishingIdeal ℂ S := h ▸ trivial
        have := (mem_vanishingIdeal_iff).mp this x₀ hx₀
        simp at this
      · intro f g hfg
        have cover : S ⊆ zeroLocus ℂ (Ideal.span {f}) ∪ zeroLocus ℂ (Ideal.span {g}) := by
          intro x hx
          have k := mem_vanishingIdeal_iff.mp hfg x hx
          rw [map_mul] at k
          have span (h : MvPolynomial (Fin n) ℂ) (e : aeval x h = 0) : x ∈ zeroLocus ℂ (Ideal.span {h}) := by
            intro q hq
            obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hq
            rw [map_mul, e, mul_zero]
          rcases mul_eq_zero.mp k with k | k
          · exact Or.inl (span f k)
          · exact Or.inr (span g k)
        rcases irr _ _ cover with k | k
        · exact Or.inl (mem_vanishingIdeal_iff.mpr fun x hx => k hx f (Ideal.mem_span_singleton_self f))
        · exact Or.inr (mem_vanishingIdeal_iff.mpr fun x hx => k hx g (Ideal.mem_span_singleton_self g))
    refine ⟨⟨vanishingIdeal ℂ S, prime, dim⟩, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      rw [← hI]
      intro f hf
      refine hx f (mem_vanishingIdeal_iff.mpr fun y hy => ?_)
      rw [← hI] at hy
      exact hy f hf
    · intro x hx f hf
      exact mem_vanishingIdeal_iff.mp hf x hx

/-! ## Lines in the plane -/

namespace Supplements

/-- The product of a unit vector with its conjugate is one. -/
lemma conj_mul_self {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  simp

/-- The line with the equation `Re (ū z) = g` passes through the point `g u` and has the direction
`ℝ I u`. -/
lemma line_points (u : ℂ) (g : ℝ) (hu : ‖u‖ = 1) :
    (LineOrCircle.line u g hu).points =
      (AffineSubspace.mk' (g * u) (ℝ ∙ (Complex.I * u)) : Set ℂ) := by
  ext z
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  simp only [Complex.real_smul]
  -- Both sides say that `ū z = g + a I` for some real number `a`.
  change (conj u * z).re = g ↔ _
  constructor
  · intro h
    have k : conj u * z = g + (conj u * z).im * Complex.I := by
      rw [← h]
      exact (Complex.re_add_im _).symm
    exact ⟨(conj u * z).im, by linear_combination (-u) * k + z * conj_mul_self hu⟩
  · rintro ⟨a, h⟩
    have k : conj u * z = g + a * Complex.I := by
      linear_combination (g + a * Complex.I) * conj_mul_self hu - conj u * h
    simp [k]

/-- The direction of the line with the unit normal `u` is `ℝ I u`. -/
lemma direction_line {u : ℂ} {g : ℝ} {hu : ‖u‖ = 1} {s : AffineSubspace ℝ ℂ}
    (hs : (s : Set ℂ) = (LineOrCircle.line u g hu).points) :
    s.direction = ℝ ∙ (Complex.I * u) := by
  rw [line_points] at hs
  rw [SetLike.coe_injective hs, AffineSubspace.direction_mk']

end Supplements

open Supplements

/-- Every one-dimensional affine subspace of the Euclidean plane is the set of points of a line
`LineOrCircle.line u g hu`. -/
theorem exists_line_eq (s : AffineSubspace ℝ ℂ) (hs : (s : Set ℂ).Nonempty)
    (h1 : Module.finrank ℝ s.direction = 1) :
    ∃ (u : ℂ) (g : ℝ) (hu : ‖u‖ = 1), (LineOrCircle.line u g hu).points = (s : Set ℂ) := by
  obtain ⟨p, hp⟩ := hs
  -- The direction contains a vector `v ≠ 0`; let `u` be the unit normal with `I u = v / ‖v‖`.
  have ne : s.direction ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨v, hv, v0⟩ := s.direction.exists_mem_ne_zero_of_ne_bot ne
  let u : ℂ := -Complex.I * (‖v‖⁻¹ • v)
  have hu : ‖u‖ = 1 := by simp [u, v0]
  have iu : Complex.I * u = ‖v‖⁻¹ • v := by
    linear_combination (-(‖v‖⁻¹ • v)) * Complex.I_mul_I
  have dir : ℝ ∙ (Complex.I * u) = s.direction := by
    rw [iu]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact s.direction.smul_mem _ hv
    · rw [h1]
      exact finrank_span_singleton (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr v0)) v0)
  -- The line with the normal `u` through `p` has the same direction as `s`, and both contain `p`.
  refine ⟨u, (conj u * p).re, hu, ?_⟩
  have mem : p ∈ (LineOrCircle.line u (conj u * p).re hu).points := rfl
  rw [line_points] at mem ⊢
  exact congrArg _ (AffineSubspace.ext_of_direction_eq
    ((AffineSubspace.direction_mk' _ _).trans dir) ⟨p, mem, hp⟩)

/-- Conversely, an affine subspace whose points form a line `LineOrCircle.line u g hu` is
one-dimensional. -/
theorem finrank_direction_of_line (u : ℂ) (g : ℝ) (hu : ‖u‖ = 1) (s : AffineSubspace ℝ ℂ)
    (hs : (s : Set ℂ) = (LineOrCircle.line u g hu).points) :
    Module.finrank ℝ s.direction = 1 := by
  rw [direction_line hs]
  refine finrank_span_singleton (mul_ne_zero Complex.I_ne_zero ?_)
  rintro rfl
  simp at hu

/-- The mirror image in a line `LineOrCircle.line u g hu` is the orthogonal reflection in this
line, as defined in Mathlib. -/
theorem mirror_line_eq_reflection (u : ℂ) (g : ℝ) (hu : ‖u‖ = 1) (s : AffineSubspace ℝ ℂ)
    [Nonempty s] (hs : (s : Set ℂ) = (LineOrCircle.line u g hu).points) (z : ℂ) :
    EuclideanGeometry.reflection s z = (LineOrCircle.line u g hu).mirror z := by
  -- `z` is the sum of the normal vector `c u` and the point `z - c u` of the line.
  let c : ℝ := (conj u * z).re - g
  have point : z - c * u ∈ s := by
    rw [← SetLike.mem_coe, hs]
    change (conj u * (z - c * u)).re = g
    have e : conj u * (z - c * u) = conj u * z - c := by
      linear_combination (-(c : ℂ)) * conj_mul_self hu
    rw [e, Complex.sub_re, Complex.ofReal_re]
    exact sub_sub_cancel _ _
  have normal : c * u ∈ s.directionᗮ := by
    rw [direction_line hs, Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]
    have e : c * u * conj (Complex.I * u) = -(c * Complex.I) := by
      rw [map_mul, Complex.conj_I]
      linear_combination (-(c * Complex.I)) * conj_mul_self hu
    rw [e]
    simp
  -- The reflection fixes the point and changes the sign of the normal vector.
  have k := EuclideanGeometry.reflection_orthogonal_vadd point normal
  rw [vadd_eq_add, vadd_eq_add, add_sub_cancel] at k
  rw [k]
  change -(c * u) + (z - c * u) = z - 2 * (c : ℂ) * u
  ring

/-! ## Genus at most one and vector fields -/

namespace Supplements

section Transport
variable {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]

/-- An isomorphism `e : K ≃ L` carries a derivation `D` of `K` to the derivation `e ∘ D ∘ e⁻¹`
of `L`. -/
def transport (e : K ≃ₐ[ℂ] L) (D : Derivation ℂ K K) : Derivation ℂ L L :=
  Derivation.mk' (e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap) fun a b => by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply]

/-- The isomorphism `e` carries the values of `D` to the values of the transported derivation. -/
lemma transport_apply (e : K ≃ₐ[ℂ] L) (D : Derivation ℂ K K) (f : K) :
    transport e D (e f) = e (D f) := by
  change e (D (e.symm (e f))) = _
  rw [e.symm_apply_apply]

/-- The field `K` has a nonzero derivation that preserves every valuation ring containing the
constants. -/
def HasVectorField (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ D : Derivation ℂ K K, D ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O) → ∀ f ∈ O, D f ∈ O

/-- This property is invariant under isomorphisms. -/
lemma HasVectorField.congr (e : K ≃ₐ[ℂ] L) (h : HasVectorField K) : HasVectorField L := by
  obtain ⟨D, nz, hD⟩ := h
  refine ⟨transport e D, fun z => nz (Derivation.ext fun f => e.injective ?_), ?_⟩
  · rw [← transport_apply, z]
    simp
  · intro O hO f hf
    obtain ⟨f, rfl⟩ := e.surjective f
    rw [transport_apply]
    -- The preimage of `O` is a valuation ring of `K` that contains the constants.
    refine hD (O.comap e.toAlgHom.toRingHom) (fun c => ?_) f hf
    change e (algebraMap ℂ K c) ∈ O
    rw [e.commutes]
    exact hO c

end Transport

section Curve
open Geometry017 Geometry017.Direct AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

/-- No valuation ring lies strictly between the local ring at a closed point `p` and the function
field. -/
lemma eq_stalkRing_or_top (p : ClosedPt C) {O : ValuationSubring K}
    (h : Places.stalkRing C p ≤ O) : O = Places.stalkRing C p ∨ O = ⊤ := by
  by_cases le : O ≤ Places.stalkRing C p
  · exact Or.inl (le_antisymm le h)
  -- Otherwise `O` contains a function `f` with a pole at `p`.
  obtain ⟨f, hf, nf⟩ := SetLike.not_le_iff_exists.mp le
  obtain ⟨f0, pole⟩ : f ≠ 0 ∧ (valAt p).o f < 0 := by
    change ¬ inStalk C p f at nf
    rw [actual_mem (smooth_dvr C)] at nf
    simpa [LocalOrder.atLeast] using nf
  -- Every `g ≠ 0` is the product of a function without a pole at `p` and a power of `f`.
  refine Or.inr (top_unique fun g _ => ?_)
  by_cases g0 : g = 0
  · rw [g0]
    exact O.zero_mem
  let n := (-(valAt p).o g).toNat
  have regular : g / f ^ n ∈ Places.stalkRing C p := by
    refine (actual_mem (smooth_dvr C) p _).mpr fun _ => ?_
    change 0 ≤ (valAt p).o (g / f ^ n)
    rw [LocalOrder.divO _ g0 (pow_ne_zero n f0), ord_power f0]
    have a : -(valAt p).o g ≤ n := Int.self_le_toNat _
    have b : (n : ℤ) * (valAt p).o f ≤ n * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
    omega
  rw [← div_mul_cancel₀ g (pow_ne_zero n f0)]
  exact O.mul_mem _ _ (h regular) (pow_mem hf n)

/-- A derivation of the function field preserves the local rings at all closed points if and only
if it preserves all valuation rings that contain the constants. -/
lemma preserves_iff (D : Derivation ℂ K K) :
    (∀ p f, inStalk C p f → inStalk C p (D f)) ↔
      ∀ O : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O) → ∀ f ∈ O, D f ∈ O := by
  constructor
  · intro h O hO f hf
    obtain ⟨p, hp⟩ := Places.exists_closed_center C O hO
    rcases eq_stalkRing_or_top C p hp with rfl | rfl
    · exact h p f hf
    · exact ValuationSubring.mem_top _
  · intro h p f hf
    exact h (Places.stalkRing C p) (fun c => scalar_stalk p c) f hf

end Curve
end Supplements

open AlgebraicGeometry CategoryTheory

/-- A smooth proper integral curve over `ℂ` has genus at most one if and only if it has a nonzero
global vector field. -/
theorem schemeGenus_le_one_iff (C : Geometry017.Model) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] :
    Geometry017.genus C ≤ 1 ↔ Nonempty (Geometry017.Direct.VectorField C) :=
  ⟨Geometry017.Direct.vector_complete C, fun ⟨V⟩ => Geometry017.Direct.genus_of_vector V⟩

/-- A finite extension `K` of `ℂ(t)` has genus at most one if and only if it has a nonzero
derivation over `ℂ` that maps every valuation ring containing the constants into itself. -/
theorem genus_le_one_iff_exists_derivation (K : Type) [Field K] [Algebra ℂ K] (t : K)
    (ht : Transcendental ℂ t) [Module.Finite (IntermediateField.adjoin ℂ {t}) K] :
    genus K ≤ 1 ↔ ∃ D : Derivation ℂ K K, D ≠ 0 ∧
      ∀ O : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O) → ∀ f ∈ O, D f ∈ O := by
  -- Let `C` be a smooth proper curve with the function field `K`.
  obtain ⟨C, _, _, _, e, he⟩ := exists_model K t ht
  let _ : Algebra ℂ C.left.functionField := (Geometry017.constants C).toAlgebra
  let i : K ≃ₐ[ℂ] C.left.functionField := AlgEquiv.ofRingEquiv (f := e) he
  rw [(genus_congr i).trans (genus_functionField C), schemeGenus_le_one_iff]
  constructor
  · rintro ⟨V⟩
    exact HasVectorField.congr i.symm ⟨V.D, V.nz, (preserves_iff C V.D).mp V.preserves⟩
  · intro h
    obtain ⟨D, nz, hD⟩ := HasVectorField.congr i h
    exact ⟨⟨D, nz, (preserves_iff C D).mpr hD⟩⟩

/-! ## The field of rational functions -/

/-- The field `ℂ(X)` of rational functions in one variable has genus zero. -/
theorem genus_ratFunc : genus (RatFunc ℂ) = 0 := by
  let X : RatFunc ℂ := RatFunc.X
  have gen : IntermediateField.adjoin ℂ {X} = ⊤ := RatFunc.adjoin_X
  have fin : Module.Finite (IntermediateField.adjoin ℂ {X}) (RatFunc ℂ) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) fun f => ⟨⟨f, gen ▸ trivial⟩, rfl⟩
  -- Let `C` be a smooth proper curve with the function field `ℂ(X)`.
  obtain ⟨C, _, _, _, e, he⟩ := exists_model (RatFunc ℂ) X RatFunc.transcendental_X
  let _ : Algebra ℂ C.left.functionField := (Geometry017.constants C).toAlgebra
  let i : RatFunc ℂ ≃ₐ[ℂ] C.left.functionField := AlgEquiv.ofRingEquiv (f := e) he
  rw [(genus_congr i).trans (genus_functionField C)]
  -- Its function field is generated by one nonconstant function, the image of `X`.
  refine Geometry017.Direct.genus_of_generator (x := i X) ?_ fun c h => ?_
  · have h := IntermediateField.adjoin_map ℂ {X} i.toAlgHom
    rw [gen, ← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top.mpr i.surjective,
      Set.image_singleton] at h
    exact h.symm
  · refine RatFunc.transcendental_X (K := ℂ) ?_
    rw [show RatFunc.X = algebraMap ℂ (RatFunc ℂ) c from i.injective (h.symm.trans (he c).symm)]
    exact isAlgebraic_algebraMap c

end DistanceCurves
