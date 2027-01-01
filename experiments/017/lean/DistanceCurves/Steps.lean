import DistanceCurves.Plane
import DistanceCurves.Supplements

/-!
# The main intermediate statements of the article

Sections 3 to 8 of the article work on a smooth proper integral curve `C` over `ℂ` with function
field `K`. The theorems in `DistanceCurves/Generic` that carry the proof are stated in the form in
which the proof uses them. This file restates the main ones as they are printed in the article. The
proofs only translate.

`constants C` is the embedding of `ℂ` into `K`. A `VectorField C` is a nonzero derivation of `K` over
`ℂ` that preserves the local rings at all closed points. `order p f` is the order of `f` at the closed
point `p`.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped ComplexConjugate

namespace DistanceCurves

namespace LineOrCircle

/-- The equation `w = M_Γ(z)` of the complex points of `Γ` in the coordinates `z = x + iy` and
`w = x - iy`, cleared of denominators. The coefficients are mapped to the ring `F` by `f`. -/
def Graph {F : Type} [CommRing F] (f : ℂ →+* F) : LineOrCircle → F → F → Prop
  | line u g _, z, w => f (conj u) * z + f u * w = f (2 * g)
  | circle c R _, z, w => (z - f c) * (w - f (conj c)) = f R ^ 2

/-- Over `ℂ` this equation describes the set `Γ.complexPoints`. -/
theorem graph_iff_mem_complexPoints (Γ : LineOrCircle) (x y : ℂ) :
    Γ.Graph (RingHom.id ℂ) (x + Complex.I * y) (x - Complex.I * y) ↔ (x, y) ∈ Γ.complexPoints := by
  cases Γ with
  | line u g hu =>
    change conj u * (x + Complex.I * y) + u * (x - Complex.I * y) = 2 * (g : ℂ) ↔
      u.re * x + u.im * y = g
    have e : conj u * (x + Complex.I * y) + u * (x - Complex.I * y) =
        2 * (u.re * x + u.im * y) := by
      have h₁ : conj u = u.re - u.im * Complex.I := by
        simpa [sub_eq_add_neg] using (Complex.re_add_im (conj u)).symm
      rw [h₁]
      nth_rewrite 3 [← Complex.re_add_im u]
      linear_combination (-2 * u.im * y) * Complex.I_sq
    rw [e]
    exact mul_right_inj' two_ne_zero
  | circle c R hR =>
    change (x + Complex.I * y - c) * (x - Complex.I * y - conj c) = (R : ℂ) ^ 2 ↔
      (x - c.re) ^ 2 + (y - c.im) ^ 2 = (R : ℂ) ^ 2
    have e : (x + Complex.I * y - c) * (x - Complex.I * y - conj c) =
        (x - c.re) ^ 2 + (y - c.im) ^ 2 := by
      have h₁ : conj c = c.re - c.im * Complex.I := by
        simpa [sub_eq_add_neg] using (Complex.re_add_im (conj c)).symm
      rw [h₁]
      nth_rewrite 1 [← Complex.re_add_im c]
      linear_combination (-(y - c.im) ^ 2) * Complex.I_sq
    rw [e]

end LineOrCircle

namespace Steps
open Geometry017 Geometry017.Direct
attribute [local instance] scalarField zeroChar

variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

/-! ### Section 3: orders and vector fields -/

/-- The order of a rational function at a closed point, with the value `0` for the zero
function. -/
def order (p : ClosedPt C) (f : K) : ℤ := (valAt p).o f

/-- `order p` is the normalized valuation of `K` that belongs to the local ring at `p`. -/
theorem order_spec (p : ClosedPt C) :
    (∀ f : K, f ≠ 0 → (inStalk C p f ↔ 0 ≤ order p f)) ∧
      (∀ f g : K, f ≠ 0 → g ≠ 0 → order p (f * g) = order p f + order p g) ∧
      ∃ s : K, s ≠ 0 ∧ order p s = 1 :=
  ⟨fun f hf => (actual_mem (smooth_dvr C) p f).trans ⟨fun h => h hf, fun h _ => h⟩,
    fun _ _ hf hg => (valAt p).product hf hg, (valAt p).param⟩

/-- Equation (1): only finitely many orders of a rational function `f ≠ 0` are different from zero,
and their sum is zero. -/
theorem degree_formula (f : K) (hf : f ≠ 0) :
    (Function.support fun p : ClosedPt C => order p f).Finite ∧
      ∑ᶠ p : ClosedPt C, order p f = 0 := by
  have := noeth_of_proper C
  have fin : (Function.support fun p : ClosedPt C => order p f).Finite :=
    actual_finite (smooth_dvr C) f
  refine ⟨fin, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := (principalOnCurve C f).support)]
  · exact principal_degree C f hf
  · intro p hp
    exact Finsupp.mem_support_iff.mpr hp

/-- **Proposition 3.2.** The space of global differentials on `C` has dimension at most one if and
only if there is a vector field on `C`. -/
theorem proposition_3_2 : Geometry017.genus C ≤ 1 ↔ Nonempty (VectorField C) :=
  schemeGenus_le_one_iff C

/-- A function that is not constant is not killed by a vector field. -/
theorem derivative_ne_zero (V : VectorField C) {f : K} (hf : ∀ c : ℂ, f ≠ constants C c) :
    V.D f ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := (curveDivisors C).kernel V f h
  exact hf c hc

/-! ### Section 4: anchors on a line -/

/-- **Lemma 4.2.** Suppose that there is a vector field on `C`. Let `y` be nonconstant and `S` a
finite set of complex numbers such that `y - b` is a square in `K` for every `b ∈ S`. Then `S` has
at most three elements. -/
theorem lemma_4_2 (V : VectorField C) (y : K) (hy : ∀ c : ℂ, y ≠ constants C c) (S : Finset ℂ)
    (sq : ∀ b ∈ S, ∃ s : K, y - constants C b = s ^ 2) : S.card ≤ 3 := by
  classical
  have h := few (inputs_from_vector C V).1 (derivative_ne_zero V hy) (S.image (constants C))
    (fun b hb => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hb
      exact V.D.map_algebraMap c)
    (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨s, hs⟩ := sq c hc
      exact ⟨1, s, V.D.map_one_eq_zero, one_ne_zero, by rw [one_mul, hs]⟩)
  rw [Finset.card_image_of_injective _ (constants C).injective] at h
  omega

/-- If the field `K` is generated by `ℂ` and the functions `r i`, then these functions are not all
constant. So `C` and the `r i` satisfy the hypotheses of the theorems in `DistanceCurves/Generic`. -/
lemma presentsCurve {n : ℕ} (r : Fin n → K)
    (gen : Subfield.closure (Set.range (constants C) ∪ Set.range r) = ⊤) : PresentsCurve C r := by
  refine ⟨inferInstance, inferInstance, ?_, gen⟩
  by_contra! h
  obtain ⟨D, nz⟩ := derivation_exists (C := C)
  have le : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ (constants C).fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨c, rfl⟩
    · obtain ⟨c, hc⟩ := h i
      exact ⟨c, hc.symm⟩
  refine nz (Derivation.ext fun f => ?_)
  obtain ⟨c, rfl⟩ := le (gen ▸ Subfield.mem_top f)
  exact D.map_algebraMap c

/-- **Proposition 4.1.** Suppose that there is a vector field on `C`. Let `n ≥ 8`, let the numbers
`α i` be distinct, and let `r i ^ 2 = (x - α i) ^ 2 + q` for all `i`. If `K = ℂ(r 1, …, r n)`, then
`q = 0`. -/
theorem proposition_4_1 (V : VectorField C) {n : ℕ} (hn : 8 ≤ n) (α : Fin n → ℂ)
    (hα : Function.Injective α) (x q : K) (r : Fin n → K)
    (h : ∀ i, r i ^ 2 = (x - constants C (α i)) ^ 2 + q)
    (gen : Subfield.closure (Set.range (constants C) ∪ Set.range r) = ⊤) : q = 0 := by
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤
      (IntermediateField.adjoin ℂ (Set.range r)).toSubfield := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hf)
    · exact (IntermediateField.adjoin ℂ (Set.range r)).algebraMap_mem c
    · exact IntermediateField.subset_adjoin ℂ (Set.range r) hf
  have top : IntermediateField.adjoin ℂ (Set.range r) = ⊤ :=
    top_unique fun f _ => sub (gen ▸ Subfield.mem_top f)
  exact axis_general V.nz (inputs_from_vector C V).1 (inputs_from_vector C V).2 hn x q
    (constants C ∘ α) r (fun i => V.D.map_algebraMap (α i)) ((constants C).injective.comp hα) top h

/-! ### Section 6: the bilinear relation -/

/-- **Proposition 6.1.** Suppose that there is a vector field on `C`. Let `a 1, …, a 8` be distinct,
let `b 1, …, b 8` be distinct, let `x` and `y` be nonconstant, and let `(x - a i) (y - b i)` be a
square in `K` for every `i`. Then `x` and `y` satisfy a nontrivial polynomial relation that has
degree at most one in each variable. -/
theorem proposition_6_1 (V : VectorField C) (a b : Fin 8 → ℂ) (ha : Function.Injective a)
    (hb : Function.Injective b) (x y : K) (hx : ∀ c : ℂ, x ≠ constants C c)
    (hy : ∀ c : ℂ, y ≠ constants C c) (r : Fin 8 → K)
    (h : ∀ i, r i ^ 2 = (x - constants C (a i)) * (y - constants C (b i))) :
    ∃ α β γ δ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
      constants C α * (x * y) + constants C β * x + constants C γ * y + constants C δ = 0 := by
  obtain ⟨c, ⟨j, hj⟩, hc⟩ :=
    graph_bilinear V (derivative_ne_zero V hx) (derivative_ne_zero V hy) a b ha hb r h
  refine ⟨c (1, 1), c (1, 0), c (0, 1), c (0, 0), ?_, ?_⟩
  · by_contra! z
    obtain ⟨j₁, j₂⟩ := j
    fin_cases j₁ <;> fin_cases j₂
    · exact hj z.2.2.2
    · exact hj z.2.2.1
    · exact hj z.2.1
    · exact hj z.1
  · rw [← hc]
    change _ = ∑ j : Fin 2 × Fin 2, constants C (c j) * (x ^ j.1.val * y ^ j.2.val)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one]
    ring

/-! ### Sections 7 and 8: lines and circles -/

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
/-- The equation of `Γ` in the coordinates `z`, `w` and in the coordinates `x`, `y`. -/
lemma graph_iff (Γ : LineOrCircle) (x y : K) :
    Γ.Graph (constants C) (x + constants C Complex.I * y) (x - constants C Complex.I * y) ↔
      Plane.equation (constants C) (Plane.coefficients Γ) x y = 0 := by
  have ii : constants C Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have split (u : ℂ) : constants C u = constants C u.re + constants C u.im * constants C Complex.I := by
    rw [← map_mul, ← map_add, Complex.re_add_im]
  have split' (u : ℂ) :
      constants C (conj u) = constants C u.re - constants C u.im * constants C Complex.I := by
    rw [split (conj u), Complex.conj_re, Complex.conj_im]
    push_cast
    rw [map_neg]
    ring
  cases Γ with
  | line u g hu =>
    change constants C (conj u) * _ + constants C u * _ = constants C (2 * g) ↔
      constants C ((0 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) + 2 * constants C u.re * x +
        2 * constants C u.im * y + constants C ((-2 * g : ℝ) : ℂ) = 0
    rw [split u, split' u]
    push_cast
    simp only [map_mul, map_neg, map_zero, map_ofNat]
    constructor <;> intro h
    · linear_combination h + 2 * constants C u.im * y * ii
    · linear_combination h - 2 * constants C u.im * y * ii
  | circle c R hR =>
    change (_ - constants C c) * (_ - constants C (conj c)) = constants C R ^ 2 ↔
      constants C ((1 : ℝ) : ℂ) * (x ^ 2 + y ^ 2) + 2 * constants C (((-c).re : ℝ) : ℂ) * x +
        2 * constants C (((-c).im : ℝ) : ℂ) * y +
          constants C ((Complex.normSq c - R ^ 2 : ℝ) : ℂ) = 0
    rw [split c, split' c, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
    push_cast
    simp only [map_mul, map_neg, map_one, map_sub, map_add, map_pow]
    constructor <;> intro h
    · linear_combination h + (y - constants C c.im) ^ 2 * ii
    · linear_combination h - (y - constants C c.im) ^ 2 * ii

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
/-- The equation `w = M_Γ(z)` and the equation with coefficients `L` that are proportional to those
of `Γ`. -/
lemma onComplexification_iff {L : Geometry017.LineOrCircle} {Γ : LineOrCircle} {s : ℝ}
    (h : Plane.IsScaled s L (Plane.coefficients Γ)) (x y : K) :
    OnComplexification C L x y ↔
      Γ.Graph (constants C) (x + constants C Complex.I * y) (x - constants C Complex.I * y) := by
  obtain ⟨hs, h₃, h₀, hB⟩ := h
  have e : constants C L.c₃ * (x ^ 2 + y ^ 2) + 2 * constants C L.B.re * x +
      2 * constants C L.B.im * y + constants C L.c₀ =
      constants C s * Plane.equation (constants C) (Plane.coefficients Γ) x y := by
    unfold Plane.equation
    rw [h₃, h₀, hB, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    push_cast
    simp only [map_mul]
    ring
  have hs' : constants C s ≠ 0 :=
    (map_ne_zero_iff _ (constants C).injective).mpr (by exact_mod_cast hs)
  rw [graph_iff]
  change _ = 0 ↔ _
  rw [e, mul_eq_zero, or_iff_right hs']

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
/-- The coordinates `x = (z + w) / 2` and `y = (z - w) / 2i`. -/
lemma exists_coordinates (z w : K) :
    ∃ x y : K, x + constants C Complex.I * y = z ∧ x - constants C Complex.I * y = w := by
  have ii : constants C Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have two : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨(z + w) / 2, -constants C Complex.I * (z - w) / 2, ?_, ?_⟩
  · field_simp
    linear_combination (w - z) * ii
  · field_simp
    linear_combination (z - w) * ii

/-- **Proposition 7.2.** Suppose that there is a vector field on `C`. Let `n ≥ 8`, let the numbers
`a i` be distinct, and let `r i ^ 2 = (z - a i) (w - conj (a i))` for all `i`. If
`K = ℂ(r 1, …, r n)`, then `w = M_Γ(z)` for a line or circle `Γ` to which the set of the `a i` is
adapted. -/
theorem proposition_7_2 (V : VectorField C) {n : ℕ} (hn : 8 ≤ n) (a : Fin n → ℂ)
    (ha : Function.Injective a) (z w : K) (r : Fin n → K)
    (h : ∀ i, r i ^ 2 = (z - constants C (a i)) * (w - constants C (conj (a i))))
    (gen : Subfield.closure (Set.range (constants C) ∪ Set.range r) = ⊤) :
    ∃ Γ : LineOrCircle, Γ.Adapted (Set.range a) ∧ Γ.Graph (constants C) z w := by
  obtain ⟨x, y, rfl, rfl⟩ := exists_coordinates z w
  obtain ⟨L, ad, on⟩ := forward_general n a hn ha C r (presentsCurve r gen) x y
    (fun i => (h i).trans (complex_distance (a i) x y).symm) (genus_of_vector V)
  obtain ⟨Γ, s, hs⟩ := Plane.exists_isScaled_coefficients L
  exact ⟨Γ, (Plane.adapted_coefficients _ Γ).mp ((hs.adapted _).mp ad),
    (onComplexification_iff hs x y).mp on⟩

/-- **Lemma 8.1.** Let `K = ℂ(z, u, v)`, where `z` is not constant, `u` and `v` are not zero, and
`u²` and `v²` belong to `ℂ(z)`. Suppose that at every point the pole orders of `u` and `v` are at
most the pole order of `z`. Then there is a vector field `D` on `C` with `D z = u v`. -/
theorem lemma_8_1 (z u v : K) (hz : ∀ c : ℂ, z ≠ constants C c) (hu : u ≠ 0) (hv : v ≠ 0)
    (squ : u ^ 2 ∈ IntermediateField.adjoin ℂ {z}) (sqv : v ^ 2 ∈ IntermediateField.adjoin ℂ {z})
    (poles : ∀ p : ClosedPt C, max 0 (-order p u) ≤ max 0 (-order p z) ∧
      max 0 (-order p v) ≤ max 0 (-order p z))
    (gen : IntermediateField.adjoin ℂ {z, u, v} = ⊤) : ∃ V : VectorField C, V.D z = u * v := by
  refine two_radicals_vector (fun c h => hz c h.symm) hu hv squ sqv (fun p => ?_) gen
  have h := poles p
  unfold order at h
  change min ((valAt p).o z) 0 ≤ (valAt p).o u ∧ min ((valAt p).o z) 0 ≤ (valAt p).o v
  omega

/-- **Proposition 8.2.** Let `n ≥ 8`, let the numbers `a i` be distinct, and let `Γ` be a line or
circle to which the set of the `a i` is adapted. Let `r i ^ 2 = (z - a i) (w - conj (a i))` for all
`i` and `w = M_Γ(z)`. If `K = ℂ(r 1, …, r n)`, then there is a vector field on `C`. -/
theorem proposition_8_2 {n : ℕ} (hn : 8 ≤ n) (a : Fin n → ℂ) (ha : Function.Injective a)
    (Γ : LineOrCircle) (hΓ : Γ.Adapted (Set.range a)) (z w : K) (r : Fin n → K)
    (h : ∀ i, r i ^ 2 = (z - constants C (a i)) * (w - constants C (conj (a i))))
    (hzw : Γ.Graph (constants C) z w)
    (gen : Subfield.closure (Set.range (constants C) ∪ Set.range r) = ⊤) :
    Nonempty (VectorField C) := by
  obtain ⟨x, y, rfl, rfl⟩ := exists_coordinates z w
  refine vector_complete C (partA_reverse n a hn ha C r (presentsCurve r gen) x y
    (fun i => (h i).trans (complex_distance (a i) x y).symm)
    ⟨Plane.coefficients Γ, (Plane.adapted_coefficients _ Γ).mpr hΓ, ?_⟩)
  have one : Plane.IsScaled 1 (Plane.coefficients Γ) (Plane.coefficients Γ) :=
    ⟨one_ne_zero, (one_mul _).symm, (one_mul _).symm, by rw [Complex.ofReal_one, one_mul]⟩
  exact (onComplexification_iff one x y).mpr hzw

end Steps
end DistanceCurves
