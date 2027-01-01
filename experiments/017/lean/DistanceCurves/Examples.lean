import DistanceCurves.Definitions
import DistanceCurves.Embedded
import DistanceCurves.Plane
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Integral

/-!
# Curves over lines and circles, and curves of higher genus

The three theorems of this file show that neither side of the classification of the curves of
genus at most one on a distance variety is vacuous.

Let `K` be an algebraically closed field of transcendence degree one over `ℂ`, and let `x`, `y`
be two elements of `K`, not both algebraic over `ℂ`. Every anchor `P i = aᵢ + bᵢ I` has a
distance `rᵢ ∈ K` from the point `(x, y)`: a square root of `(x - aᵢ)² + (y - bᵢ)²`. Three
noncollinear anchors determine `x` and `y` as polynomials in the `rᵢ`, because the differences of
the equations `rᵢ² = (x - aᵢ)² + (y - bᵢ)²` are linear in `x` and `y`. So not all `rᵢ` are
algebraic, and the polynomials that vanish at `r` form the ideal of an irreducible curve `Z` in
`ℂⁿ`. The polynomial relations between `r`, `x` and `y` hold at every point of `Z`. Hence `Z` lies
on the distance variety, and by the Nullstellensatz it lies over a line or circle exactly if
`(x, y)` satisfies the equation of this line or circle (`Examples.exists_curve_through`).

* Every line or circle has a point `(x, y)` of this kind. This gives `exists_curve_over`.
* A vertical line that contains none of at least eight anchors is not adapted to them. The curve
  over it lies over no circle and over no other line, so it has genus at least two by the main
  theorem. This is `exists_curve_of_higher_genus`.
* The anchors `0, 1, 2, 3, 4, 5, I, -I` are adapted to the real axis, so a curve over the real
  axis has genus at most one by the main theorem. This is `exists_noncollinear_with_low_genus`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace DistanceCurves
variable {n : ℕ}

namespace Examples

/-! ### A field with a variable -/

/-- There is an algebraically closed field of transcendence degree one over `ℂ`: the algebraic
closure of `ℂ(s)`. -/
theorem exists_variable : ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (s : K),
    IsAlgClosed K ∧ Algebra.trdeg ℂ K ≤ 1 ∧ Transcendental ℂ s := by
  let K := AlgebraicClosure (RatFunc ℂ)
  refine ⟨K, inferInstance, inferInstance, algebraMap (RatFunc ℂ) K RatFunc.X,
    inferInstance, ?_, ?_⟩
  · have alg : Algebra.IsAlgebraic (Polynomial ℂ) K :=
      IsFractionRing.comap_isAlgebraic_iff.mpr (AlgebraicClosure.isAlgebraic (RatFunc ℂ))
    have inj : Function.Injective (algebraMap (Polynomial ℂ) K) := by
      rw [IsScalarTower.algebraMap_eq (Polynomial ℂ) (RatFunc ℂ) K]
      exact (algebraMap (RatFunc ℂ) K).injective.comp (RatFunc.algebraMap_injective ℂ)
    have : FaithfulSMul (Polynomial ℂ) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
    rw [← trdeg_add_eq ℂ (Polynomial ℂ) (A := K), Polynomial.trdeg_of_isDomain, trdeg_eq_zero,
      add_zero]
  · exact (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ) K).injective).mpr
      RatFunc.transcendental_X

/-! ### Noncollinear anchors -/

/-- Twice the signed area of the triangle with the vertices `P i`, `P j` and `P k`. -/
def area (P : Fin n → ℂ) (i j k : Fin n) : ℝ :=
  ((P j).re - (P i).re) * ((P k).im - (P i).im) - ((P k).re - (P i).re) * ((P j).im - (P i).im)

/-- Noncollinear anchors contain a triangle of nonzero area. -/
theorem exists_area_ne_zero (P : Fin n → ℂ) (hA : ¬ Collinear ℝ (Set.range P)) :
    ∃ i j k, area P i j k ≠ 0 := by
  by_contra! h
  refine hA ?_
  by_cases hc : ∃ i j, P j ≠ P i
  · obtain ⟨i, j, hij⟩ := hc
    have hd : ((P j).re - (P i).re) ^ 2 + ((P j).im - (P i).im) ^ 2 ≠ 0 := by
      intro h0
      refine hij (Complex.ext ?_ ?_) <;>
        nlinarith [sq_nonneg ((P j).re - (P i).re), sq_nonneg ((P j).im - (P i).im)]
    refine (collinear_iff_of_mem (Set.mem_range_self i)).mpr ⟨P j - P i, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk := h i j k
    unfold area at hk
    refine ⟨(((P k).re - (P i).re) * ((P j).re - (P i).re) +
      ((P k).im - (P i).im) * ((P j).im - (P i).im)) /
      (((P j).re - (P i).re) ^ 2 + ((P j).im - (P i).im) ^ 2), Complex.ext ?_ ?_⟩
    · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.sub_re]
      field_simp
      linear_combination -((P j).im - (P i).im) * hk
    · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul,
        Complex.sub_im]
      field_simp
      linear_combination ((P j).re - (P i).re) * hk
  · push Not at hc
    rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨i⟩⟩
    · rw [Set.range_eq_empty]
      exact collinear_empty ℝ ℂ
    · refine (collinear_singleton ℝ (P i)).subset ?_
      rintro _ ⟨j, rfl⟩
      exact hc i j

/-! ### Distances with values in a field -/

/-- The point `(x, y)` with coordinates in the field `K` has the vector of distances `r` from the
anchors. For `K = ℂ` this is `HasDistances`. -/
def Lift (P : Fin n → ℂ) {K : Type} [Field K] [Algebra ℂ K] (x y : K) (r : Fin n → K) : Prop :=
  ∀ i, r i ^ 2 = (x - algebraMap ℂ K (P i).re) ^ 2 + (y - algebraMap ℂ K (P i).im) ^ 2

/-- For noncollinear anchors the coordinates of a point are polynomials in its distances. -/
theorem exists_coordinates (P : Fin n → ℂ) (hA : ¬ Collinear ℝ (Set.range P)) :
    ∃ X Y : MvPolynomial (Fin n) ℂ, ∀ (K : Type) [Field K] [Algebra ℂ K] (x y : K)
      (r : Fin n → K), Lift P x y r → aeval r X = x ∧ aeval r Y = y := by
  obtain ⟨i, j, k, hijk⟩ := exists_area_ne_zero P hA
  let a (l : Fin n) : ℂ := (P l).re
  let b (l : Fin n) : ℂ := (P l).im
  let D : ℂ := (a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)
  have hD : D ≠ 0 := by
    have : D = (area P i j k : ℝ) := by simp [D, a, b, area]
    rw [this]
    exact_mod_cast hijk
  -- on a vector of distances, `E l` is `2 x (a l - a i) + 2 y (b l - b i)`
  let E (l : Fin n) : MvPolynomial (Fin n) ℂ :=
    X i ^ 2 - X l ^ 2 - C (a i ^ 2 + b i ^ 2) + C (a l ^ 2 + b l ^ 2)
  refine ⟨C (1 / (2 * D)) * (C (b k - b i) * E j - C (b j - b i) * E k),
    C (1 / (2 * D)) * (C (a j - a i) * E k - C (a k - a i) * E j), ?_⟩
  intro K _ _ x y r h
  have hd : algebraMap ℂ K (1 / (2 * D)) *
      (2 * ((algebraMap ℂ K (a j) - algebraMap ℂ K (a i)) *
          (algebraMap ℂ K (b k) - algebraMap ℂ K (b i)) -
        (algebraMap ℂ K (a k) - algebraMap ℂ K (a i)) *
          (algebraMap ℂ K (b j) - algebraMap ℂ K (b i)))) = 1 := by
    have h1 : 1 / (2 * D) * (2 * ((a j - a i) * (b k - b i) - (a k - a i) * (b j - b i))) = 1 := by
      change 1 / (2 * D) * (2 * D) = 1
      field_simp
    simpa only [map_mul, map_sub, map_one, map_ofNat] using congrArg (algebraMap ℂ K) h1
  have hi := h i
  have hj := h j
  have hk := h k
  constructor
  · simp only [E, map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C]
    linear_combination algebraMap ℂ K (1 / (2 * D)) *
      ((algebraMap ℂ K (b k) - algebraMap ℂ K (b i)) * (hi - hj) -
        (algebraMap ℂ K (b j) - algebraMap ℂ K (b i)) * (hi - hk)) + x * hd
  · simp only [E, map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C]
    linear_combination algebraMap ℂ K (1 / (2 * D)) *
      ((algebraMap ℂ K (a j) - algebraMap ℂ K (a i)) * (hi - hk) -
        (algebraMap ℂ K (a k) - algebraMap ℂ K (a i)) * (hi - hj)) + y * hd

/-- A polynomial expression in algebraic elements is algebraic. -/
theorem isAlgebraic_aeval {K : Type} [Field K] [Algebra ℂ K] {r : Fin n → K}
    (h : ∀ i, IsAlgebraic ℂ (r i)) (f : MvPolynomial (Fin n) ℂ) : IsAlgebraic ℂ (aeval r f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa using isAlgebraic_algebraMap c
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf => simpa using hf.mul (h i)

/-! ### The equation of a line or circle -/

/-- The left side of the equation `Γ = 0` of a line or circle, for two elements of a
`ℂ`-algebra. -/
def equation (Γ : LineOrCircle) {A : Type} [CommRing A] [Algebra ℂ A] (x y : A) : A :=
  match Γ with
  | .line u g _ => algebraMap ℂ A u.re * x + algebraMap ℂ A u.im * y - algebraMap ℂ A g
  | .circle c R _ =>
    (x - algebraMap ℂ A c.re) ^ 2 + (y - algebraMap ℂ A c.im) ^ 2 - algebraMap ℂ A R ^ 2

/-- The equation is compatible with homomorphisms of `ℂ`-algebras. -/
theorem map_equation (Γ : LineOrCircle) {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x y : A) :
    φ (equation Γ x y) = equation Γ (φ x) (φ y) := by
  cases Γ <;> simp [equation]

/-- The equation defines the complex points of the line or circle. -/
theorem mem_complexPoints (Γ : LineOrCircle) (x y : ℂ) :
    (x, y) ∈ Γ.complexPoints ↔ equation Γ x y = 0 := by
  cases Γ <;> simp [equation, LineOrCircle.complexPoints, sub_eq_zero]

/-! ### The curve of a point with coordinates in a field of transcendence degree one -/

/-- A point `(x, y)` with coordinates in an algebraically closed field of transcendence degree one,
not both algebraic, gives an irreducible curve on the distance variety of noncollinear anchors.
This curve lies over a line or circle exactly if `(x, y)` satisfies its equation. -/
theorem exists_curve_through {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (tr : Algebra.trdeg ℂ K ≤ 1) (P : Fin n → ℂ) (hA : ¬ Collinear ℝ (Set.range P)) (x y : K)
    (nc : ¬ (IsAlgebraic ℂ x ∧ IsAlgebraic ℂ y)) :
    ∃ Z : AffineCurve n, Z.points ⊆ distanceVariety P ∧
      ∀ Γ : LineOrCircle, LiesOver P Z.points Γ.complexPoints ↔ equation Γ x y = 0 := by
  -- the distances of `(x, y)` from the anchors
  choose r lift using fun i => IsAlgClosed.exists_pow_nat_eq
    ((x - algebraMap ℂ K (P i).re) ^ 2 + (y - algebraMap ℂ K (P i).im) ^ 2) two_pos
  obtain ⟨X', Y', coord⟩ := exists_coordinates P hA
  obtain ⟨hX, hY⟩ := coord K x y r lift
  have tc : ∃ i, Transcendental ℂ (r i) := by
    by_contra! h
    have alg (i : Fin n) : IsAlgebraic ℂ (r i) := not_not.mp (h i)
    exact nc ⟨hX ▸ isAlgebraic_aeval alg X', hY ▸ isAlgebraic_aeval alg Y'⟩
  obtain ⟨Z, ker, -⟩ := AffineCurve.exists_of_generators r tr tc
  -- a polynomial vanishes on the curve exactly if it vanishes at `r`, by the Nullstellensatz
  have key (f : MvPolynomial (Fin n) ℂ) : aeval r f = 0 ↔ ∀ ρ ∈ Z.points, aeval ρ f = 0 := by
    rw [← ker f]
    exact (Ideal.ext_iff.mp (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Z.ideal) f).symm
  have points (ρ : Fin n → ℂ) (hρ : ρ ∈ Z.points) :
      HasDistances P (aeval ρ X') (aeval ρ Y') ρ := by
    intro i
    have h := (key (X i ^ 2 - ((X' - C ((P i).re : ℂ)) ^ 2 + (Y' - C ((P i).im : ℂ)) ^ 2))).mp
      (by simp [hX, hY, lift i]) ρ hρ
    simpa [sub_eq_zero] using h
  refine ⟨Z, fun ρ hρ => ⟨_, _, points ρ hρ⟩, fun Γ => ?_⟩
  have eqn : equation Γ x y = 0 ↔ ∀ ρ ∈ Z.points, equation Γ (aeval ρ X') (aeval ρ Y') = 0 := by
    simpa only [map_equation, hX, hY] using key (equation Γ X' Y')
  rw [eqn]
  constructor
  · intro h ρ hρ
    exact (mem_complexPoints Γ _ _).mp (h ρ hρ _ _ (points ρ hρ))
  · intro h ρ hρ x₀ y₀ hr
    obtain ⟨rfl, rfl⟩ := coord ℂ x₀ y₀ ρ hr
    exact (mem_complexPoints Γ _ _).mpr (h ρ hρ)

/-- The unit normal of a line satisfies `u₁² + u₂² = 1`. -/
theorem normal_sq {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at h
  linear_combination -h

/-- Every line or circle has a point with coordinates in `K` that are not both algebraic. -/
theorem exists_point_on (Γ : LineOrCircle) {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    {s : K} (hs : Transcendental ℂ s) :
    ∃ x y : K, ¬ (IsAlgebraic ℂ x ∧ IsAlgebraic ℂ y) ∧ equation Γ x y = 0 := by
  cases Γ with
  | line u g hu =>
    -- the foot of the normal plus `s` times the direction of the line
    have h1 : algebraMap ℂ K u.re ^ 2 + algebraMap ℂ K u.im ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => algebraMap ℂ K t) (normal_sq hu)
      simpa using h
    refine ⟨algebraMap ℂ K g * algebraMap ℂ K u.re - s * algebraMap ℂ K u.im,
      algebraMap ℂ K g * algebraMap ℂ K u.im + s * algebraMap ℂ K u.re, ?_, ?_⟩
    · rintro ⟨hx, hy⟩
      refine hs ?_
      have h := ((isAlgebraic_algebraMap (A := K) (u.re : ℂ)).mul hy).sub
        ((isAlgebraic_algebraMap (A := K) (u.im : ℂ)).mul hx)
      have e : algebraMap ℂ K u.re * (algebraMap ℂ K g * algebraMap ℂ K u.im +
          s * algebraMap ℂ K u.re) - algebraMap ℂ K u.im * (algebraMap ℂ K g *
          algebraMap ℂ K u.re - s * algebraMap ℂ K u.im) = s := by
        linear_combination s * h1
      rwa [e] at h
    · simp only [equation]
      linear_combination algebraMap ℂ K g * h1
  | circle c R hR =>
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap ℂ K R ^ 2 - (s - algebraMap ℂ K c.re) ^ 2) two_pos
    refine ⟨s, algebraMap ℂ K c.im + t, fun h => hs h.1, ?_⟩
    simp only [equation]
    linear_combination ht

end Examples

/-! ### The main theorems -/

/-- Over every line and over every circle there is an irreducible curve on the distance variety of
noncollinear anchors. -/
theorem exists_curve_over (P : Fin n → ℂ) (hA : ¬ Collinear ℝ (Set.range P)) (Γ : LineOrCircle) :
    ∃ Z : AffineCurve n, Z.points ⊆ distanceVariety P ∧
      LiesOver P Z.points Γ.complexPoints := by
  obtain ⟨K, _, _, s, _, tr, hs⟩ := Examples.exists_variable
  obtain ⟨x, y, nc, h⟩ := Examples.exists_point_on Γ hs
  obtain ⟨Z, hZ, lies_iff⟩ := Examples.exists_curve_through tr P hA x y nc
  exact ⟨Z, hZ, (lies_iff Γ).mpr h⟩

namespace Examples

/-- A line that contains none of at least eight distinct anchors is not adapted to them. -/
theorem not_adapted_line (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P) (u : ℂ) (g : ℝ)
    (hu : ‖u‖ = 1) (h : ∀ i, P i ∉ (LineOrCircle.line u g hu).points) :
    ¬ (LineOrCircle.line u g hu).Adapted (Set.range P) := by
  rintro ⟨p, q, sub⟩
  have sub' : Set.range P ⊆ {p, (LineOrCircle.line u g hu).mirror p, q,
      (LineOrCircle.line u g hu).mirror q} := by
    rintro _ ⟨i, rfl⟩
    exact sub ⟨⟨i, rfl⟩, h i⟩
  have le := Set.ncard_le_ncard sub' (Set.toFinite _)
  rw [Set.ncard_range_of_injective hP, Nat.card_eq_fintype_card, Fintype.card_fin] at le
  have h1 := Set.ncard_insert_le p {(LineOrCircle.line u g hu).mirror p, q,
    (LineOrCircle.line u g hu).mirror q}
  have h2 := Set.ncard_insert_le ((LineOrCircle.line u g hu).mirror p)
    {q, (LineOrCircle.line u g hu).mirror q}
  have h3 := Set.ncard_insert_le q {(LineOrCircle.line u g hu).mirror q}
  have h4 := Set.ncard_singleton ((LineOrCircle.line u g hu).mirror q)
  omega

end Examples

/-- For at least eight distinct noncollinear anchors some irreducible curve on the distance
variety has genus at least two. Such a curve lies over a vertical line that contains no anchor. -/
theorem exists_curve_of_higher_genus (hn : 8 ≤ n) (P : Fin n → ℂ) (hP : Function.Injective P)
    (hA : ¬ Collinear ℝ (Set.range P)) :
    ∃ Z : AffineCurve n, Z.points ⊆ distanceVariety P ∧ 1 < Z.geometricGenus := by
  obtain ⟨K, _, _, s, _, tr, hs⟩ := Examples.exists_variable
  -- the vertical line `x = g` contains no anchor; the curve belongs to its point `(g, s)`
  obtain ⟨g, hg⟩ := (Set.finite_range fun i => (P i).re).exists_notMem
  obtain ⟨Z, hZ, lies_iff⟩ :=
    Examples.exists_curve_through tr P hA (algebraMap ℂ K g) s (fun h => hs h.2)
  refine ⟨Z, hZ, ?_⟩
  by_contra! low
  obtain ⟨Γ, ad, lies⟩ := (genus_le_one_iff_liesOver hn P hP hA Z hZ).mp low
  -- so `(g, s)` satisfies the equation of an adapted line or circle
  have eqn := (lies_iff Γ).mp lies
  cases Γ with
  | line u d hu =>
    simp only [Examples.equation] at eqn
    -- the coefficient of `s` vanishes, so this line is vertical
    have hu2 : u.im = 0 := by
      by_contra ne
      refine hs ?_
      have h : s = algebraMap ℂ K ((d - u.re * g) / u.im) := by
        have ne' : algebraMap ℂ K u.im ≠ 0 := by simpa using ne
        rw [map_div₀, eq_div_iff ne', map_sub, map_mul]
        linear_combination eqn
      rw [h]
      exact isAlgebraic_algebraMap _
    have hu1 : u.re ≠ 0 := by
      intro h
      have := Examples.normal_sq hu
      simp [h, hu2] at this
    have hd : u.re * g = d := by
      have h : algebraMap ℂ K (u.re * g) = algebraMap ℂ K d := by
        rw [map_mul]
        simp only [hu2, Complex.ofReal_zero, map_zero, zero_mul, add_zero] at eqn
        linear_combination eqn
      exact_mod_cast (algebraMap ℂ K).injective h
    -- hence it is the line `x = g` and contains no anchor
    refine Examples.not_adapted_line hn P hP u d hu (fun i hi => hg ⟨i, ?_⟩) ad
    have h : u.re * (P i).re = d := by simpa [LineOrCircle.points, hu2] using hi
    exact mul_left_cancel₀ hu1 (h.trans hd.symm)
  | circle c R hR =>
    -- the equation of a circle is quadratic in `s` with leading coefficient one
    simp only [Examples.equation] at eqn
    refine hs ?_
    have h : (s - algebraMap ℂ K c.im) ^ 2 =
        algebraMap ℂ K ((R : ℂ) ^ 2 - ((g : ℂ) - c.re) ^ 2) := by
      simp only [map_sub, map_pow]
      linear_combination eqn
    have h2 : IsAlgebraic ℂ (s - algebraMap ℂ K c.im) :=
      .of_pow two_pos (h ▸ isAlgebraic_algebraMap _)
    simpa using h2.add (isAlgebraic_algebraMap (A := K) (c.im : ℂ))

namespace Examples

/-- The real parts of the anchors `0, 1, 2, 3, 4, 5, I, -I`. -/
def realPart : Fin 8 → ℤ := ![0, 1, 2, 3, 4, 5, 0, 0]

/-- The imaginary parts of the anchors `0, 1, 2, 3, 4, 5, I, -I`. -/
def imagPart : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, -1]

/-- The anchors `0, 1, 2, 3, 4, 5, I, -I`. -/
def anchors (i : Fin 8) : ℂ := ⟨realPart i, imagPart i⟩

/-- The eight anchors are distinct. -/
theorem anchors_injective : Function.Injective anchors := by
  have key : ∀ i j, realPart i = realPart j → imagPart i = imagPart j → i = j := by decide
  intro i j h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [anchors, Int.cast_inj] at h1 h2
  exact key i j h1 h2

/-- The anchors `0`, `1` and `I` do not lie on a line. -/
theorem anchors_not_collinear : ¬ Collinear ℝ (Set.range anchors) := by
  rw [collinear_iff_of_mem (Set.mem_range_self 0)]
  rintro ⟨v, hv⟩
  obtain ⟨a, ha⟩ := hv _ (Set.mem_range_self 1)
  obtain ⟨b, hb⟩ := hv _ (Set.mem_range_self 6)
  have a1 : 1 = a * v.re := by simpa [anchors, realPart] using congrArg Complex.re ha
  have a2 : 0 = a * v.im := by simpa [anchors, imagPart] using congrArg Complex.im ha
  have b1 : 0 = b * v.re := by simpa [anchors, realPart] using congrArg Complex.re hb
  have b2 : 1 = b * v.im := by simpa [anchors, imagPart] using congrArg Complex.im hb
  have h : (1 : ℝ) * 1 = 0 * 0 := by
    nth_rewrite 1 [a1]
    nth_rewrite 1 [b2]
    nth_rewrite 1 [a2]
    nth_rewrite 1 [b1]
    ring
  norm_num at h

/-- The real axis. -/
def realAxis : LineOrCircle := .line Complex.I 0 Complex.norm_I

/-- The mirror image of `I` in the real axis is `-I`. -/
theorem mirror_realAxis_I : realAxis.mirror Complex.I = -Complex.I := by
  have h : ((starRingEnd ℂ) Complex.I * Complex.I).re - 0 = 1 := by simp
  change Complex.I - 2 * ((((starRingEnd ℂ) Complex.I * Complex.I).re - 0 : ℝ) : ℂ) * Complex.I = _
  rw [h, Complex.ofReal_one]
  ring

/-- The anchors off the real axis are `I` and its mirror image `-I`. -/
theorem adapted_realAxis : realAxis.Adapted (Set.range anchors) := by
  refine ⟨Complex.I, Complex.I, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  have key : ∀ i, imagPart i = 0 ∨ (realPart i = 0 ∧ imagPart i = 1) ∨
      (realPart i = 0 ∧ imagPart i = -1) := by decide
  rcases key i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (by simp [LineOrCircle.points, anchors, h]) hi
  · exact .inl (Complex.ext (by simp [anchors, h1]) (by simp [anchors, h2]))
  · refine .inr (.inl ?_)
    change anchors i = realAxis.mirror Complex.I
    rw [mirror_realAxis_I]
    exact Complex.ext (by simp [anchors, h1]) (by simp [anchors, h2])

end Examples

/-- There are eight distinct noncollinear anchors whose distance variety contains an irreducible
curve of genus at most one: the anchors `0, 1, 2, 3, 4, 5, I, -I` and a curve over the real
axis. -/
theorem exists_noncollinear_with_low_genus :
    ∃ P : Fin 8 → ℂ, Function.Injective P ∧ ¬ Collinear ℝ (Set.range P) ∧
      ∃ Z : AffineCurve 8, Z.points ⊆ distanceVariety P ∧ Z.geometricGenus ≤ 1 := by
  refine ⟨Examples.anchors, Examples.anchors_injective, Examples.anchors_not_collinear, ?_⟩
  obtain ⟨Z, hZ, lies⟩ :=
    exists_curve_over Examples.anchors Examples.anchors_not_collinear Examples.realAxis
  exact ⟨Z, hZ, (genus_le_one_iff_liesOver le_rfl _ Examples.anchors_injective
    Examples.anchors_not_collinear Z hZ).mpr
      ⟨Examples.realAxis, Examples.adapted_realAxis, lies⟩⟩

end DistanceCurves
