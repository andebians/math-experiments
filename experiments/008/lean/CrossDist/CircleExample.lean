/-
Example 7.2 of the note: two infinite subsets of a circle such that all distances between the two
sets are rational, while no two different points of the same set are at rational distance.
-/
import Mathlib

set_option autoImplicit false

namespace CrossDist

/-- The set `A_D = { (√D x + i y)² / 2 : x, y ∈ ℚ, D x² + y² = 1 }`. -/
def circleSetA (D : ℕ) : Set ℂ :=
  {ζ | ∃ x y : ℚ, (D : ℚ) * x ^ 2 + y ^ 2 = 1 ∧
    ζ = (1 / 2 : ℂ) * (((Real.sqrt D : ℝ) : ℂ) * (x : ℂ) + Complex.I * (y : ℂ)) ^ 2}

/-- The set `B_D = { (p + i √D q)² / 2 : p, q ∈ ℚ, p² + D q² = 1 }`. -/
def circleSetB (D : ℕ) : Set ℂ :=
  {ζ | ∃ p q : ℚ, p ^ 2 + (D : ℚ) * q ^ 2 = 1 ∧
    ζ = (1 / 2 : ℂ) * ((p : ℂ) + Complex.I * ((Real.sqrt D : ℝ) : ℂ) * (q : ℂ)) ^ 2}

/-!
### Auxiliary lemmas

All points of both sets have the form `(a + i b)² / 2` with real `a`, `b` and `a² + b² = 1`.
For two such points the distance is `|a d - b c|` (`circleSet_dist_eq`); everything else is
derived from this identity, from the irrationality of `√D`, and from an explicit rational
parametrisation of the conic `D x² + y² = 1`.
-/

/-- The point `(a + i b)² / 2` in coordinates. -/
private lemma circleSet_point_eq (a b : ℝ) :
    (1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2 = ⟨(a ^ 2 - b ^ 2) / 2, a * b⟩ := by
  rw [Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination ((b : ℂ) ^ 2 / 2) * Complex.I_sq

/-- The point `(a + i b)² / 2` has norm `1 / 2` if `a² + b² = 1`. -/
private lemma circleSet_norm_eq (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖(1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2‖ = 1 / 2 := by
  rw [norm_mul, norm_pow, Complex.sq_norm, mul_comm Complex.I, Complex.normSq_add_mul_I, h]
  norm_num

/-- Key identity: for unit vectors `(a, b)` and `(c, d)`, the distance between the points
`(a + i b)² / 2` and `(c + i d)² / 2` is `|a d - b c|`. -/
private lemma circleSet_dist_eq (a b c d : ℝ) (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) :
    dist ((1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2)
      ((1 / 2 : ℂ) * ((c : ℂ) + Complex.I * (d : ℂ)) ^ 2) = |a * d - b * c| := by
  rw [circleSet_point_eq, circleSet_point_eq, Complex.dist_mk, ← Real.sqrt_sq_eq_abs]
  congr 1
  linear_combination ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 4) * h1 -
    ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 4) * h2

/-- `|s v| = s |v|` for `s ≥ 0`, in a form convenient for rewriting. -/
private lemma circleSet_abs_eq {s u v : ℝ} (hs : 0 ≤ s) (h : u = s * v) : |u| = s * |v| := by
  rw [h, abs_mul, abs_of_nonneg hs]

/-- The points of `A_D` in the form `(a + i b)² / 2` with real `a`, `b`. -/
private lemma circleSetA_point (D : ℕ) (x y : ℚ) :
    (1 / 2 : ℂ) * (((Real.sqrt D : ℝ) : ℂ) * (x : ℂ) + Complex.I * (y : ℂ)) ^ 2 =
      (1 / 2 : ℂ) * (((Real.sqrt D * (x : ℝ) : ℝ) : ℂ) + Complex.I * ((y : ℝ) : ℂ)) ^ 2 := by
  push_cast
  ring

/-- The points of `B_D` in the form `(a + i b)² / 2` with real `a`, `b`. -/
private lemma circleSetB_point (D : ℕ) (p q : ℚ) :
    (1 / 2 : ℂ) * ((p : ℂ) + Complex.I * ((Real.sqrt D : ℝ) : ℂ) * (q : ℂ)) ^ 2 =
      (1 / 2 : ℂ) * (((p : ℝ) : ℂ) + Complex.I * ((Real.sqrt D * (q : ℝ) : ℝ) : ℂ)) ^ 2 := by
  push_cast
  ring

/-- The vector `(√D x, y)` is a unit vector if `D x² + y² = 1`. -/
private lemma circleSetA_unit (D : ℕ) {x y : ℚ} (h : (D : ℚ) * x ^ 2 + y ^ 2 = 1) :
    (Real.sqrt D * (x : ℝ)) ^ 2 + (y : ℝ) ^ 2 = 1 := by
  have h' : (D : ℝ) * (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = 1 := by exact_mod_cast h
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
  exact h'

/-- The vector `(p, √D q)` is a unit vector if `p² + D q² = 1`. -/
private lemma circleSetB_unit (D : ℕ) {p q : ℚ} (h : p ^ 2 + (D : ℚ) * q ^ 2 = 1) :
    (p : ℝ) ^ 2 + (Real.sqrt D * (q : ℝ)) ^ 2 = 1 := by
  have h' : (p : ℝ) ^ 2 + (D : ℝ) * (q : ℝ) ^ 2 = 1 := by exact_mod_cast h
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
  exact h'

/-- Distances inside `A_D`: the points with parameters `(x, y)` and `(x', y')` are at distance
`√D |x y' - y x'|`. -/
private lemma circleSetA_dist (D : ℕ) {x y x' y' : ℚ} (h : (D : ℚ) * x ^ 2 + y ^ 2 = 1)
    (h' : (D : ℚ) * x' ^ 2 + y' ^ 2 = 1) :
    dist ((1 / 2 : ℂ) * (((Real.sqrt D : ℝ) : ℂ) * (x : ℂ) + Complex.I * (y : ℂ)) ^ 2)
      ((1 / 2 : ℂ) * (((Real.sqrt D : ℝ) : ℂ) * (x' : ℂ) + Complex.I * (y' : ℂ)) ^ 2) =
      Real.sqrt D * ((|x * y' - y * x'| : ℚ) : ℝ) := by
  rw [circleSetA_point, circleSetA_point,
    circleSet_dist_eq _ _ _ _ (circleSetA_unit D h) (circleSetA_unit D h'), Rat.cast_abs]
  refine circleSet_abs_eq (Real.sqrt_nonneg _) ?_
  push_cast
  ring

/-- Distances inside `B_D`: the points with parameters `(p, q)` and `(p', q')` are at distance
`√D |p q' - q p'|`. -/
private lemma circleSetB_dist (D : ℕ) {p q p' q' : ℚ} (h : p ^ 2 + (D : ℚ) * q ^ 2 = 1)
    (h' : p' ^ 2 + (D : ℚ) * q' ^ 2 = 1) :
    dist ((1 / 2 : ℂ) * ((p : ℂ) + Complex.I * ((Real.sqrt D : ℝ) : ℂ) * (q : ℂ)) ^ 2)
      ((1 / 2 : ℂ) * ((p' : ℂ) + Complex.I * ((Real.sqrt D : ℝ) : ℂ) * (q' : ℂ)) ^ 2) =
      Real.sqrt D * ((|p * q' - q * p'| : ℚ) : ℝ) := by
  rw [circleSetB_point, circleSetB_point,
    circleSet_dist_eq _ _ _ _ (circleSetB_unit D h) (circleSetB_unit D h'), Rat.cast_abs]
  refine circleSet_abs_eq (Real.sqrt_nonneg _) ?_
  push_cast
  ring

/-- The square root of a squarefree natural number `D ≥ 2` is irrational. -/
private lemma circleSet_irrational_sqrt {D : ℕ} (hD : Squarefree D) (hD2 : 2 ≤ D) :
    Irrational (Real.sqrt D) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨k, hk⟩
  have hk1 : k = 1 := Nat.isUnit_iff.mp (hD k (dvd_of_eq hk.symm))
  subst hk1
  omega

/-- If `√D` is irrational and `D u² = v²` with rational `u`, `v`, then `u = 0`. -/
private lemma circleSet_eq_zero_of_mul_sq_eq_sq {D : ℕ} (hirr : Irrational (Real.sqrt D))
    {u v : ℚ} (h : (D : ℚ) * u ^ 2 = v ^ 2) : u = 0 := by
  by_contra hu
  apply hirr
  refine ⟨|v / u|, ?_⟩
  have h1 : (D : ℚ) = (v / u) ^ 2 := by
    field_simp
    linarith
  have h2 : (D : ℝ) = ((v / u : ℚ) : ℝ) ^ 2 := by exact_mod_cast h1
  rw [h2, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- A rational parametrisation of the conic `D x² + y² = 1`. -/
private lemma circleSet_param (D : ℕ) (hD : 1 ≤ D) (m : ℕ) :
    (D : ℚ) * (-2 * m / (D + m ^ 2)) ^ 2 + ((D - m ^ 2) / (D + m ^ 2)) ^ 2 = 1 := by
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℚ) < (D : ℚ) + (m : ℚ) ^ 2 := by positivity
  field_simp
  ring

/-- The same parametrisation for the conic `p² + D q² = 1`. -/
private lemma circleSet_param' (D : ℕ) (hD : 1 ≤ D) (m : ℕ) :
    ((D - m ^ 2) / (D + m ^ 2)) ^ 2 + (D : ℚ) * (-2 * m / (D + m ^ 2)) ^ 2 = 1 := by
  rw [add_comm]
  exact circleSet_param D hD m

/-- Different parameters give non-proportional points of the conic: the determinant of the
points with parameters `m` and `m'` is `2 (m' - m) (D + m m') / ((D + m²) (D + m'²))`. -/
private lemma circleSet_param_cross (D : ℕ) (hD : 1 ≤ D) (m m' : ℕ)
    (h : (-2 * (m : ℚ) / (D + m ^ 2)) * ((D - (m' : ℚ) ^ 2) / (D + m' ^ 2)) -
      ((D - (m : ℚ) ^ 2) / (D + m ^ 2)) * (-2 * (m' : ℚ) / (D + m' ^ 2)) = 0) : m = m' := by
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℚ) < (D : ℚ) + (m : ℚ) ^ 2 := by positivity
  have hpos' : (0 : ℚ) < (D : ℚ) + (m' : ℚ) ^ 2 := by positivity
  have key : (-2 * (m : ℚ) / (D + m ^ 2)) * ((D - (m' : ℚ) ^ 2) / (D + m' ^ 2)) -
      ((D - (m : ℚ) ^ 2) / (D + m ^ 2)) * (-2 * (m' : ℚ) / (D + m' ^ 2)) =
      2 * ((m' : ℚ) - m) * (D + m * m') / ((D + m ^ 2) * (D + m' ^ 2)) := by
    field_simp
    ring
  rw [key, div_eq_zero_iff] at h
  rcases h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have h' : (m' : ℚ) = m := by linarith
      exact_mod_cast h'.symm
    · have hpos'' : (0 : ℚ) < (D : ℚ) + m * m' := by positivity
      exact absurd h hpos''.ne'
  · exact absurd h (by positivity)

variable (D : ℕ)

/-- Both sets lie on the circle of radius `1 / 2` about the origin. -/
theorem circleSetA_subset_sphere : circleSetA D ⊆ Metric.sphere (0 : ℂ) (1 / 2) := by
  rintro ζ ⟨x, y, h, rfl⟩
  rw [mem_sphere_iff_norm, sub_zero, circleSetA_point]
  exact circleSet_norm_eq _ _ (circleSetA_unit D h)

theorem circleSetB_subset_sphere : circleSetB D ⊆ Metric.sphere (0 : ℂ) (1 / 2) := by
  rintro ζ ⟨p, q, h, rfl⟩
  rw [mem_sphere_iff_norm, sub_zero, circleSetB_point]
  exact circleSet_norm_eq _ _ (circleSetB_unit D h)

/-- All distances between the two sets are rational. -/
theorem dist_circleSetA_circleSetB_rational {a b : ℂ} (ha : a ∈ circleSetA D)
    (hb : b ∈ circleSetB D) : ∃ r : ℚ, dist a b = (r : ℝ) := by
  obtain ⟨x, y, hxy, rfl⟩ := ha
  obtain ⟨p, q, hpq, rfl⟩ := hb
  -- the distance is `|D x q - y p|`
  refine ⟨|(D : ℚ) * x * q - y * p|, ?_⟩
  rw [circleSetA_point, circleSetB_point,
    circleSet_dist_eq _ _ _ _ (circleSetA_unit D hxy) (circleSetB_unit D hpq)]
  push_cast
  congr 1
  have hs : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
  linear_combination ((x : ℝ) * (q : ℝ)) * hs

/-- No two different points of `A_D` are at rational distance. -/
theorem dist_circleSetA_irrational (hD : Squarefree D) (hD2 : 2 ≤ D) {a a' : ℂ}
    (ha : a ∈ circleSetA D) (ha' : a' ∈ circleSetA D) (hne : a ≠ a') : Irrational (dist a a') := by
  obtain ⟨x, y, hxy, rfl⟩ := ha
  obtain ⟨x', y', hxy', rfl⟩ := ha'
  -- the distance is `√D |x y' - y x'|`, and the rational factor vanishes only if `a = a'`
  have hd := circleSetA_dist D hxy hxy'
  rw [hd]
  refine (circleSet_irrational_sqrt hD hD2).mul_ratCast ?_
  intro h0
  apply hne
  rw [← dist_eq_zero, hd, h0, Rat.cast_zero, mul_zero]

/-- No two different points of `B_D` are at rational distance. -/
theorem dist_circleSetB_irrational (hD : Squarefree D) (hD2 : 2 ≤ D) {b b' : ℂ}
    (hb : b ∈ circleSetB D) (hb' : b' ∈ circleSetB D) (hne : b ≠ b') : Irrational (dist b b') := by
  obtain ⟨p, q, hpq, rfl⟩ := hb
  obtain ⟨p', q', hpq', rfl⟩ := hb'
  -- the distance is `√D |p q' - q p'|`, and the rational factor vanishes only if `b = b'`
  have hd := circleSetB_dist D hpq hpq'
  rw [hd]
  refine (circleSet_irrational_sqrt hD hD2).mul_ratCast ?_
  intro h0
  apply hne
  rw [← dist_eq_zero, hd, h0, Rat.cast_zero, mul_zero]

/-- Both sets are infinite. -/
theorem circleSetA_infinite (hD : 1 ≤ D) : (circleSetA D).Infinite := by
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  -- the points with `(x, y) = (-2m / (D + m²), (D - m²) / (D + m²))`, `m ∈ ℕ`, are different
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (1 / 2 : ℂ) *
    (((Real.sqrt D : ℝ) : ℂ) * ((-2 * (m : ℚ) / (D + m ^ 2) : ℚ) : ℂ) +
      Complex.I * (((D - (m : ℚ) ^ 2) / (D + m ^ 2) : ℚ) : ℂ)) ^ 2) ?_ ?_
  · intro m m' hmm
    have h0 : Real.sqrt D * _ = 0 :=
      (circleSetA_dist D (circleSet_param D hD m) (circleSet_param D hD m')).symm.trans
        (dist_eq_zero.mpr hmm)
    have h1 := (mul_eq_zero.mp h0).resolve_left hsq.ne'
    exact circleSet_param_cross D hD m m' (abs_eq_zero.mp (Rat.cast_eq_zero.mp h1))
  · intro m
    exact ⟨_, _, circleSet_param D hD m, rfl⟩

theorem circleSetB_infinite (hD : 1 ≤ D) : (circleSetB D).Infinite := by
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  -- the points with `(p, q) = ((D - m²) / (D + m²), -2m / (D + m²))`, `m ∈ ℕ`, are different
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (1 / 2 : ℂ) *
    ((((D - (m : ℚ) ^ 2) / (D + m ^ 2) : ℚ) : ℂ) +
      Complex.I * ((Real.sqrt D : ℝ) : ℂ) * ((-2 * (m : ℚ) / (D + m ^ 2) : ℚ) : ℂ)) ^ 2) ?_ ?_
  · intro m m' hmm
    have h0 : Real.sqrt D * _ = 0 :=
      (circleSetB_dist D (circleSet_param' D hD m) (circleSet_param' D hD m')).symm.trans
        (dist_eq_zero.mpr hmm)
    have h1 := (mul_eq_zero.mp h0).resolve_left hsq.ne'
    have h2 := abs_eq_zero.mp (Rat.cast_eq_zero.mp h1)
    exact circleSet_param_cross D hD m m' (by linarith)
  · intro m
    exact ⟨_, _, circleSet_param' D hD m, rfl⟩

/-- The two sets are disjoint. -/
theorem circleSetA_disjoint_circleSetB (hD : Squarefree D) (hD2 : 2 ≤ D) :
    Disjoint (circleSetA D) (circleSetB D) := by
  have hirr := circleSet_irrational_sqrt hD hD2
  rw [Set.disjoint_left]
  rintro ζ ⟨x, y, hxy, rfl⟩ ⟨p, q, hpq, heq⟩
  -- compare the real parts of the two expressions for the common point
  rw [circleSetA_point, circleSetB_point, circleSet_point_eq, circleSet_point_eq] at heq
  have hre : ((Real.sqrt D * (x : ℝ)) ^ 2 - (y : ℝ) ^ 2) / 2 =
      ((p : ℝ) ^ 2 - (Real.sqrt D * (q : ℝ)) ^ 2) / 2 := congrArg Complex.re heq
  have hA := circleSetA_unit D hxy
  have hB := circleSetB_unit D hpq
  have hsD : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  simp only [mul_pow, hsD] at hre hA hB
  -- together with the two conic equations: `D x² = p²` and `D q² = y²`
  have h1 : (D : ℚ) * x ^ 2 = p ^ 2 := by
    have h : (D : ℝ) * (x : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
    exact_mod_cast h
  have h2 : (D : ℚ) * q ^ 2 = y ^ 2 := by
    have h : (D : ℝ) * (q : ℝ) ^ 2 = (y : ℝ) ^ 2 := by linarith
    exact_mod_cast h
  -- as `√D` is irrational, `x = 0` and `q = 0`; then `p² = 0` and `p² = 1`
  have hx : x = 0 := circleSet_eq_zero_of_mul_sq_eq_sq hirr h1
  have hq : q = 0 := circleSet_eq_zero_of_mul_sq_eq_sq hirr h2
  rw [hx] at h1
  rw [hq] at hpq
  have h3 : p ^ 2 = 0 := by linarith
  have h4 : p ^ 2 = 1 := by linarith
  rw [h3] at h4
  exact zero_ne_one h4

end CrossDist
