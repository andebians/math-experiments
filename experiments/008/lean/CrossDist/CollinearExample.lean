/-
Example 7.3 of the note: for the three collinear anchors `(0, 1)`, `(0, 5)`, `(0, 7)` infinitely
many points of the `x`-axis are at rational distance from all three anchors, although the anchors
lie in three different pairs of mirror images with respect to the `x`-axis.  So part (a) of
Theorem 1.3 of the note does not extend to anchors on a line.
-/
import CrossDist.Basic

set_option autoImplicit false

namespace CrossDist

/-!
### Auxiliary statements

We look at rational triples `(s, x, t)` with `x² - s² = 24` and `t² - x² = 24`, for instance
`(1, 5, 7)`.  From such a triple one gets the new triple
`((x⁴ - 48x² - 576) / (2sxt), (x⁴ + 576) / (2sxt), (x⁴ + 48x² - 576) / (2sxt))`, and the `2`-adic
valuation of the middle entry drops by one, if it was `≤ 0`.  Hence there are infinitely many
triples.  If `s² < 1`, then the first entry `s'` of the new triple satisfies `s'² ≥ 1`; for a
triple with `s² ≥ 1` the real number `ξ = √(x² - 25)` satisfies `ξ² + 1 = s²`, `ξ² + 25 = x²`,
`ξ² + 49 = t²`.
-/

private theorem collinearEx_val24 : padicValRat 2 (24 : ℚ) = 3 := by
  have h : (24 : ℚ) = ((2 : ℕ) : ℚ) ^ 3 * ((3 : ℕ) : ℚ) := by norm_num
  rw [h, padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
    padicValRat.self (by norm_num), padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

private theorem collinearEx_val576 : padicValRat 2 (576 : ℚ) = 6 := by
  have h : (576 : ℚ) = ((2 : ℕ) : ℚ) ^ 6 * ((9 : ℕ) : ℚ) := by norm_num
  rw [h, padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
    padicValRat.self (by norm_num), padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

private theorem collinearEx_val2 : padicValRat 2 (2 : ℚ) = 1 := by
  have h : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [h, padicValRat.self (by norm_num)]

private theorem collinearEx_val5 : padicValRat 2 (5 : ℚ) = 0 := by
  have h : (5 : ℚ) = ((5 : ℕ) : ℚ) := by norm_num
  rw [h, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- No rational number has square `24` (the `2`-adic valuation of `24` is odd). -/
private theorem collinearEx_sq_ne (x : ℚ) : x ^ 2 ≠ 24 := by
  intro h
  have h1 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.pow]; norm_num
  rw [h, collinearEx_val24] at h1
  omega

/-- The entries of a triple are different from zero. -/
private theorem collinearEx_ne (s x t : ℚ) (h1 : x ^ 2 - s ^ 2 = 24) (h2 : t ^ 2 - x ^ 2 = 24) :
    s ≠ 0 ∧ x ≠ 0 ∧ t ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact collinearEx_sq_ne x (by linarith)
  · rintro rfl
    nlinarith [sq_nonneg s]
  · rintro rfl
    nlinarith [sq_nonneg x]

/-- The duplication step: from a triple `(s, x, t)` with `x² - s² = 24`, `t² - x² = 24` and
`v₂(x) ≤ 0` one gets a triple `(s', x', t')` with `v₂(x') = v₂(x) - 1`, and `s'² ≥ 1` if
`s² < 1`. -/
private theorem collinearEx_step (s x t : ℚ) (h1 : x ^ 2 - s ^ 2 = 24) (h2 : t ^ 2 - x ^ 2 = 24)
    (hv : padicValRat 2 x ≤ 0) :
    ∃ s' x' t' : ℚ, x' ^ 2 - s' ^ 2 = 24 ∧ t' ^ 2 - x' ^ 2 = 24 ∧
      padicValRat 2 x' = padicValRat 2 x - 1 ∧ (s ^ 2 < 1 → 1 ≤ s' ^ 2) := by
  obtain ⟨hs, hx, ht⟩ := collinearEx_ne s x t h1 h2
  have hD : 2 * s * x * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs) hx) ht
  refine ⟨(x ^ 4 - 48 * x ^ 2 - 576) / (2 * s * x * t), (x ^ 4 + 576) / (2 * s * x * t),
    (x ^ 4 + 48 * x ^ 2 - 576) / (2 * s * x * t), ?_, ?_, ?_, ?_⟩
  · -- `x'² - s'² = 24`
    rw [div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero 2 hD)]
    linear_combination (96 * x ^ 2 * (x ^ 2 + 24)) * h1 - (96 * x ^ 2 * s ^ 2) * h2
  · -- `t'² - x'² = 24`
    rw [div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero 2 hD)]
    linear_combination (96 * x ^ 2 * (x ^ 2 + 24)) * h1 - (96 * x ^ 2 * s ^ 2) * h2
  · -- the `2`-adic valuation of `x'`
    have hx2 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
      rw [padicValRat.pow]; norm_num
    have hx4 : padicValRat 2 (x ^ 4) = 4 * padicValRat 2 x := by
      rw [padicValRat.pow]; norm_num
    have hs2 : padicValRat 2 (s ^ 2) = 2 * padicValRat 2 x := by
      have e : s ^ 2 = x ^ 2 + (-24) := by linarith
      rw [e, padicValRat.add_eq_of_lt (by rw [← e]; exact pow_ne_zero 2 hs) (pow_ne_zero 2 hx)
        (by norm_num) (by rw [padicValRat.neg, collinearEx_val24, hx2]; omega), hx2]
    have ht2 : padicValRat 2 (t ^ 2) = 2 * padicValRat 2 x := by
      have e : t ^ 2 = x ^ 2 + 24 := by linarith
      rw [e, padicValRat.add_eq_of_lt (by rw [← e]; exact pow_ne_zero 2 ht) (pow_ne_zero 2 hx)
        (by norm_num) (by rw [collinearEx_val24, hx2]; omega), hx2]
    have hs' : padicValRat 2 s = padicValRat 2 x := by
      have : padicValRat 2 (s ^ 2) = 2 * padicValRat 2 s := by rw [padicValRat.pow]; norm_num
      omega
    have ht' : padicValRat 2 t = padicValRat 2 x := by
      have : padicValRat 2 (t ^ 2) = 2 * padicValRat 2 t := by rw [padicValRat.pow]; norm_num
      omega
    have hnum : padicValRat 2 (x ^ 4 + 576) = 4 * padicValRat 2 x := by
      rw [padicValRat.add_eq_of_lt (by positivity) (pow_ne_zero 4 hx) (by norm_num)
        (by rw [collinearEx_val576, hx4]; omega), hx4]
    rw [padicValRat.div (by positivity) hD, hnum,
      padicValRat.mul (mul_ne_zero (mul_ne_zero two_ne_zero hs) hx) ht,
      padicValRat.mul (mul_ne_zero two_ne_zero hs) hx, padicValRat.mul two_ne_zero hs,
      collinearEx_val2, hs', ht']
    ring
  · -- the size of `s'`
    intro hlt
    have hx2 : x ^ 2 = s ^ 2 + 24 := by linarith
    have ht2 : t ^ 2 = s ^ 2 + 48 := by linarith
    have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
    have hDpos : 0 < (2 * s * x * t) ^ 2 := by positivity
    rw [div_pow, le_div_iff₀ hDpos]
    have hB : x ^ 4 - 48 * x ^ 2 - 576 = (s ^ 2) ^ 2 - 1152 := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this, hx2]; ring
    have hB' : (s ^ 2) ^ 2 < 1 := by nlinarith
    have hD2 : (2 * s * x * t) ^ 2 = 4 * s ^ 2 * (s ^ 2 + 24) * (s ^ 2 + 48) := by
      rw [← hx2, ← ht2]; ring
    rw [hB, hD2]
    have h3 : 4 * s ^ 2 * (s ^ 2 + 24) * (s ^ 2 + 48) ≤ 4 * 1 * 25 * 49 := by
      gcongr <;> linarith
    have h4 : (0 : ℚ) ≤ (1 - (s ^ 2) ^ 2) * (2303 - (s ^ 2) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- For every `n` there is a triple whose middle entry has `2`-adic valuation `-n`. -/
private theorem collinearEx_exists (n : ℕ) :
    ∃ s x t : ℚ, x ^ 2 - s ^ 2 = 24 ∧ t ^ 2 - x ^ 2 = 24 ∧ padicValRat 2 x = -(n : ℤ) := by
  induction n with
  | zero => exact ⟨1, 5, 7, by norm_num, by norm_num, by simpa using collinearEx_val5⟩
  | succ n ih =>
    obtain ⟨s, x, t, h1, h2, hv⟩ := ih
    obtain ⟨s', x', t', h1', h2', hv', -⟩ := collinearEx_step s x t h1 h2 (by omega)
    exact ⟨s', x', t', h1', h2', by rw [hv', hv]; push_cast; ring⟩

/-- For every `n` there is a triple with `s² ≥ 1` whose middle entry has `2`-adic valuation at
most `-n`. -/
private theorem collinearEx_exists_large (n : ℕ) :
    ∃ s x t : ℚ, x ^ 2 - s ^ 2 = 24 ∧ t ^ 2 - x ^ 2 = 24 ∧ padicValRat 2 x ≤ -(n : ℤ) ∧
      1 ≤ s ^ 2 := by
  obtain ⟨s, x, t, h1, h2, hv⟩ := collinearEx_exists n
  by_cases hs : 1 ≤ s ^ 2
  · exact ⟨s, x, t, h1, h2, hv.le, hs⟩
  · obtain ⟨s', x', t', h1', h2', hv', hs'⟩ := collinearEx_step s x t h1 h2 (by omega)
    exact ⟨s', x', t', h1', h2', by omega, hs' (not_le.mp hs)⟩

/-- The non-negative rational numbers `x` such that `x² - 24 = s²` and `x² + 24 = t²` with rational
numbers `s`, `t` and `s² ≥ 1`. -/
private def collinearExSet : Set ℚ :=
  {x : ℚ | 0 ≤ x ∧ ∃ s t : ℚ, x ^ 2 - s ^ 2 = 24 ∧ t ^ 2 - x ^ 2 = 24 ∧ 1 ≤ s ^ 2}

/-- The set `collinearExSet` is infinite: the `2`-adic valuations of its elements are not bounded
below. -/
private theorem collinearExSet_infinite : collinearExSet.Infinite := by
  apply Set.Infinite.of_image (padicValRat 2)
  apply Set.infinite_of_forall_exists_lt
  intro a
  obtain ⟨s, x, t, h1, h2, hv, hs⟩ := collinearEx_exists_large ((-a).toNat + 1)
  have habs : padicValRat 2 |x| = padicValRat 2 x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact padicValRat.neg x
  refine ⟨padicValRat 2 |x|, ⟨|x|, ⟨abs_nonneg x, s, t, by rw [sq_abs]; exact h1,
    by rw [sq_abs]; exact h2, hs⟩, rfl⟩, ?_⟩
  rw [habs]
  push_cast at hv
  omega

/-- Infinitely many real numbers `ξ` such that `ξ² + 1`, `ξ² + 25` and `ξ² + 49` are squares of
rational numbers. -/
theorem collinear_example_infinite :
    {ξ : ℝ | (∃ q : ℚ, Real.sqrt (ξ ^ 2 + 1) = (q : ℝ)) ∧ (∃ q : ℚ, Real.sqrt (ξ ^ 2 + 25) = (q : ℝ)) ∧
      (∃ q : ℚ, Real.sqrt (ξ ^ 2 + 49) = (q : ℝ))}.Infinite := by
  -- for `x` in `collinearExSet` the number `x² - 25` is non-negative
  have key : ∀ x s : ℚ, x ^ 2 - s ^ 2 = 24 → 1 ≤ s ^ 2 → (0 : ℝ) ≤ (x : ℝ) ^ 2 - 25 := by
    intro x s h1 hs
    have h : (25 : ℚ) ≤ x ^ 2 := by linarith
    have h' : ((25 : ℚ) : ℝ) ≤ ((x ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
    push_cast at h'
    linarith
  -- the map `x ↦ √(x² - 25)` is injective on `collinearExSet` and maps it into the set in question
  refine Set.infinite_of_injOn_mapsTo (f := fun x : ℚ => Real.sqrt ((x : ℝ) ^ 2 - 25)) ?_ ?_
    collinearExSet_infinite
  · rintro x ⟨hx0, s, t, h1, h2, hs⟩ y ⟨hy0, s', t', h1', h2', hs'⟩ hxy
    have h := (Real.sqrt_inj (key x s h1 hs) (key y s' h1' hs')).mp hxy
    have h' : x ^ 2 = y ^ 2 := by
      have : (x : ℝ) ^ 2 = (y : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    exact (sq_eq_sq₀ hx0 hy0).mp h'
  · rintro x ⟨hx0, s, t, h1, h2, hs⟩
    have hsq : Real.sqrt ((x : ℝ) ^ 2 - 25) ^ 2 = (x : ℝ) ^ 2 - 25 := Real.sq_sqrt (key x s h1 hs)
    have e1 : (x : ℝ) ^ 2 - (s : ℝ) ^ 2 = 24 := by exact_mod_cast h1
    have e2 : (t : ℝ) ^ 2 - (x : ℝ) ^ 2 = 24 := by exact_mod_cast h2
    refine ⟨⟨|s|, ?_⟩, ⟨|x|, ?_⟩, ⟨|t|, ?_⟩⟩
    · show Real.sqrt (Real.sqrt ((x : ℝ) ^ 2 - 25) ^ 2 + 1) = ((|s| : ℚ) : ℝ)
      rw [hsq, Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    · show Real.sqrt (Real.sqrt ((x : ℝ) ^ 2 - 25) ^ 2 + 25) = ((|x| : ℚ) : ℝ)
      rw [hsq, Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    · show Real.sqrt (Real.sqrt ((x : ℝ) ^ 2 - 25) ^ 2 + 49) = ((|t| : ℚ) : ℝ)
      rw [hsq, Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith

/-- The same in terms of the set `ratDistPoints` of the package: infinitely many points of the
`x`-axis are at rational distance from the anchors `(0, 1)`, `(0, 5)`, `(0, 7)`. -/
theorem collinear_example_ratDistPoints :
    (ratDistPoints (n := 3) ![0, 0, 0] ![1, 5, 7] ∩ {P : ℝ × ℝ | P.2 = 0}).Infinite := by
  -- the map `ξ ↦ (ξ, 0)` is injective and maps the set of `collinear_example_infinite` into the
  -- set in question
  refine Set.infinite_of_injOn_mapsTo (f := fun ξ : ℝ => ((ξ, 0) : ℝ × ℝ)) ?_ ?_
    collinear_example_infinite
  · intro ξ _ η _ h
    exact congrArg Prod.fst h
  · rintro ξ ⟨⟨q1, h1⟩, ⟨q2, h2⟩, ⟨q3, h3⟩⟩
    refine ⟨?_, rfl⟩
    intro i
    fin_cases i
    · exact ⟨q1, by rw [← h1]; norm_num⟩
    · exact ⟨q2, by rw [← h2]; norm_num⟩
    · exact ⟨q3, by rw [← h3]; norm_num⟩

end CrossDist
