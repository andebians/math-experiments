/-
Elementary links between the steps of the proof of Theorem 1.2(a) of the note:

* the arithmetic of Lemma 4.1(i) (`genus_le_one_iff`);
* the passage from curves of bidegree `(1, 1)` to graphs of Möbius transformations, used between
  Proposition 4.5 and Lemma 4.6 (`bidegreeOneOne_zeroSet`, `bidegreeOneOne_degenerate`,
  `bidegreeOneOne_degenerate_zeroSet`);
* fidelity lemmas for the polynomials `numF`, `denF` of `CrossDist/Moebius.lean`
  (`eval_numF_div_eval_denF`, `numF_ne_zero`, `denF_ne_zero`).

This file imports Mathlib and `CrossDist/Moebius.lean` only.
-/
import CrossDist.Moebius

set_option autoImplicit false

open Polynomial
open scoped ComplexConjugate

namespace CrossDist

/-- **The arithmetic of Lemma 4.1(i) of the note.**  If the genera `gZ`, `gC` and the number `s`
of points of `Σ` satisfy the Riemann–Hurwitz relation
`2 gZ - 2 = 2 ^ k (2 gC - 2) + 2 ^ (k - 1) s` of a cover with group `(ℤ/2)^k`, `k ≥ 1`, branched
exactly over `Σ`, then `gZ ≤ 1` if and only if `4 gC + s ≤ 4`.  (The relation itself is a
hypothesis here: Riemann–Hurwitz is not available in Mathlib.) -/
theorem genus_le_one_iff {k : ℕ} (hk : 1 ≤ k) {gZ gC s : ℤ}
    (h : 2 * gZ - 2 = 2 ^ k * (2 * gC - 2) + 2 ^ (k - 1) * s) :
    gZ ≤ 1 ↔ 4 * gC + s ≤ 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpos : (0 : ℤ) < 2 ^ j := by positivity
  have h' : 2 * gZ - 2 = 2 ^ j * (4 * gC + s - 4) := by
    rw [h, Nat.add_sub_cancel]
    ring
  constructor
  · intro hg
    by_contra hc
    have h1 : 0 < 2 ^ j * (4 * gC + s - 4) := mul_pos hpos (by linarith)
    linarith
  · intro hs
    have h1 : 2 ^ j * (4 * gC + s - 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    linarith

/-- **Curves of bidegree `(1, 1)` are graphs of Möbius transformations.**  If
`p s - q r ≠ 0`, the zero set in the affine plane of the polynomial `p z w + q z + r w + s` (the
general polynomial of bidegree `(1, 1)`) is the graph of the Möbius transformation
`w = -(q z + s) / (p z + r)`. -/
theorem bidegreeOneOne_zeroSet (p q r s : ℂ) (h : p * s - q * r ≠ 0) :
    ∃ M : Mob, M.α = -q ∧ M.β = -s ∧ M.γ = p ∧ M.δ = r ∧
      {zw : ℂ × ℂ | p * zw.1 * zw.2 + q * zw.1 + r * zw.2 + s = 0} =
        {zw : ℂ × ℂ | M.γ * zw.1 + M.δ ≠ 0 ∧
          zw.2 = (M.α * zw.1 + M.β) / (M.γ * zw.1 + M.δ)} := by
  refine ⟨⟨-q, -s, p, r, fun h0 => h (by linear_combination h0)⟩, rfl, rfl, rfl, rfl, ?_⟩
  ext ⟨z, w⟩
  show p * z * w + q * z + r * w + s = 0 ↔ p * z + r ≠ 0 ∧ w = (-q * z + -s) / (p * z + r)
  constructor
  · intro hF
    have hd : p * z + r ≠ 0 := by
      intro h0
      have h1 : q * z + s = 0 := by linear_combination hF - w * h0
      exact h (by linear_combination p * h1 - q * h0)
    refine ⟨hd, ?_⟩
    rw [eq_div_iff hd]
    linear_combination hF
  · rintro ⟨hd, hw⟩
    rw [eq_div_iff hd] at hw
    linear_combination hw

/-- If `p s - q r = 0`, the polynomial `p z w + q z + r w + s` is, up to the factor `p`, the
product of a polynomial in `z` and a polynomial in `w`. -/
theorem bidegreeOneOne_degenerate (p q r s : ℂ) (h : p * s - q * r = 0) (z w : ℂ) :
    p * (p * z * w + q * z + r * w + s) = (p * z + r) * (p * w + q) := by
  linear_combination h

/-- If `p s - q r = 0` and the polynomial `p z w + q z + r w + s` is not zero, then on every
point of its zero set `z = c` or `w = d` for two fixed numbers `c`, `d`: one of the two
coordinates is constant on each component of the zero set.  Hence an irreducible curve of
bidegree `(1, 1)` on which neither coordinate is constant has `p s - q r ≠ 0`. -/
theorem bidegreeOneOne_degenerate_zeroSet (p q r s : ℂ) (h : p * s - q * r = 0)
    (h0 : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) :
    ∃ c d : ℂ, ∀ z w : ℂ, p * z * w + q * z + r * w + s = 0 → z = c ∨ w = d := by
  by_cases hp : p = 0
  · have hqr : q * r = 0 := by
      rw [hp] at h
      linear_combination -h
    by_cases hr : r = 0
    · by_cases hq : q = 0
      · have hs : s ≠ 0 := by tauto
        refine ⟨0, 0, fun z w hF => absurd ?_ hs⟩
        rw [hp, hq, hr] at hF
        simpa using hF
      · refine ⟨-s / q, 0, fun z w hF => Or.inl ?_⟩
        rw [hp, hr] at hF
        rw [eq_div_iff hq]
        linear_combination hF
    · have hq : q = 0 := (mul_eq_zero.mp hqr).resolve_right hr
      refine ⟨0, -s / r, fun z w hF => Or.inr ?_⟩
      rw [hp, hq] at hF
      rw [eq_div_iff hr]
      linear_combination hF
  · refine ⟨-r / p, -q / p, fun z w hF => ?_⟩
    have h1 : (p * z + r) * (p * w + q) = 0 := by linear_combination p * hF - h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left
      rw [eq_div_iff hp]
      linear_combination h2
    · right
      rw [eq_div_iff hp]
      linear_combination h2

variable {n : ℕ}

/-- The polynomials `numF a M i` and `denF M` represent the function
`f_i = (z - a_i) (w - conj a_i)` on the graph `w = M z = (α z + β) / (γ z + δ)`. -/
theorem eval_numF_div_eval_denF (a : Fin n → ℂ) (M : Mob) (i : Fin n) (z : ℂ)
    (hz : M.γ * z + M.δ ≠ 0) :
    (numF a M i).eval z / (denF M).eval z =
      (z - a i) * ((M.α * z + M.β) / (M.γ * z + M.δ) - conj (a i)) := by
  have hz' : (denF M).eval z ≠ 0 := by simpa [denF] using hz
  rw [div_eq_iff hz']
  simp only [numF, denF, eval_mul, eval_sub, eval_add, eval_X, eval_C]
  have h : (M.α * z + M.β) / (M.γ * z + M.δ) * (M.γ * z + M.δ) = M.α * z + M.β :=
    div_mul_cancel₀ _ hz
  linear_combination (-(z - a i)) * h

/-- The denominator is not the zero polynomial. -/
theorem denF_ne_zero (M : Mob) : denF M ≠ 0 := by
  intro h
  have h0 : (denF M).coeff 0 = 0 := by rw [h]; simp
  have h1 : (denF M).coeff 1 = 0 := by rw [h]; simp
  simp only [denF, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add] at h0
  simp only [denF, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero] at h1
  exact M.det_ne_zero (by rw [h0, h1]; ring)

/-- The numerator is not the zero polynomial, so that `ordP1 (numF a M i) (denF M)` is the order
function of a non-zero rational function. -/
theorem numF_ne_zero (a : Fin n → ℂ) (M : Mob) (i : Fin n) : numF a M i ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact X_sub_C_ne_zero (a i) h1
  · have h0 : (C (M.α - conj (a i) * M.γ) * X + C (M.β - conj (a i) * M.δ)).coeff 0 = 0 := by
      rw [h2]; simp
    have h1 : (C (M.α - conj (a i) * M.γ) * X + C (M.β - conj (a i) * M.δ)).coeff 1 = 0 := by
      rw [h2]; simp
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add] at h0
    simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero] at h1
    apply M.det_ne_zero
    have hα : M.α = conj (a i) * M.γ := sub_eq_zero.mp h1
    have hβ : M.β = conj (a i) * M.δ := sub_eq_zero.mp h0
    rw [hα, hβ]; ring

end CrossDist
