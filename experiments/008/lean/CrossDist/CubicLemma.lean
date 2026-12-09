/-
The algebraic core of Lemma 4.9 of the note (rational functions of degree three whose
ramification fibres have real third points), in the normal form used in its proof.

Normal form.  `φ(t) = t + A / (t - i) + B / (t - i) ^ 2` with `B ≠ 0`; in the variable
`u = t - i` (called `v` in the note) the equation `φ(t) = c` reads `u ^ 3 + (i - c) u ^ 2 + A u + B = 0`, and the other
ramification points are `i + u_k` for the roots `u_k` of `u ^ 3 - A u - 2 B`.  In
`third_point_poly` and `cubic_lemma` the roots `u₁, u₂, u₃` are the variables, and `A`, `B` are
expressed through them (Vieta); `crit_fibre` and `real_third_points` take `A` and `B` as
variables.  The function `φ` itself does not occur below.

What is proved here: the factorisations of the fibres, the cubic satisfied by the third points
`ξ_k = - B / u_k ^ 2` (with multiplicities), the consequence of the reality of the third points
`i + ξ_k` for `A` and `B`, and the reality of `N + N'` and `N N'` for the fibre through `-i`.
What is NOT proved here: the translation of the conditions `φ(t) = c` and `φ'(t) = 0` into the
polynomials used below; the remark on the distinctness of the ramification points; the last step
of the lemma (`N ≠ N'`, `N, N' ≠ R̄` and the invariance of `{N, N'}` under conjugation); the
reduction of an arbitrary rational function of degree three to the normal form; and the geometric
use of the lemma (Proposition 4.10 of the note).
-/
import Mathlib

set_option autoImplicit false

namespace CrossDist.Cubic

open Complex

/-- The coefficient `A` of the normal form, in terms of the roots `u₁, u₂, u₃` of
`u ^ 3 - A u - 2 B` (which add up to zero). -/
def coefA (u₁ u₂ u₃ : ℂ) : ℂ := -(u₁ * u₂ + u₁ * u₃ + u₂ * u₃)

/-- The coefficient `B` of the normal form. -/
noncomputable def coefB (u₁ u₂ u₃ : ℂ) : ℂ := u₁ * u₂ * u₃ / 2

/-- The numerator of `φ - c` in the variable `u = t - i`. -/
def fibrePoly (A B c u : ℂ) : ℂ := u ^ 3 + (I - c) * u ^ 2 + A * u + B

/-- Vieta: `u ^ 3 - A u - 2 B = (u - u₁) (u - u₂) (u - u₃)` when `u₁ + u₂ + u₃ = 0`; so the
`u_k` are the roots of the numerator of the derivative of the normal form. -/
theorem crit_poly (u₁ u₂ u₃ u : ℂ) (h : u₁ + u₂ + u₃ = 0) :
    u ^ 3 - coefA u₁ u₂ u₃ * u - 2 * coefB u₁ u₂ u₃ = (u - u₁) * (u - u₂) * (u - u₃) := by
  have h3 : u₃ = -u₁ - u₂ := by linear_combination h
  subst h3
  simp only [coefA, coefB]
  ring

/-- The fibre through the ramification point `i + u` (`u ≠ 0` a root of `u ^ 3 - A u - 2 B`)
is `2 (i + u) + (i + ξ)`, where `ξ u ^ 2 = - B`; the critical value is `c = i + 2 u + ξ`. -/
theorem crit_fibre (A B u ξ x : ℂ) (hu : u ≠ 0) (hcrit : u ^ 3 - A * u - 2 * B = 0)
    (hξ : ξ * u ^ 2 = -B) :
    fibrePoly A B (I + 2 * u + ξ) x = (x - u) ^ 2 * (x - ξ) := by
  have hA0 : u * (A - 2 * u * ξ - u ^ 2) = 0 := by linear_combination -hcrit - 2 * hξ
  have hA : A - 2 * u * ξ - u ^ 2 = 0 := (mul_eq_zero.mp hA0).resolve_left hu
  simp only [fibrePoly]
  linear_combination x * hA + hξ

/-- The third points `ξ_k = - B / u_k ^ 2` are the roots, with multiplicity, of
`4 B ξ ^ 3 + A ^ 2 ξ ^ 2 + 2 A B ξ + B ^ 2`: the product `∏_k (ξ u_k ^ 2 + B)` equals
`B (4 B ξ ^ 3 + A ^ 2 ξ ^ 2 + 2 A B ξ + B ^ 2)`. -/
theorem third_point_poly (u₁ u₂ u₃ ξ : ℂ) (h : u₁ + u₂ + u₃ = 0) :
    (ξ * u₁ ^ 2 + coefB u₁ u₂ u₃) * (ξ * u₂ ^ 2 + coefB u₁ u₂ u₃) * (ξ * u₃ ^ 2 + coefB u₁ u₂ u₃) =
      coefB u₁ u₂ u₃ * (4 * coefB u₁ u₂ u₃ * ξ ^ 3 + coefA u₁ u₂ u₃ ^ 2 * ξ ^ 2 +
        2 * coefA u₁ u₂ u₃ * coefB u₁ u₂ u₃ * ξ + coefB u₁ u₂ u₃ ^ 2) := by
  have h3 : u₃ = -u₁ - u₂ := by linear_combination h
  subst h3
  simp only [coefA, coefB]
  ring

/-- The cubic of the third points, written in the variable `x = i + ξ` and expanded. -/
theorem expand_cubic (A B x : ℂ) :
    4 * B * (x - I) ^ 3 + A ^ 2 * (x - I) ^ 2 + 2 * A * B * (x - I) + B ^ 2 =
      4 * B * x ^ 3 + (A ^ 2 - 12 * I * B) * x ^ 2 + (2 * A * B - 2 * I * A ^ 2 - 12 * B) * x +
        (4 * I * B - A ^ 2 - 2 * I * A * B + B ^ 2) := by
  linear_combination (4 * B * (3 * x - I) + A ^ 2) * I_sq

/-- **The reality conditions.**  If `4 B (x - i) ^ 3 + A ^ 2 (x - i) ^ 2 + 2 A B (x - i) + B ^ 2`
equals `4 B (x - r₁) (x - r₂) (x - r₃)` with real `r_k`, then `Im B = 2 Re A + 8` and
`3 Re B + 2 Im A = 0`. -/
theorem real_third_points (A B : ℂ) (hB : B ≠ 0) (r₁ r₂ r₃ : ℝ)
    (h : ∀ x : ℂ, 4 * B * (x - I) ^ 3 + A ^ 2 * (x - I) ^ 2 + 2 * A * B * (x - I) + B ^ 2 =
      4 * B * ((x - r₁) * (x - r₂) * (x - r₃))) :
    B.im = 2 * A.re + 8 ∧ 3 * B.re + 2 * A.im = 0 := by
  have h' : ∀ x : ℂ, 4 * B * x ^ 3 + (A ^ 2 - 12 * I * B) * x ^ 2 +
      (2 * A * B - 2 * I * A ^ 2 - 12 * B) * x + (4 * I * B - A ^ 2 - 2 * I * A * B + B ^ 2) =
      4 * B * ((x - r₁) * (x - r₂) * (x - r₃)) := fun x => by rw [← expand_cubic]; exact h x
  have h0 := h' 0
  have h1 := h' 1
  have hm := h' (-1)
  -- the real coefficients of the monic cubic with the roots `r_k`
  set c₂ : ℝ := -(r₁ + r₂ + r₃) with hc₂
  set c₁ : ℝ := r₁ * r₂ + r₁ * r₃ + r₂ * r₃ with hc₁
  set c₀ : ℝ := -(r₁ * r₂ * r₃) with hc₀
  have e2 : A ^ 2 - 12 * I * B = 4 * B * (c₂ : ℂ) := by
    rw [hc₂]; push_cast
    linear_combination (h1 + hm) / 2 - h0
  have e1 : 2 * A * B - 2 * I * A ^ 2 - 12 * B = 4 * B * (c₁ : ℂ) := by
    rw [hc₁]; push_cast
    linear_combination (h1 - hm) / 2
  have e0 : 4 * I * B - A ^ 2 - 2 * I * A * B + B ^ 2 = 4 * B * (c₀ : ℂ) := by
    rw [hc₀]; push_cast
    linear_combination h0
  -- solve for `A` and `B`
  have hA : A = 2 * (c₁ : ℂ) - 6 + 4 * (c₂ : ℂ) * I := by
    have hz : B * (2 * A - 8 * I * c₂ + 12 - 4 * c₁) = 0 := by
      linear_combination e1 + 2 * I * e2 + 24 * B * I_sq
    have hz' := (mul_eq_zero.mp hz).resolve_left hB
    linear_combination hz' / 2
  have hB' : B = 4 * ((c₀ : ℂ) - c₂) + 4 * ((c₁ : ℂ) - 1) * I := by
    have hz : B * (B - 4 * c₀ + 4 * c₂ - 4 * (c₁ - 1) * I) = 0 := by
      linear_combination e0 + e2 + 8 * B * c₂ * I_sq + 2 * I * B * hA
    have hz' := (mul_eq_zero.mp hz).resolve_left hB
    linear_combination hz'
  have hAre : A.re = 2 * c₁ - 6 := by rw [hA]; simp
  have hAim : A.im = 4 * c₂ := by rw [hA]; simp
  have hBre : B.re = 4 * (c₀ - c₂) := by rw [hB']; simp
  have hBim : B.im = 4 * (c₁ - 1) := by rw [hB']; simp
  -- the imaginary part of `A ^ 2 = 4 B (c₂ + 3 i)` gives `c₂ = 3 c₀`
  have hc : c₂ = 3 * c₀ := by
    have e2' : A ^ 2 = 4 * B * ((c₂ : ℂ) + 3 * I) := by linear_combination e2
    have him := congrArg Complex.im e2'
    simp only [pow_two, mul_im, mul_re, add_im, add_re, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat] at him
    rw [hAre, hAim, hBre, hBim] at him
    nlinarith [him]
  refine ⟨?_, ?_⟩
  · rw [hBim, hAre]; ring
  · rw [hBre, hAim, hc]; ring

/-- **Lemma 4.9 of the note, in the normal form.**  Let `u₁, u₂, u₃` be non-zero with `u₁ + u₂ + u₃ = 0`,
`A`, `B` as above, and suppose that the third points `i - B / u_k ^ 2` of the three finite
ramification fibres are real.  Let `c = φ(-i) = -i + i A / 2 - B / 4`.  Then
`fibrePoly A B c u = (u + 2 i) (u ^ 2 - (c + i) u - i B / 2)`, so that the fibre through `-i`
(the point `u = -2 i`) consists of `-i` and the points `N = i + u`, `N' = i + u'` for the roots
`u, u'` of the quadratic factor; and `N + N' = c + 3 i` and `N N' = -2 + i c - i B / 2` are
real. -/
theorem cubic_lemma (u₁ u₂ u₃ : ℂ) (hsum : u₁ + u₂ + u₃ = 0) (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0)
    (h₃ : u₃ ≠ 0) (hr₁ : (I - coefB u₁ u₂ u₃ / u₁ ^ 2).im = 0)
    (hr₂ : (I - coefB u₁ u₂ u₃ / u₂ ^ 2).im = 0) (hr₃ : (I - coefB u₁ u₂ u₃ / u₃ ^ 2).im = 0) :
    (∀ u, fibrePoly (coefA u₁ u₂ u₃) (coefB u₁ u₂ u₃)
        (-I + I * coefA u₁ u₂ u₃ / 2 - coefB u₁ u₂ u₃ / 4) u =
      (u + 2 * I) * (u ^ 2 - ((-I + I * coefA u₁ u₂ u₃ / 2 - coefB u₁ u₂ u₃ / 4) + I) * u -
        I * coefB u₁ u₂ u₃ / 2)) ∧
    ((-I + I * coefA u₁ u₂ u₃ / 2 - coefB u₁ u₂ u₃ / 4) + 3 * I).im = 0 ∧
    (-2 + I * (-I + I * coefA u₁ u₂ u₃ / 2 - coefB u₁ u₂ u₃ / 4) -
      I * coefB u₁ u₂ u₃ / 2).im = 0 := by
  set A := coefA u₁ u₂ u₃ with hAdef
  set B := coefB u₁ u₂ u₃ with hBdef
  have hB : B ≠ 0 := by
    rw [hBdef, coefB]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) two_ne_zero
  refine ⟨fun u => ?_, ?_⟩
  · simp only [fibrePoly]
    linear_combination (A * u + B) * I_sq
  -- the third points as real numbers
  have hreal : ∀ v : ℂ, (I - B / v ^ 2).im = 0 → (I - B / v ^ 2 : ℂ) = ((I - B / v ^ 2).re : ℂ) :=
    fun v hv => Complex.ext (by simp) (by simp [hv])
  have hfac : ∀ (x v : ℂ), v ≠ 0 → (x - I) * v ^ 2 + B = v ^ 2 * (x - (I - B / v ^ 2)) := by
    intro x v hv
    field_simp
    ring
  have key : ∀ x : ℂ, 4 * B * (x - I) ^ 3 + A ^ 2 * (x - I) ^ 2 + 2 * A * B * (x - I) + B ^ 2 =
      4 * B * ((x - ((I - B / u₁ ^ 2).re : ℂ)) * (x - ((I - B / u₂ ^ 2).re : ℂ)) *
        (x - ((I - B / u₃ ^ 2).re : ℂ))) := by
    intro x
    have hprod := third_point_poly u₁ u₂ u₃ (x - I) hsum
    rw [← hAdef, ← hBdef, hfac x u₁ h₁, hfac x u₂ h₂, hfac x u₃ h₃] at hprod
    rw [hreal u₁ hr₁, hreal u₂ hr₂, hreal u₃ hr₃] at hprod
    have hsq : u₁ ^ 2 * u₂ ^ 2 * u₃ ^ 2 = 4 * B ^ 2 := by rw [hBdef, coefB]; ring
    apply mul_left_cancel₀ hB
    linear_combination -hprod + ((x - ((I - B / u₁ ^ 2).re : ℂ)) * (x - ((I - B / u₂ ^ 2).re : ℂ)) *
        (x - ((I - B / u₃ ^ 2).re : ℂ))) * hsq
  obtain ⟨hre1, hre2⟩ := real_third_points A B hB _ _ _ key
  have e1 : ((-I + I * A / 2 - B / 4) + 3 * I).im = A.re / 2 - B.im / 4 + 2 := by
    simp; ring
  have e2 : (-2 + I * (-I + I * A / 2 - B / 4) - I * B / 2).im = -(A.im / 2) - 3 * B.re / 4 := by
    simp; ring
  refine ⟨?_, ?_⟩
  · rw [e1]; linarith
  · rw [e2]; linarith

end CrossDist.Cubic
