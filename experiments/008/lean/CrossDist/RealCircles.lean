/-
Real lines and circles and their Möbius transformations (Proposition 4.7 of the note).

For a line or circle `Γ` of the real plane, `Γ.toMob` is the Möbius transformation `M_Γ` whose
graph is the complexification of `Γ` in the coordinates `z = x + i y`, `w = x - i y`.  Main
statements (namespace `CrossDist`, all for arbitrary anchors `a : Fin n → ℂ`):

* `fixes_toMob_iff`: the graph of `M_Γ` passes through `(a_i, conj a_i)` iff `a_i ∈ Γ`;
* `oddSet_toMob_encard_le_four_iff`: the set `Σ` of the graph of `M_Γ` has at most four elements
  iff the set of anchors is adapted to `Γ` (Proposition 4.7(iv));
* `six_le_oddSet_toMob_encard`: otherwise it has at least six elements;
* `exists_line`, `carrier_of_line`, `exists_circle`, `carrier_of_circle`, `sigma_line`: the
  structure `LineOrCircle` describes exactly the lines and the circles of the plane, `sigma` is
  the reflection in the line, respectively the inversion in the circle.

This file imports Mathlib and `CrossDist/Moebius.lean` only.
-/
import CrossDist.Moebius

set_option autoImplicit false

open Polynomial
open scoped ComplexConjugate OnePoint

namespace CrossDist

section real

variable {n : ℕ} (a : Fin n → ℂ) (Γ : LineOrCircle)

/-! ### Auxiliary lemmas: polynomials of degree at most one -/

private theorem realCirc_lin_ne_zero {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) :
    (C p * X + C q : ℂ[X]) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : ℂ[X] => f.coeff 1) h0
  have h2 := congrArg (fun f : ℂ[X] => f.coeff 0) h0
  simp at h1 h2
  rcases h with h | h
  · exact h h1
  · exact h h2

private theorem realCirc_natDegree_lin (p q : ℂ) :
    (C p * X + C q : ℂ[X]).natDegree = if p = 0 then 0 else 1 := by
  split_ifs with h
  · subst h
    simp
  · exact natDegree_linear h

private theorem realCirc_rootMult_lin {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) (c : ℂ) :
    (C p * X + C q : ℂ[X]).rootMultiplicity c = if p * c + q = 0 then 1 else 0 := by
  split_ifs with h0
  · have hp : p ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_add] at h0
      simp [h0] at h
    have hq : q = -(p * c) := by linear_combination h0
    have hfac : (C p * X + C q : ℂ[X]) = C p * (X - C c) := by
      rw [hq]
      simp only [map_neg, map_mul]
      ring
    have hne : (C p * (X - C c) : ℂ[X]) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hp) (X_sub_C_ne_zero c)
    rw [hfac, rootMultiplicity_mul hne, rootMultiplicity_C, rootMultiplicity_X_sub_C_self]
  · apply rootMultiplicity_eq_zero
    simpa [IsRoot] using h0

private theorem realCirc_ordP1_coe (ζ : ℂ) {p q r s : ℂ} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hrs : r ≠ 0 ∨ s ≠ 0) (c : ℂ) :
    ordP1 ((X - C ζ) * (C p * X + C q)) (C r * X + C s) (c : OnePoint ℂ) =
      (((if c = ζ then 1 else 0) + (if p * c + q = 0 then 1 else 0) : ℕ) : ℤ) -
        ((if r * c + s = 0 then 1 else 0 : ℕ) : ℤ) := by
  have hne : ((X - C ζ) * (C p * X + C q) : ℂ[X]) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero ζ) (realCirc_lin_ne_zero hpq)
  have h1 : ((X - C ζ) * (C p * X + C q) : ℂ[X]).rootMultiplicity c =
      (if c = ζ then 1 else 0) + (if p * c + q = 0 then 1 else 0) := by
    rw [rootMultiplicity_mul hne, rootMultiplicity_X_sub_C, realCirc_rootMult_lin hpq]
  have h2 := realCirc_rootMult_lin hrs c
  show (((X - C ζ) * (C p * X + C q) : ℂ[X]).rootMultiplicity c : ℤ) -
    ((C r * X + C s : ℂ[X]).rootMultiplicity c : ℤ) = _
  rw [h1, h2]

private theorem realCirc_ordP1_infty (ζ : ℂ) {p q : ℂ} (hpq : p ≠ 0 ∨ q ≠ 0) (r s : ℂ) :
    ordP1 ((X - C ζ) * (C p * X + C q)) (C r * X + C s) ∞ =
      ((if r = 0 then 0 else 1 : ℕ) : ℤ) - ((1 + (if p = 0 then 0 else 1) : ℕ) : ℤ) := by
  have h1 : ((X - C ζ) * (C p * X + C q) : ℂ[X]).natDegree = 1 + (if p = 0 then 0 else 1) := by
    rw [Polynomial.natDegree_mul (X_sub_C_ne_zero ζ) (realCirc_lin_ne_zero hpq),
      natDegree_X_sub_C, realCirc_natDegree_lin]
  have h2 := realCirc_natDegree_lin r s
  show ((C r * X + C s : ℂ[X]).natDegree : ℤ) -
    (((X - C ζ) * (C p * X + C q) : ℂ[X]).natDegree : ℤ) = _
  rw [h1, h2]

/-! ### Auxiliary lemmas: the map `σ` -/

/-- The equation of `Γ`, written with complex numbers. -/
private theorem realCirc_mem_carrier_iff (ζ : ℂ) :
    ζ ∈ Γ.carrier ↔
      (Γ.c₃ : ℂ) * (ζ * conj ζ) + conj Γ.B * ζ + Γ.B * conj ζ + Γ.c₀ = 0 := by
  have h : (Γ.c₃ : ℂ) * (ζ * conj ζ) + conj Γ.B * ζ + Γ.B * conj ζ + Γ.c₀ =
      ((Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.normSq_apply]
      ring
    · simp
      ring
  rw [h, Complex.ofReal_eq_zero]
  rfl

private theorem realCirc_delta_ne_zero : Γ.B * conj Γ.B - (Γ.c₃ : ℂ) * Γ.c₀ ≠ 0 := by
  intro h0
  apply Γ.det_ne_zero
  linear_combination -h0

private theorem realCirc_den_conj {ζ : ℂ} (hζ : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0) :
    (Γ.c₃ : ℂ) * ζ + Γ.B ≠ 0 := by
  intro h
  apply hζ
  have h1 := congrArg conj h
  simpa using h1

private theorem realCirc_conj_sigma (ζ : ℂ) :
    conj (Γ.sigma ζ) = -(conj Γ.B * ζ + Γ.c₀) / (Γ.c₃ * ζ + Γ.B) := by
  simp [LineOrCircle.sigma, map_div₀]

/-- `σ` maps regular points to regular points. -/
private theorem realCirc_den_sigma {ζ : ℂ} (hζ : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0) :
    (Γ.c₃ : ℂ) * conj (Γ.sigma ζ) + conj Γ.B ≠ 0 := by
  have hζ' := realCirc_den_conj Γ hζ
  have h : (Γ.c₃ : ℂ) * conj (Γ.sigma ζ) + conj Γ.B =
      (Γ.B * conj Γ.B - (Γ.c₃ : ℂ) * Γ.c₀) / (Γ.c₃ * ζ + Γ.B) := by
    rw [realCirc_conj_sigma]
    field_simp
    ring
  rw [h]
  exact div_ne_zero (realCirc_delta_ne_zero Γ) hζ'

/-- `σ` is an involution on the regular points. -/
private theorem realCirc_sigma_sigma {ζ : ℂ} (hζ : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0) :
    Γ.sigma (Γ.sigma ζ) = ζ := by
  have hζ' := realCirc_den_conj Γ hζ
  have h1 := realCirc_den_sigma Γ hζ
  have hw : conj (Γ.sigma ζ) * ((Γ.c₃ : ℂ) * ζ + Γ.B) = -(conj Γ.B * ζ + Γ.c₀) := by
    rw [realCirc_conj_sigma, div_mul_cancel₀ _ hζ']
  have h2 : Γ.sigma (Γ.sigma ζ) =
      -(Γ.B * conj (Γ.sigma ζ) + Γ.c₀) / (Γ.c₃ * conj (Γ.sigma ζ) + conj Γ.B) := rfl
  rw [h2, div_eq_iff h1]
  apply mul_right_cancel₀ hζ'
  linear_combination (-Γ.B - ζ * Γ.c₃) * hw

/-- The regular fixed points of `σ` are the points of `Γ`. -/
private theorem realCirc_sigma_eq_self_iff {ζ : ℂ}
    (hζ : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0) : Γ.sigma ζ = ζ ↔ ζ ∈ Γ.carrier := by
  rw [realCirc_mem_carrier_iff, LineOrCircle.sigma, div_eq_iff hζ]
  constructor <;> intro h <;> linear_combination -h

/-- For a line all points are regular. -/
private theorem realCirc_den_ne_zero_of_line (hc : Γ.c₃ = 0) (ζ : ℂ) :
    (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0 := by
  have h := realCirc_delta_ne_zero Γ
  rw [hc] at h ⊢
  intro h0
  apply h
  have hB : conj Γ.B = 0 := by simpa using h0
  rw [hB]
  simp

/-- For a circle the only point which is not regular is the centre. -/
private theorem realCirc_den_eq_zero_iff (hc : Γ.c₃ ≠ 0) (ζ : ℂ) :
    (Γ.c₃ : ℂ) * conj ζ + conj Γ.B = 0 ↔ ζ = Γ.centre := by
  have hc' : (Γ.c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [LineOrCircle.centre, eq_div_iff hc']
  constructor
  · intro h
    have h1 := congrArg conj h
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_zero] at h1
    linear_combination h1
  · intro h
    have h1 := congrArg conj h
    simp only [map_mul, Complex.conj_ofReal, map_neg] at h1
    linear_combination h1

private theorem realCirc_eq_of_den_eq_zero {ζ c : ℂ}
    (h1 : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B = 0) (h2 : (Γ.c₃ : ℂ) * conj c + conj Γ.B = 0) :
    c = ζ := by
  by_cases hc : Γ.c₃ = 0
  · exact absurd h1 (realCirc_den_ne_zero_of_line Γ hc ζ)
  · rw [(realCirc_den_eq_zero_iff Γ hc _).mp h1, (realCirc_den_eq_zero_iff Γ hc _).mp h2]

private theorem realCirc_orbit_ne {x y : ℂ} (hx : (Γ.c₃ : ℂ) * conj x + conj Γ.B ≠ 0)
    (hy : (Γ.c₃ : ℂ) * conj y + conj Γ.B ≠ 0) (h1 : y ≠ x) (h2 : y ≠ Γ.sigma x) :
    Γ.sigma y ≠ x ∧ Γ.sigma y ≠ Γ.sigma x := by
  constructor
  · intro h
    apply h2
    rw [← h, realCirc_sigma_sigma Γ hy]
  · intro h
    apply h1
    rw [← realCirc_sigma_sigma Γ hy, h, realCirc_sigma_sigma Γ hx]

/-! ### Auxiliary lemmas: the orders of the functions `f_i` on the graph of `M_Γ` -/

private theorem realCirc_coeffs (ζ : ℂ) :
    (-conj Γ.B - conj ζ * (Γ.c₃ : ℂ) ≠ 0 ∨ -(Γ.c₀ : ℂ) - conj ζ * Γ.B ≠ 0) ∧
      ((Γ.c₃ : ℂ) ≠ 0 ∨ Γ.B ≠ 0) := by
  constructor
  · by_contra h
    simp only [not_or, not_not] at h
    exact realCirc_delta_ne_zero Γ (by linear_combination (-Γ.B) * h.1 + (Γ.c₃ : ℂ) * h.2)
  · by_contra h
    simp only [not_or, not_not] at h
    apply realCirc_delta_ne_zero Γ
    rw [h.1, h.2]
    simp

private theorem realCirc_odd_coe (ζ c : ℂ) :
    Odd (ordP1 ((X - C ζ) * (C (-conj Γ.B - conj ζ * (Γ.c₃ : ℂ)) * X +
        C (-(Γ.c₀ : ℂ) - conj ζ * Γ.B))) (C (Γ.c₃ : ℂ) * X + C Γ.B) (c : OnePoint ℂ)) ↔
      ((Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0 ∧
        ((Γ.c₃ : ℂ) * conj c + conj Γ.B = 0 ∨
          (ζ ∉ Γ.carrier ∧ (c = ζ ∨ c = Γ.sigma ζ)))) := by
  obtain ⟨hpq, hrs⟩ := realCirc_coeffs Γ ζ
  rw [realCirc_ordP1_coe ζ hpq hrs c]
  -- the third condition: `c` is not regular
  have hC3 : (Γ.c₃ : ℂ) * c + Γ.B = 0 ↔ (Γ.c₃ : ℂ) * conj c + conj Γ.B = 0 := by
    constructor <;> intro h <;> simpa using congrArg conj h
  by_cases hdζ : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B = 0
  · -- the anchor is the centre of the circle
    have hC2 : ¬ ((-conj Γ.B - conj ζ * (Γ.c₃ : ℂ)) * c + (-(Γ.c₀ : ℂ) - conj ζ * Γ.B) = 0) := by
      intro h
      have hp : -conj Γ.B - conj ζ * (Γ.c₃ : ℂ) = 0 := by linear_combination -hdζ
      rw [hp, zero_mul, zero_add] at h
      rcases hpq with h' | h'
      · exact h' hp
      · exact h' h
    by_cases hdc : (Γ.c₃ : ℂ) * conj c + conj Γ.B = 0
    · have hcζ : c = ζ := realCirc_eq_of_den_eq_zero Γ hdζ hdc
      rw [if_pos hcζ, if_neg hC2, if_pos (hC3.mpr hdc)]
      exact iff_of_false (by decide) (fun h => h.1 hdζ)
    · have hcζ : c ≠ ζ := by
        rintro rfl
        exact hdc hdζ
      rw [if_neg hcζ, if_neg hC2, if_neg (fun h => hdc (hC3.mp h))]
      exact iff_of_false (by decide) (fun h => h.1 hdζ)
  · -- the anchor is a regular point
    have hC2 : ((-conj Γ.B - conj ζ * (Γ.c₃ : ℂ)) * c + (-(Γ.c₀ : ℂ) - conj ζ * Γ.B) = 0) ↔
        c = Γ.sigma ζ := by
      rw [LineOrCircle.sigma, eq_div_iff hdζ]
      constructor <;> intro h <;> linear_combination -h
    by_cases hdc : (Γ.c₃ : ℂ) * conj c + conj Γ.B = 0
    · have hcζ : c ≠ ζ := by
        rintro rfl
        exact hdζ hdc
      have hcσ : c ≠ Γ.sigma ζ := by
        rintro rfl
        exact realCirc_den_sigma Γ hdζ hdc
      rw [if_neg hcζ, if_neg (fun h => hcσ (hC2.mp h)), if_pos (hC3.mpr hdc)]
      exact iff_of_true (by decide) ⟨hdζ, Or.inl hdc⟩
    · rw [if_neg (fun h => hdc (hC3.mp h))]
      by_cases hcζ : c = ζ
      · by_cases hcσ : c = Γ.sigma ζ
        · rw [if_pos hcζ, if_pos (hC2.mpr hcσ)]
          refine iff_of_false (by decide) ?_
          rintro ⟨-, h | ⟨h, -⟩⟩
          · exact hdc h
          · exact h ((realCirc_sigma_eq_self_iff Γ hdζ).mp (by rw [← hcσ, hcζ]))
        · rw [if_pos hcζ, if_neg (fun h => hcσ (hC2.mp h))]
          refine iff_of_true (by decide) ⟨hdζ, Or.inr ⟨?_, Or.inl hcζ⟩⟩
          intro h
          exact hcσ (by rw [(realCirc_sigma_eq_self_iff Γ hdζ).mpr h, hcζ])
      · by_cases hcσ : c = Γ.sigma ζ
        · rw [if_neg hcζ, if_pos (hC2.mpr hcσ)]
          refine iff_of_true (by decide) ⟨hdζ, Or.inr ⟨?_, Or.inr hcσ⟩⟩
          intro h
          exact hcζ (by rw [hcσ, (realCirc_sigma_eq_self_iff Γ hdζ).mpr h])
        · rw [if_neg hcζ, if_neg (fun h => hcσ (hC2.mp h))]
          refine iff_of_false (by decide) ?_
          rintro ⟨-, h | ⟨-, h | h⟩⟩
          · exact hdc h
          · exact hcζ h
          · exact hcσ h

private theorem realCirc_odd_infty (ζ : ℂ) :
    Odd (ordP1 ((X - C ζ) * (C (-conj Γ.B - conj ζ * (Γ.c₃ : ℂ)) * X +
        C (-(Γ.c₀ : ℂ) - conj ζ * Γ.B))) (C (Γ.c₃ : ℂ) * X + C Γ.B) ∞) ↔
      (Γ.c₃ ≠ 0 ∧ (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0) := by
  obtain ⟨hpq, -⟩ := realCirc_coeffs Γ ζ
  rw [realCirc_ordP1_infty ζ hpq]
  have hp : -conj Γ.B - conj ζ * (Γ.c₃ : ℂ) = 0 ↔ (Γ.c₃ : ℂ) * conj ζ + conj Γ.B = 0 := by
    constructor <;> intro h <;> linear_combination -h
  by_cases hc : Γ.c₃ = 0
  · have hc' : (Γ.c₃ : ℂ) = 0 := by rw [hc]; rfl
    have hd := realCirc_den_ne_zero_of_line Γ hc ζ
    rw [if_pos hc', if_neg (fun h => hd (hp.mp h))]
    exact iff_of_false (by decide) (fun h => h.1 hc)
  · have hc' : (Γ.c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    by_cases hd : (Γ.c₃ : ℂ) * conj ζ + conj Γ.B = 0
    · rw [if_neg hc', if_pos (hp.mpr hd)]
      exact iff_of_false (by decide) (fun h => h.2 hd)
    · rw [if_neg hc', if_neg (fun h => hd (hp.mp h))]
      exact iff_of_true (by decide) ⟨hc, hd⟩

private theorem realCirc_coe_mem_oddSet (c : ℂ) :
    (c : OnePoint ℂ) ∈ oddSet a Γ.toMob ↔
      ∃ i, (Γ.c₃ : ℂ) * conj (a i) + conj Γ.B ≠ 0 ∧
        ((Γ.c₃ : ℂ) * conj c + conj Γ.B = 0 ∨
          (a i ∉ Γ.carrier ∧ (c = a i ∨ c = Γ.sigma (a i)))) :=
  exists_congr fun i => realCirc_odd_coe Γ (a i) c

private theorem realCirc_infty_mem_oddSet :
    (∞ : OnePoint ℂ) ∈ oddSet a Γ.toMob ↔
      ∃ i, Γ.c₃ ≠ 0 ∧ (Γ.c₃ : ℂ) * conj (a i) + conj Γ.B ≠ 0 :=
  exists_congr fun i => realCirc_odd_infty Γ (a i)

/-- The two points of the orbit of a regular anchor outside `Γ` belong to `Σ`. -/
private theorem realCirc_orbit_mem_oddSet (i : Fin n)
    (hd : (Γ.c₃ : ℂ) * conj (a i) + conj Γ.B ≠ 0) (hi : a i ∉ Γ.carrier) :
    ((a i : ℂ) : OnePoint ℂ) ∈ oddSet a Γ.toMob ∧
      ((Γ.sigma (a i) : ℂ) : OnePoint ℂ) ∈ oddSet a Γ.toMob :=
  ⟨(realCirc_coe_mem_oddSet a Γ _).mpr ⟨i, hd, Or.inr ⟨hi, Or.inl rfl⟩⟩,
    (realCirc_coe_mem_oddSet a Γ _).mpr ⟨i, hd, Or.inr ⟨hi, Or.inr rfl⟩⟩⟩

/-! ### Auxiliary lemmas: counting -/

private theorem realCirc_encard_four_le {α : Type*} (x₁ x₂ x₃ x₄ : α) :
    ({x₁, x₂, x₃, x₄} : Set α).encard ≤ 4 := by
  classical
  have h : ({x₁, x₂, x₃, x₄} : Set α) = ↑({x₁, x₂, x₃, x₄} : Finset α) := by
    simp
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_le_four

private theorem realCirc_six_le_encard {α : Type*} {S : Set α} (l : List α) (hl : l.Nodup)
    (hlen : l.length = 6) (hS : ∀ x ∈ l, x ∈ S) : 6 ≤ S.encard := by
  classical
  have h1 : (↑l.toFinset : Set α) ⊆ S := by
    intro x hx
    exact hS x (by simpa using hx)
  have h2 : (↑l.toFinset : Set α).encard = 6 := by
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hl, hlen]
    rfl
  rw [← h2]
  exact Set.encard_le_encard h1

/-! ### The targets -/

private theorem realCirc_encard_le_four_of_adapted (h : Γ.Adapted (Set.range a)) :
    (oddSet a Γ.toMob).encard ≤ 4 := by
  rcases h with ⟨hc, p, q, hpq⟩ | ⟨hc, p, hp, hpq⟩
  · -- a line
    have hd := realCirc_den_ne_zero_of_line Γ hc
    have hsub : oddSet a Γ.toMob ⊆
        {(p : OnePoint ℂ), (Γ.sigma p : OnePoint ℂ), (q : OnePoint ℂ),
          (Γ.sigma q : OnePoint ℂ)} := by
      intro x hx
      induction x using OnePoint.rec with
      | infty =>
        obtain ⟨i, hi, -⟩ := (realCirc_infty_mem_oddSet a Γ).mp hx
        exact absurd hc hi
      | coe c =>
        obtain ⟨i, -, hi⟩ := (realCirc_coe_mem_oddSet a Γ c).mp hx
        rcases hi with hi | ⟨hi1, hi2⟩
        · exact absurd hi (hd c)
        · have hmem : a i ∈ ({p, Γ.sigma p, q, Γ.sigma q} : Set ℂ) :=
            hpq ⟨Set.mem_range_self i, hi1⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe] at hmem ⊢
          rcases hi2 with rfl | rfl
          · exact hmem
          · rcases hmem with h | h | h | h <;> rw [h]
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (realCirc_sigma_sigma Γ (hd p))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl (realCirc_sigma_sigma Γ (hd q))))
    exact (Set.encard_le_encard hsub).trans (realCirc_encard_four_le _ _ _ _)
  · -- a circle
    have hdp : (Γ.c₃ : ℂ) * conj p + conj Γ.B ≠ 0 :=
      fun h => hp ((realCirc_den_eq_zero_iff Γ hc p).mp h)
    have hsub : oddSet a Γ.toMob ⊆
        {(∞ : OnePoint ℂ), (Γ.centre : OnePoint ℂ), (p : OnePoint ℂ),
          (Γ.sigma p : OnePoint ℂ)} := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe c =>
        obtain ⟨i, hdi, hi⟩ := (realCirc_coe_mem_oddSet a Γ c).mp hx
        rcases hi with hi | ⟨hi1, hi2⟩
        · right; left
          rw [(realCirc_den_eq_zero_iff Γ hc c).mp hi]
        · have hmem : a i ∈ ({Γ.centre, p, Γ.sigma p} : Set ℂ) :=
            hpq ⟨Set.mem_range_self i, hi1⟩
          have hne : a i ≠ Γ.centre := fun h => hdi ((realCirc_den_eq_zero_iff Γ hc _).mpr h)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe] at hmem ⊢
          right; right
          rcases hmem with h | h | h
          · exact absurd h hne
          · rcases hi2 with rfl | rfl
            · exact Or.inl h
            · exact Or.inr (by rw [h])
          · rcases hi2 with rfl | rfl
            · exact Or.inr h
            · exact Or.inl (by rw [h, realCirc_sigma_sigma Γ hdp])
    exact (Set.encard_le_encard hsub).trans (realCirc_encard_four_le _ _ _ _)

private theorem realCirc_six_le_of_not_adapted (h : ¬ Γ.Adapted (Set.range a)) :
    6 ≤ (oddSet a Γ.toMob).encard := by
  by_cases hc : Γ.c₃ = 0
  · -- a line: three orbits of anchors outside the line
    have hd := realCirc_den_ne_zero_of_line Γ hc
    have key : ∀ p q : ℂ, ∃ i, a i ∉ Γ.carrier ∧ a i ≠ p ∧ a i ≠ Γ.sigma p ∧ a i ≠ q ∧
        a i ≠ Γ.sigma q := by
      intro p q
      by_contra hcon
      apply h
      refine Or.inl ⟨hc, p, q, ?_⟩
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact hcon ⟨i, hi, hmem⟩
    obtain ⟨i, hi, -⟩ := key 0 0
    obtain ⟨j, hj, hj1, hj2, -⟩ := key (a i) (a i)
    obtain ⟨k, hk, hk1, hk2, hk3, hk4⟩ := key (a i) (a j)
    have hi' : Γ.sigma (a i) ≠ a i := fun h => hi ((realCirc_sigma_eq_self_iff Γ (hd _)).mp h)
    have hj' : Γ.sigma (a j) ≠ a j := fun h => hj ((realCirc_sigma_eq_self_iff Γ (hd _)).mp h)
    have hk' : Γ.sigma (a k) ≠ a k := fun h => hk ((realCirc_sigma_eq_self_iff Γ (hd _)).mp h)
    obtain ⟨hji1, hji2⟩ := realCirc_orbit_ne Γ (hd (a i)) (hd (a j)) hj1 hj2
    obtain ⟨hki1, hki2⟩ := realCirc_orbit_ne Γ (hd (a i)) (hd (a k)) hk1 hk2
    obtain ⟨hkj1, hkj2⟩ := realCirc_orbit_ne Γ (hd (a j)) (hd (a k)) hk3 hk4
    obtain ⟨mi1, mi2⟩ := realCirc_orbit_mem_oddSet a Γ i (hd _) hi
    obtain ⟨mj1, mj2⟩ := realCirc_orbit_mem_oddSet a Γ j (hd _) hj
    obtain ⟨mk1, mk2⟩ := realCirc_orbit_mem_oddSet a Γ k (hd _) hk
    refine realCirc_six_le_encard
      [((a i : ℂ) : OnePoint ℂ), ((Γ.sigma (a i) : ℂ) : OnePoint ℂ), ((a j : ℂ) : OnePoint ℂ),
        ((Γ.sigma (a j) : ℂ) : OnePoint ℂ), ((a k : ℂ) : OnePoint ℂ),
        ((Γ.sigma (a k) : ℂ) : OnePoint ℂ)] ?_ rfl ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, OnePoint.coe_eq_coe, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hi'.symm, hj1.symm, hji1.symm, hk1.symm, hki1.symm⟩,
        ⟨hj2.symm, hji2.symm, hk2.symm, hki2.symm⟩, ⟨hj'.symm, hk3.symm, hkj1.symm⟩,
        ⟨hk4.symm, hkj2.symm⟩, hk'.symm⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [mi1, mi2, mj1, mj2, mk1, mk2]
  · -- a circle: the point at infinity, the centre and two orbits of anchors
    have hdc : ∀ ζ : ℂ, ζ ≠ Γ.centre → (Γ.c₃ : ℂ) * conj ζ + conj Γ.B ≠ 0 :=
      fun ζ hζ h => hζ ((realCirc_den_eq_zero_iff Γ hc ζ).mp h)
    have key : ∀ p : ℂ, p ≠ Γ.centre → ∃ i, a i ∉ Γ.carrier ∧ a i ≠ Γ.centre ∧ a i ≠ p ∧
        a i ≠ Γ.sigma p := by
      intro p hp
      by_contra hcon
      apply h
      refine Or.inr ⟨hc, p, hp, ?_⟩
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact hcon ⟨i, hi, hmem⟩
    obtain ⟨i, hi, hic, -⟩ := key (Γ.centre + 1) (by simp)
    obtain ⟨j, hj, hjc, hj1, hj2⟩ := key (a i) hic
    have hdi := hdc _ hic
    have hdj := hdc _ hjc
    have hi' : Γ.sigma (a i) ≠ a i := fun h => hi ((realCirc_sigma_eq_self_iff Γ hdi).mp h)
    have hj' : Γ.sigma (a j) ≠ a j := fun h => hj ((realCirc_sigma_eq_self_iff Γ hdj).mp h)
    obtain ⟨hji1, hji2⟩ := realCirc_orbit_ne Γ hdi hdj hj1 hj2
    obtain ⟨mi1, mi2⟩ := realCirc_orbit_mem_oddSet a Γ i hdi hi
    obtain ⟨mj1, mj2⟩ := realCirc_orbit_mem_oddSet a Γ j hdj hj
    have hdκ : (Γ.c₃ : ℂ) * conj Γ.centre + conj Γ.B = 0 :=
      (realCirc_den_eq_zero_iff Γ hc _).mpr rfl
    have hσi : Γ.sigma (a i) ≠ Γ.centre := fun h => realCirc_den_sigma Γ hdi (h ▸ hdκ)
    have hσj : Γ.sigma (a j) ≠ Γ.centre := fun h => realCirc_den_sigma Γ hdj (h ▸ hdκ)
    have minf : (∞ : OnePoint ℂ) ∈ oddSet a Γ.toMob :=
      (realCirc_infty_mem_oddSet a Γ).mpr ⟨i, hc, hdi⟩
    have mcen : ((Γ.centre : ℂ) : OnePoint ℂ) ∈ oddSet a Γ.toMob :=
      (realCirc_coe_mem_oddSet a Γ _).mpr ⟨i, hdi, Or.inl hdκ⟩
    refine realCirc_six_le_encard
      [(∞ : OnePoint ℂ), ((Γ.centre : ℂ) : OnePoint ℂ), ((a i : ℂ) : OnePoint ℂ),
        ((Γ.sigma (a i) : ℂ) : OnePoint ℂ), ((a j : ℂ) : OnePoint ℂ),
        ((Γ.sigma (a j) : ℂ) : OnePoint ℂ)] ?_ rfl ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, OnePoint.coe_eq_coe,
        OnePoint.infty_ne_coe, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true,
        true_and]
      exact ⟨⟨hic.symm, hσi.symm, hjc.symm, hσj.symm⟩, ⟨hi'.symm, hj1.symm, hji1.symm⟩,
        ⟨hj2.symm, hji2.symm⟩, hj'.symm⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [minf, mcen, mi1, mi2, mj1, mj2]

/-- **Proposition 4.7(iv) of the note.**  For the graph of `M_Γ` the set `Σ` has at most four
elements exactly if the set of anchors is adapted to `Γ`. -/
theorem oddSet_toMob_encard_le_four_iff :
    (oddSet a Γ.toMob).encard ≤ 4 ↔ Γ.Adapted (Set.range a) := by
  constructor
  · intro h4
    by_contra hn
    have h6 := realCirc_six_le_of_not_adapted a Γ hn
    have h64 : (6 : ℕ∞) ≤ 4 := h6.trans h4
    exact absurd h64 (by decide)
  · exact realCirc_encard_le_four_of_adapted a Γ

/-- Otherwise it has at least six elements. -/
theorem six_le_oddSet_toMob_encard (h : ¬ Γ.Adapted (Set.range a)) :
    6 ≤ (oddSet a Γ.toMob).encard :=
  realCirc_six_le_of_not_adapted a Γ h

/-- An anchor lies on `Γ` exactly if `M_Γ a_i = conj a_i`. -/
theorem fixes_toMob_iff (i : Fin n) : Fixes a Γ.toMob i ↔ a i ∈ Γ.carrier := by
  rw [realCirc_mem_carrier_iff]
  show -conj Γ.B * a i + -(Γ.c₀ : ℂ) = conj (a i) * ((Γ.c₃ : ℂ) * a i + Γ.B) ↔ _
  constructor <;> intro h <;> linear_combination -h

-- fidelity of the representation of lines and circles

/-- For a line (`c₃ = 0`) the coefficient `B` does not vanish. -/
private theorem realCirc_line_B_ne_zero (h : Γ.c₃ = 0) : Γ.B ≠ 0 := by
  intro hB
  have h1 := Γ.nondeg
  rw [h, hB] at h1
  simp at h1

/-- For a line, `σ ζ = -(B conj ζ + c₀) / conj B`. -/
private theorem realCirc_line_sigma_eq (h : Γ.c₃ = 0) (ζ : ℂ) :
    Γ.sigma ζ = -(Γ.B * conj ζ + Γ.c₀) / conj Γ.B := by
  simp [LineOrCircle.sigma, h]

theorem exists_line (ζ₀ v : ℂ) (hv : v ≠ 0) :
    ∃ Γ : LineOrCircle, Γ.c₃ = 0 ∧ Γ.carrier = {ζ | ∃ t : ℝ, ζ = ζ₀ + t * v} := by
  have hvn : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  have hn : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
  have hn0 : v.re * v.re + v.im * v.im ≠ 0 := by rw [← hn]; exact hvn.ne'
  refine ⟨⟨0, -2 * (conj v * ζ₀).im, Complex.I * v, ?_⟩, rfl, ?_⟩
  · simpa using hvn
  · ext ζ
    simp only [LineOrCircle.carrier, Set.mem_ofPred_eq]
    constructor
    · intro hζ
      have key : v.re * (ζ.im - ζ₀.im) - v.im * (ζ.re - ζ₀.re) = 0 := by
        simp [Complex.mul_re, Complex.mul_im] at hζ
        linarith
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (v.re * v.re + v.im * v.im) =
          v.re * (ζ.re - ζ₀.re) + v.im * (ζ.im - ζ₀.im) :=
        ⟨_, div_mul_cancel₀ _ hn0⟩
      refine ⟨t, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        apply mul_right_cancel₀ hn0
        linear_combination (-v.im) * key - v.re * ht
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        apply mul_right_cancel₀ hn0
        linear_combination v.re * key - v.im * ht
    · rintro ⟨t, rfl⟩
      simp [Complex.mul_re, Complex.mul_im]
      ring

theorem carrier_of_line (h : Γ.c₃ = 0) :
    ∃ ζ₀ v : ℂ, v ≠ 0 ∧ Γ.carrier = {ζ | ∃ t : ℝ, ζ = ζ₀ + t * v} := by
  have hB : Γ.B ≠ 0 := realCirc_line_B_ne_zero Γ h
  have hn : Complex.normSq Γ.B = Γ.B.re * Γ.B.re + Γ.B.im * Γ.B.im := Complex.normSq_apply _
  have hn0 : Γ.B.re * Γ.B.re + Γ.B.im * Γ.B.im ≠ 0 := by
    rw [← hn]; exact (Complex.normSq_pos.mpr hB).ne'
  -- the foot of the perpendicular from the origin is `s • B` with `2 s |B|² = -c₀`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (Γ.B.re * Γ.B.re + Γ.B.im * Γ.B.im) = -Γ.c₀ / 2 :=
    ⟨_, div_mul_cancel₀ _ hn0⟩
  refine ⟨(s : ℂ) * Γ.B, Complex.I * Γ.B, mul_ne_zero Complex.I_ne_zero hB, ?_⟩
  ext ζ
  simp only [LineOrCircle.carrier, Set.mem_ofPred_eq, h]
  constructor
  · intro hζ
    have key : 2 * (Γ.B.re * ζ.re + Γ.B.im * ζ.im) + Γ.c₀ = 0 := by
      simp [Complex.mul_re] at hζ
      linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (Γ.B.re * Γ.B.re + Γ.B.im * Γ.B.im) =
        Γ.B.re * ζ.im - Γ.B.im * ζ.re :=
      ⟨_, div_mul_cancel₀ _ hn0⟩
    refine ⟨t, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, zero_sub]
      apply mul_right_cancel₀ hn0
      linear_combination (Γ.B.re / 2) * key - Γ.B.re * hs + Γ.B.im * ht
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        add_zero, zero_add]
      apply mul_right_cancel₀ hn0
      linear_combination (Γ.B.im / 2) * key - Γ.B.im * hs - Γ.B.re * ht
  · rintro ⟨t, rfl⟩
    simp [Complex.mul_re, Complex.mul_im]
    linear_combination 2 * hs

/-- Membership in a sphere of `ℂ` of positive radius, as an equation for `Complex.normSq`. -/
private theorem realCirc_circ_mem_sphere_iff (c ζ : ℂ) (R : ℝ) (hR : 0 < R) :
    ζ ∈ Metric.sphere c R ↔ Complex.normSq (ζ - c) = R ^ 2 := by
  rw [mem_sphere_iff_norm, Complex.normSq_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) hR.le).symm

/-- The algebraic identity behind `σ ζ = centre + R² / conj (ζ - centre)`. -/
private theorem realCirc_circ_alg (B Bc c₃ c₀ R w wc : ℂ) (hc₃ : c₃ ≠ 0) (hw : w ≠ 0)
    (hwc : wc ≠ 0) (hR : R ^ 2 * c₃ ^ 2 = B * Bc - c₃ * c₀) :
    -(B * (wc - Bc / c₃) + c₀) / (c₃ * (wc - Bc / c₃) + Bc) = R ^ 2 / (w * wc) * w + -B / c₃ := by
  have hden : c₃ * (wc - Bc / c₃) + Bc = c₃ * wc := by
    field_simp
    ring
  rw [hden]
  field_simp
  linear_combination (-1 : ℂ) * hR

theorem exists_circle (c : ℂ) (R : ℝ) (hR : 0 < R) :
    ∃ Γ : LineOrCircle, Γ.c₃ ≠ 0 ∧ Γ.centre = c ∧ Γ.carrier = Metric.sphere c R := by
  refine ⟨⟨1, Complex.normSq c - R ^ 2, -c, ?_⟩, ?_, ?_, ?_⟩
  · rw [Complex.normSq_neg]
    nlinarith [sq_pos_of_pos hR]
  · exact one_ne_zero
  · simp [LineOrCircle.centre]
  · ext ζ
    rw [realCirc_circ_mem_sphere_iff c ζ R hR]
    simp only [LineOrCircle.carrier, Set.mem_ofPred_eq]
    have key : Complex.normSq (ζ - c) =
        Complex.normSq ζ + 2 * (conj (-c) * ζ).re + Complex.normSq c := by
      simp [Complex.normSq_apply]
      ring
    rw [key]
    constructor <;> intro h <;> linarith

theorem carrier_of_circle (h : Γ.c₃ ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ Γ.carrier = Metric.sphere Γ.centre R ∧
      ∀ ζ, ζ ≠ Γ.centre → Γ.sigma ζ = EuclideanGeometry.inversion Γ.centre R ζ := by
  have hpos : 0 < Complex.normSq Γ.B - Γ.c₃ * Γ.c₀ := by linarith [Γ.nondeg]
  have habs : 0 < |Γ.c₃| := abs_pos.mpr h
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.sqrt (Complex.normSq Γ.B - Γ.c₃ * Γ.c₀) / |Γ.c₃| :=
    ⟨_, rfl⟩
  have hR : 0 < R := by
    rw [hRdef]
    exact div_pos (Real.sqrt_pos.mpr hpos) habs
  have hR2 : R ^ 2 * Γ.c₃ ^ 2 = Complex.normSq Γ.B - Γ.c₃ * Γ.c₀ := by
    rw [hRdef, div_pow, Real.sq_sqrt hpos.le, sq_abs]
    field_simp
  have key : ∀ ζ : ℂ, Γ.c₃ * (Γ.c₃ * Complex.normSq (ζ - Γ.centre)) =
      Γ.c₃ * (Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀) + R ^ 2 * Γ.c₃ ^ 2 := by
    intro ζ
    rw [hR2]
    simp [LineOrCircle.centre, Complex.normSq_apply]
    field_simp
    ring
  refine ⟨R, hR, ?_, ?_⟩
  · ext ζ
    rw [realCirc_circ_mem_sphere_iff _ ζ R hR]
    simp only [LineOrCircle.carrier, Set.mem_ofPred_eq]
    constructor
    · intro h1
      have h2 := key ζ
      rw [h1, mul_zero, zero_add] at h2
      have h3 : Γ.c₃ ^ 2 * Complex.normSq (ζ - Γ.centre) = Γ.c₃ ^ 2 * R ^ 2 := by
        linear_combination h2
      exact mul_left_cancel₀ (pow_ne_zero 2 h) h3
    · intro h1
      have h2 := key ζ
      rw [h1] at h2
      have h3 : Γ.c₃ * (Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀) = Γ.c₃ * 0 := by
        linear_combination -h2
      exact mul_left_cancel₀ h h3
  · intro ζ hζ
    have hw : ζ - Γ.centre ≠ 0 := sub_ne_zero.mpr hζ
    have hc3 : (Γ.c₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    have hcw : conj (ζ - Γ.centre) ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hw
    have hconjζ : conj ζ = conj (ζ - Γ.centre) - conj Γ.B / Γ.c₃ := by
      simp [LineOrCircle.centre, map_sub, map_div₀, map_neg, Complex.conj_ofReal]
      ring
    have hR2c : (R : ℂ) ^ 2 * (Γ.c₃ : ℂ) ^ 2 = Γ.B * conj Γ.B - Γ.c₃ * Γ.c₀ := by
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) hR2
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] at h2
      rw [h2, Complex.mul_conj]
    have hinv : EuclideanGeometry.inversion Γ.centre R ζ =
        (R : ℂ) ^ 2 / ((ζ - Γ.centre) * conj (ζ - Γ.centre)) * (ζ - Γ.centre) + Γ.centre := by
      rw [EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, Complex.real_smul,
        Complex.dist_eq, div_pow, Complex.sq_norm, Complex.mul_conj]
      push_cast
      rfl
    rw [hinv]
    have hsig : Γ.sigma ζ = -(Γ.B * conj ζ + Γ.c₀) / (Γ.c₃ * conj ζ + conj Γ.B) := rfl
    rw [hsig, hconjζ]
    rw [realCirc_circ_alg Γ.B (conj Γ.B) Γ.c₃ Γ.c₀ R (ζ - Γ.centre) (conj (ζ - Γ.centre))
      hc3 hw hcw hR2c]
    rfl

/-- For a line, `σ` is an isometric involution whose fixed points are the points of the line:
the reflection in the line. -/
theorem sigma_line (h : Γ.c₃ = 0) :
    (∀ ζ, Γ.sigma (Γ.sigma ζ) = ζ) ∧ (∀ ζ ζ', dist (Γ.sigma ζ) (Γ.sigma ζ') = dist ζ ζ') ∧
      ∀ ζ, Γ.sigma ζ = ζ ↔ ζ ∈ Γ.carrier := by
  have hB : Γ.B ≠ 0 := realCirc_line_B_ne_zero Γ h
  have hcB : conj Γ.B ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hB
  have hs := realCirc_line_sigma_eq Γ h
  refine ⟨?_, ?_, ?_⟩
  · intro ζ
    rw [hs, hs]
    have hc : conj (-(Γ.B * conj ζ + (Γ.c₀ : ℂ)) / conj Γ.B) =
        -(conj Γ.B * ζ + (Γ.c₀ : ℂ)) / Γ.B := by
      simp [map_div₀]
    rw [hc]
    field_simp
    ring
  · intro ζ ζ'
    rw [hs, hs, Complex.dist_eq, Complex.dist_eq]
    have hd : -(Γ.B * conj ζ + (Γ.c₀ : ℂ)) / conj Γ.B - -(Γ.B * conj ζ' + (Γ.c₀ : ℂ)) / conj Γ.B
        = -(Γ.B * conj (ζ - ζ')) / conj Γ.B := by
      rw [map_sub]
      field_simp
      ring
    have hBn : ‖Γ.B‖ ≠ 0 := norm_ne_zero_iff.mpr hB
    rw [hd, norm_div, norm_neg, norm_mul, Complex.norm_conj, Complex.norm_conj]
    field_simp
  · intro ζ
    rw [hs]
    simp only [LineOrCircle.carrier, Set.mem_ofPred_eq, h]
    rw [div_eq_iff hcB]
    constructor
    · intro hζ
      have h1 := congrArg Complex.re hζ
      simp [Complex.mul_re] at h1 ⊢
      linarith
    · intro hζ
      simp [Complex.mul_re] at hζ
      apply Complex.ext
      · simp [Complex.mul_re]
        linarith
      · simp [Complex.mul_im]
        ring

end real

end CrossDist
