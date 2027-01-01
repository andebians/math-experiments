import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Complex.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Counting places of odd order for a Moebius map

These three sections are the modules `Moebius`, `RealCircles` and `MoebiusCount` of the Lean package
`CrossDist` of the article certxiv:2612.00060, without the declarations that are not needed here and
with two lemmas made public. Their main theorem
`CrossDist.moebius_classification` is Lemma 3.6 and Proposition 3.7 (i) and (iv) of version 8 of that
article: for at least seven anchors `a i` and a Moebius map `M`, at most four points are of odd order
for some `(z - a i) (M z - conj (a i))` if and only if `M` is the map of a real line or circle to which
the anchors are adapted.
-/

set_option autoImplicit false

/-! ### CrossDist.Moebius -/

section
/-
Definitions for the classification of the graphs of Möbius transformations (Lemma 3.6 and
Proposition 3.7 of certxiv:2612.00060v8).
-/


open Polynomial
open scoped ComplexConjugate OnePoint

namespace CrossDist

/-- Order at the point `c` of the projective line of the rational function `p / q` (for non-zero
polynomials `p`, `q`, not necessarily coprime): the difference of the root multiplicities at a
finite point, and `deg q - deg p` at infinity. -/
noncomputable def ordP1 (p q : ℂ[X]) : OnePoint ℂ → ℤ
  | ∞ => (q.natDegree : ℤ) - p.natDegree
  | (c : ℂ) => (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c

/-- An invertible matrix `(α β; γ δ)`, standing for the Möbius transformation
`z ↦ (α z + β) / (γ z + δ)`. -/
structure Mob where
  α : ℂ
  β : ℂ
  γ : ℂ
  δ : ℂ
  det_ne_zero : α * δ - β * γ ≠ 0

/-- Two matrices define the same Möbius transformation. -/
def Mob.Proportional (M N : Mob) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ N.α = c * M.α ∧ N.β = c * M.β ∧ N.γ = c * M.γ ∧ N.δ = c * M.δ

section anchors

variable {n : ℕ} (a : Fin n → ℂ)

/-- Numerator, in the coordinate `z`, of the restriction of the function
`f_i = (z - a_i) (w - conj a_i)` to the graph `w = M z`:
`(z - a_i) ((α - conj a_i γ) z + (β - conj a_i δ))`. -/
noncomputable def numF (M : Mob) (i : Fin n) : ℂ[X] :=
  (X - C (a i)) * (C (M.α - conj (a i) * M.γ) * X + C (M.β - conj (a i) * M.δ))

/-- Its denominator `γ z + δ`. -/
noncomputable def denF (M : Mob) : ℂ[X] := C M.γ * X + C M.δ

/-- The set `Σ` of certxiv:2612.00060v8 for the graph of `M`: the points of the projective line (with
coordinate `z`) at which at least one of the functions `f_i` has odd order. -/
def oddSet (M : Mob) : Set (OnePoint ℂ) :=
  {c | ∃ i, Odd (ordP1 (numF a M i) (denF M) c)}

/-- `M a_i = conj a_i`, that is, the graph of `M` passes through the point `(a_i, conj a_i)`. -/
def Fixes (M : Mob) (i : Fin n) : Prop :=
  M.α * a i + M.β = conj (a i) * (M.γ * a i + M.δ)

end anchors

/-- A line or a circle of the Euclidean plane, identified with `ℂ`: the set of all `ζ` with
`c₃ |ζ|² + 2 Re (conj B · ζ) + c₀ = 0`, where `c₃`, `c₀` are real and `c₃ c₀ < |B|²`.  It is a
line if `c₃ = 0`, and the circle with centre `-B / c₃` and radius `√(|B|² - c₃ c₀) / |c₃|`
otherwise.  With `B = (c₁ + i c₂) / 2` the equation reads
`c₃ (x² + y²) + c₁ x + c₂ y + c₀ = 0`. -/
structure LineOrCircle where
  c₃ : ℝ
  c₀ : ℝ
  B : ℂ
  nondeg : c₃ * c₀ < Complex.normSq B

namespace LineOrCircle

variable (Γ : LineOrCircle)

/-- The points of the line or circle. -/
def carrier : Set ℂ :=
  {ζ | Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ = 0}

/-- The reflection in the line, respectively the inversion in the circle (with the junk value
`0 / 0 = 0` at the centre of a circle). -/
noncomputable def sigma (ζ : ℂ) : ℂ :=
  -(Γ.B * conj ζ + Γ.c₀) / (Γ.c₃ * conj ζ + conj Γ.B)

/-- The centre of the circle (meaningful if `c₃ ≠ 0`). -/
noncomputable def centre : ℂ := -Γ.B / Γ.c₃

/-- Definition 1.1 of certxiv:2612.00060v8: the set `A` is *adapted* to the line `Γ` if all its points
outside `Γ` belong to two pairs of mirror images, and to the circle `Γ` if all its points outside
`Γ` are the centre or belong to one pair of inverse points. -/
def Adapted (A : Set ℂ) : Prop :=
  (Γ.c₃ = 0 ∧ ∃ p q : ℂ, A \ Γ.carrier ⊆ {p, Γ.sigma p, q, Γ.sigma q}) ∨
  (Γ.c₃ ≠ 0 ∧ ∃ p : ℂ, p ≠ Γ.centre ∧ A \ Γ.carrier ⊆ {Γ.centre, p, Γ.sigma p})

theorem det_ne_zero : -conj Γ.B * Γ.B - -(Γ.c₀ : ℂ) * (Γ.c₃ : ℂ) ≠ 0 := by
  have h := Γ.nondeg
  have hB : conj Γ.B * Γ.B = ((Complex.normSq Γ.B : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  intro h0
  have h1 : (((Γ.c₃ * Γ.c₀ - Complex.normSq Γ.B : ℝ)) : ℂ) = 0 := by
    push_cast
    linear_combination h0 + hB
  have h2 : Γ.c₃ * Γ.c₀ - Complex.normSq Γ.B = 0 := by exact_mod_cast h1
  linarith

/-- The Möbius transformation `M_Γ` with `M_Γ ζ = conj ζ` for `ζ ∈ Γ`:
`M_Γ z = -(conj B · z + c₀) / (c₃ z + B)`.  The equation of `Γ` in the coordinates
`z = x + i y`, `w = x - i y` is `w = M_Γ z`. -/
noncomputable def toMob : Mob :=
  ⟨-conj Γ.B, -(Γ.c₀ : ℂ), (Γ.c₃ : ℂ), Γ.B, Γ.det_ne_zero⟩

end LineOrCircle

end CrossDist
end

/-! ### CrossDist.RealCircles -/

section
/-
Real lines and circles and their Möbius transformations (Proposition 3.7 of certxiv:2612.00060v8).

For a line or circle `Γ` of the real plane, `Γ.toMob` is the Möbius transformation `M_Γ` whose
graph is the complexification of `Γ` in the coordinates `z = x + i y`, `w = x - i y`.  Main
statements (namespace `CrossDist`, all for arbitrary anchors `a : Fin n → ℂ`):

* `fixes_toMob_iff`: the graph of `M_Γ` passes through `(a_i, conj a_i)` iff `a_i ∈ Γ`;
* `oddSet_toMob_encard_le_four_iff`: the set `Σ` of the graph of `M_Γ` has at most four elements
  iff the set of anchors is adapted to `Γ` (Proposition 3.7(iv));
* `six_le_oddSet_toMob_encard`: otherwise it has at least six elements;
* `exists_line`, `carrier_of_line`, `exists_circle`, `carrier_of_circle`, `sigma_line`: the
  structure `LineOrCircle` describes exactly the lines and the circles of the plane, `sigma` is
  the reflection in the line, respectively the inversion in the circle.

This file imports Mathlib and `CrossDist/Moebius.lean` only.
-/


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

theorem realCirc_ordP1_coe (ζ : ℂ) {p q r s : ℂ} (hpq : p ≠ 0 ∨ q ≠ 0)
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

theorem realCirc_ordP1_infty (ζ : ℂ) {p q : ℂ} (hpq : p ≠ 0 ∨ q ≠ 0) (r s : ℂ) :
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

/-- **Proposition 3.7(iv) of certxiv:2612.00060v8.**  For the graph of `M_Γ` the set `Σ` has at most four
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

-- fidelity of the representation of lines and circles

end real

end CrossDist
end

/-! ### CrossDist.MoebiusCount -/

section
/-
Classification of the graphs of Möbius transformations with at most four points in `Σ`
(Lemma 3.6 and Proposition 3.7 of certxiv:2612.00060v8).

Main statements (namespace `CrossDist`):

* `three_fixes_of_oddSet`: for `n ≥ 7` pairwise different anchors, a Möbius transformation `M`
  whose set `Σ` has at most four elements satisfies `M a_i = conj a_i` for three indices
  (Lemma 3.6);
* `exists_lineOrCircle_of_three_fixes`: a Möbius transformation with `M a_i = conj a_i` for
  three different anchors is `M_Γ` for a line or circle `Γ` of the real plane
  (Proposition 3.7(i), (ii));
* `moebius_classification`: for `n ≥ 7` pairwise different anchors, `|Σ| ≤ 4` holds for the graph
  of `M` if and only if `M = M_Γ` for a line or circle `Γ` to which the anchors are adapted.

This file imports Mathlib, `CrossDist/Moebius.lean` and `CrossDist/RealCircles.lean` only.
-/


open Polynomial
open scoped ComplexConjugate OnePoint

namespace CrossDist

private theorem mobCount_ordP1_infty (p q : ℂ[X]) :
    ordP1 p q ∞ = (q.natDegree : ℤ) - p.natDegree := rfl

private theorem mobCount_ordP1_coe (p q : ℂ[X]) (c : ℂ) :
    ordP1 p q (c : OnePoint ℂ) = (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c := rfl

private theorem mobCount_rootMultiplicity_C_mul {c : ℂ} (hc : c ≠ 0) (p : ℂ[X]) (x : ℂ) :
    (C c * p).rootMultiplicity x = p.rootMultiplicity x := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hp), rootMultiplicity_C, zero_add]

/-- Multiplying numerator and denominator by the same non-zero constant does not change the
orders. -/
private theorem mobCount_ordP1_C_mul {c : ℂ} (hc : c ≠ 0) (p q : ℂ[X]) (x : OnePoint ℂ) :
    ordP1 (C c * p) (C c * q) x = ordP1 p q x := by
  induction x using OnePoint.rec with
  | infty => rw [mobCount_ordP1_infty, mobCount_ordP1_infty, natDegree_C_mul hc, natDegree_C_mul hc]
  | coe z =>
    rw [mobCount_ordP1_coe, mobCount_ordP1_coe, mobCount_rootMultiplicity_C_mul hc,
      mobCount_rootMultiplicity_C_mul hc]

private theorem mobCount_eval_linear (u v x : ℂ) : (C u * X + C v).eval x = u * x + v := by
  simp

/-- The second factor of `numF` is not the zero polynomial. -/
private theorem mobCount_linear_ne_zero (M : Mob) (b : ℂ) :
    C (M.α - b * M.γ) * X + C (M.β - b * M.δ) ≠ 0 := by
  intro h
  have h1 : M.α - b * M.γ = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 1) h
    simpa using this
  have h0 : M.β - b * M.δ = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simpa using this
  exact M.det_ne_zero (by linear_combination M.δ * h1 - M.γ * h0)

section count_aux

variable {n : ℕ} (a : Fin n → ℂ)

private theorem mobCount_numF_ne_zero (M : Mob) (i : Fin n) : numF a M i ≠ 0 :=
  mul_ne_zero (X_sub_C_ne_zero _) (mobCount_linear_ne_zero M _)

/-- (A) An anchor which is neither fixed nor the pole of `M` is a point of odd order. -/
private theorem mobCount_coe_mem_oddSet (M : Mob) (i : Fin n) (hfix : ¬ Fixes a M i)
    (hden : M.γ * a i + M.δ ≠ 0) : ((a i : ℂ) : OnePoint ℂ) ∈ oddSet a M := by
  refine ⟨i, ?_⟩
  have h1 : (numF a M i).rootMultiplicity (a i) = 1 := by
    rw [numF, rootMultiplicity_mul (mobCount_numF_ne_zero a M i), rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero]
    rw [IsRoot.def, mobCount_eval_linear]
    intro h0
    apply hfix
    unfold Fixes
    linear_combination h0
  have h2 : (denF M).rootMultiplicity (a i) = 0 := by
    apply rootMultiplicity_eq_zero
    rw [IsRoot.def, denF, mobCount_eval_linear]
    exact hden
  rw [mobCount_ordP1_coe, h1, h2]
  exact ⟨0, by norm_num⟩

/-- (B) If `γ ≠ 0`, the point at infinity has odd order for `f_i` unless `α = conj a_i γ`. -/
private theorem mobCount_infty_mem_oddSet_of (M : Mob) (hγ : M.γ ≠ 0) (i : Fin n)
    (hi : M.α - conj (a i) * M.γ ≠ 0) : (∞ : OnePoint ℂ) ∈ oddSet a M := by
  refine ⟨i, ?_⟩
  have h1 : (numF a M i).natDegree = 2 := by
    rw [numF, natDegree_mul (X_sub_C_ne_zero _) (mobCount_linear_ne_zero M _), natDegree_X_sub_C,
      natDegree_linear hi]
  have h2 : (denF M).natDegree = 1 := by rw [denF, natDegree_linear hγ]
  rw [mobCount_ordP1_infty, h1, h2]
  exact ⟨-1, by norm_num⟩

/-- (B) If `γ ≠ 0` and there are at least two anchors, the point at infinity has odd order. -/
private theorem mobCount_infty_mem_oddSet (hn : 2 ≤ n) (ha : Function.Injective a) (M : Mob)
    (hγ : M.γ ≠ 0) : (∞ : OnePoint ℂ) ∈ oddSet a M := by
  by_cases h0 : M.α - conj (a ⟨0, by omega⟩) * M.γ = 0
  · apply mobCount_infty_mem_oddSet_of a M hγ ⟨1, by omega⟩
    intro h1
    have h2 : conj (a ⟨0, by omega⟩) = conj (a ⟨1, by omega⟩) :=
      mul_right_cancel₀ hγ (by linear_combination h1 - h0)
    have h3 := ha ((starRingEnd ℂ).injective h2)
    simp [Fin.ext_iff] at h3
  · exact mobCount_infty_mem_oddSet_of a M hγ _ h0

end count_aux

/-- A polynomial of degree at most two with three different roots is zero. -/
private theorem mobCount_quad_three_roots {u v w p₁ p₂ p₃ : ℂ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃)
    (h23 : p₂ ≠ p₃) (h1 : u * p₁ ^ 2 + v * p₁ + w = 0) (h2 : u * p₂ ^ 2 + v * p₂ + w = 0)
    (h3 : u * p₃ ^ 2 + v * p₃ + w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have e1 : u * (p₁ + p₂) + v = 0 := by
    have : (p₁ - p₂) * (u * (p₁ + p₂) + v) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have e2 : u * (p₁ + p₃) + v = 0 := by
    have : (p₁ - p₃) * (u * (p₁ + p₃) + v) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have hu : u = 0 := by
    have : (p₂ - p₃) * u = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
  have hv : v = 0 := by linear_combination e1 - (p₁ + p₂) * hu
  have hw : w = 0 := by linear_combination h1 - p₁ ^ 2 * hu - p₁ * hv
  exact ⟨hu, hv, hw⟩

/-- Two invertible matrices whose Möbius transformations agree at three different points are
proportional. (The values `q₁`, `q₂`, `q₃` are arbitrary; the equations are those of `Fixes`,
without division.) -/
private theorem mobCount_proportional_of_three (M M' : Mob) {p₁ p₂ p₃ q₁ q₂ q₃ : ℂ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h1 : M.α * p₁ + M.β = q₁ * (M.γ * p₁ + M.δ))
    (h2 : M.α * p₂ + M.β = q₂ * (M.γ * p₂ + M.δ))
    (h3 : M.α * p₃ + M.β = q₃ * (M.γ * p₃ + M.δ))
    (h1' : M'.α * p₁ + M'.β = q₁ * (M'.γ * p₁ + M'.δ))
    (h2' : M'.α * p₂ + M'.β = q₂ * (M'.γ * p₂ + M'.δ))
    (h3' : M'.α * p₃ + M'.β = q₃ * (M'.γ * p₃ + M'.δ)) :
    M.Proportional M' := by
  obtain ⟨hA, hB, hC⟩ := mobCount_quad_three_roots (u := M.α * M'.γ - M'.α * M.γ)
    (v := M.α * M'.δ + M.β * M'.γ - M'.α * M.δ - M'.β * M.γ) (w := M.β * M'.δ - M'.β * M.δ)
    h12 h13 h23
    (by linear_combination (M'.γ * p₁ + M'.δ) * h1 - (M.γ * p₁ + M.δ) * h1')
    (by linear_combination (M'.γ * p₂ + M'.δ) * h2 - (M.γ * p₂ + M.δ) * h2')
    (by linear_combination (M'.γ * p₃ + M'.δ) * h3 - (M.γ * p₃ + M.δ) * h3')
  by_cases hγ : M.γ = 0
  · have hαδ : M.α * M.δ ≠ 0 := by
      have := M.det_ne_zero
      rwa [hγ, mul_zero, sub_zero] at this
    have hα : M.α ≠ 0 := left_ne_zero_of_mul hαδ
    have hδ : M.δ ≠ 0 := right_ne_zero_of_mul hαδ
    have hγ' : M'.γ = 0 := by
      have : M.α * M'.γ = 0 := by linear_combination hA + M'.α * hγ
      exact (mul_eq_zero.mp this).resolve_left hα
    have hδ' : M'.δ ≠ 0 := by
      intro h0
      exact M'.det_ne_zero (by rw [hγ', h0]; ring)
    refine ⟨M'.δ / M.δ, div_ne_zero hδ' hδ, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hδ]
      linear_combination -hB + M.β * hγ' - M'.β * hγ
    · rw [div_mul_eq_mul_div, eq_div_iff hδ]
      linear_combination -hC
    · rw [hγ, hγ', mul_zero]
    · rw [div_mul_cancel₀ _ hδ]
  · have hx : M.γ * M'.δ - M'.γ * M.δ = 0 := by
      have h1 : (M.α * M.δ - M.β * M.γ) * (M.γ * M'.δ - M'.γ * M.δ) = 0 := by
        linear_combination M.δ * M.γ * hB - M.δ * M.δ * hA - M.γ * M.γ * hC
      exact (mul_eq_zero.mp h1).resolve_left M.det_ne_zero
    have hy : M.γ * M'.β - M'.γ * M.β = 0 := by
      have h1 : M.γ * (M.γ * M'.β - M'.γ * M.β) = 0 := by
        linear_combination M.α * hx - M.γ * hB + M.δ * hA
      exact (mul_eq_zero.mp h1).resolve_left hγ
    have hγ' : M'.γ ≠ 0 := by
      intro h0
      have hα' : M'.α = 0 := by
        have : M.γ * M'.α = 0 := by linear_combination -hA + M.α * h0
        exact (mul_eq_zero.mp this).resolve_left hγ
      exact M'.det_ne_zero (by rw [hα', h0]; ring)
    refine ⟨M'.γ / M.γ, div_ne_zero hγ' hγ, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hγ]
      linear_combination -hA
    · rw [div_mul_eq_mul_div, eq_div_iff hγ]
      linear_combination hy
    · rw [div_mul_cancel₀ _ hγ]
    · rw [div_mul_eq_mul_div, eq_div_iff hγ]
      linear_combination hx

/-- For `|l| = 1` there is `c ≠ 0` with `conj c * l = c` (a square root of `l` would do). -/
private theorem mobCount_exists_conj_mul_eq {l : ℂ} (h : l * conj l = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ conj c * l = c := by
  by_cases h1 : 1 + l = 0
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    have hl : l = -1 := by linear_combination h1
    rw [hl, Complex.conj_I]
    ring
  · refine ⟨1 + l, h1, ?_⟩
    rw [map_add, map_one]
    linear_combination h

section count

variable {n : ℕ} (a : Fin n → ℂ)

/-- The set `Σ` only depends on the Möbius transformation, not on the matrix. -/
theorem oddSet_eq_of_proportional {M N : Mob} (h : M.Proportional N) : oddSet a M = oddSet a N := by
  obtain ⟨c, hc, hα, hβ, hγ, hδ⟩ := h
  have hnum : ∀ i, numF a N i = C c * numF a M i := by
    intro i
    simp only [numF, hα, hβ, hγ, hδ, map_sub, map_mul]
    ring
  have hden : denF N = C c * denF M := by
    simp only [denF, hγ, hδ, map_mul]
    ring
  ext x
  simp only [oddSet, Set.mem_ofPred_eq, hnum, hden, mobCount_ordP1_C_mul hc]

/-- **Lemma 3.6 of certxiv:2612.00060v8.**  If `n ≥ 7` and at most four points of the projective line have
odd order for one of the functions `f_i` on the graph of `M`, then `M a_i = conj a_i` for at
least three anchors. -/
theorem three_fixes_of_oddSet (hn : 7 ≤ n) (ha : Function.Injective a) (M : Mob)
    (h : (oddSet a M).encard ≤ 4) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Fixes a M i ∧ Fixes a M j ∧ Fixes a M k := by
  classical
  have hγ_of : ∀ z : ℂ, M.γ * z + M.δ = 0 → M.γ ≠ 0 := by
    intro z hz h0
    have hδ : M.δ = 0 := by rw [h0, zero_mul, zero_add] at hz; exact hz
    exact M.det_ne_zero (by rw [h0, hδ]; ring)
  -- an injective map from the indices into the projective line: the anchor `a i`, or the point
  -- at infinity if `a i` is the pole of `M`
  set φ : Fin n → OnePoint ℂ :=
    fun i => if M.γ * a i + M.δ = 0 then ∞ else ((a i : ℂ) : OnePoint ℂ) with hφ
  have hφinj : Function.Injective φ := by
    intro i j hij
    simp only [hφ] at hij
    split_ifs at hij with h1 h2 h2
    · exact ha (mul_left_cancel₀ (hγ_of _ h1) (by linear_combination h1 - h2))
    · exact absurd hij (OnePoint.infty_ne_coe _)
    · exact absurd hij (OnePoint.coe_ne_infty _)
    · exact ha (OnePoint.coe_injective hij)
  set Fx : Finset (Fin n) := Finset.univ.filter (fun i => Fixes a M i) with hFx
  -- it maps the indices which are not fixed into the set of the points of odd order
  have hsub : ((Fxᶜ.image φ : Finset (OnePoint ℂ)) : Set (OnePoint ℂ)) ⊆ oddSet a M := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : ¬ Fixes a M i := by simpa [hFx] using hi
    simp only [hφ]
    split_ifs with h1
    · exact mobCount_infty_mem_oddSet a (by omega) ha M (hγ_of _ h1)
    · exact mobCount_coe_mem_oddSet a M i hi' h1
  have hcard := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hφinj, Finset.card_compl,
    Fintype.card_fin] at hcard
  have hcard' : n - Fx.card ≤ 4 := by exact_mod_cast hcard
  have h3 : 2 < Fx.card := by omega
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp h3
  exact ⟨i, j, k, hij, hik, hjk, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
    (Finset.mem_filter.mp hk).2⟩

/-- **Proposition 3.7(i) of certxiv:2612.00060v8.**  A Möbius transformation with `M a = conj a` at three
different points is `M_Γ` for the line or circle `Γ` through these points. -/
theorem exists_lineOrCircle_of_three_fixes (ha : Function.Injective a) (M : Mob) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : Fixes a M i) (hj : Fixes a M j)
    (hk : Fixes a M k) :
    ∃ Γ : LineOrCircle, M.Proportional Γ.toMob ∧
      a i ∈ Γ.carrier ∧ a j ∈ Γ.carrier ∧ a k ∈ Γ.carrier := by
  unfold Fixes at hi hj hk
  -- the conjugate matrix `M'` satisfies the same three equations
  have hdet' : -conj M.δ * -conj M.α - conj M.β * conj M.γ ≠ 0 := by
    intro h0
    apply M.det_ne_zero
    have h1 := congrArg conj h0
    simp only [map_sub, map_mul, map_neg, Complex.conj_conj, map_zero] at h1
    linear_combination h1
  have hconj : ∀ p : ℂ, M.α * p + M.β = conj p * (M.γ * p + M.δ) →
      -conj M.δ * p + conj M.β = conj p * (conj M.γ * p + -conj M.α) := by
    intro p hp
    have h1 := congrArg conj hp
    simp only [map_add, map_mul, Complex.conj_conj] at h1
    linear_combination h1
  -- hence `M' = l M`
  obtain ⟨l, -, hlα, hlβ, hlγ, hlδ⟩ := mobCount_proportional_of_three M
    ⟨-conj M.δ, conj M.β, conj M.γ, -conj M.α, hdet'⟩ (ha.ne hij) (ha.ne hik) (ha.ne hjk)
    hi hj hk (hconj _ hi) (hconj _ hj) (hconj _ hk)
  change -conj M.δ = l * M.α at hlα
  change conj M.β = l * M.β at hlβ
  change conj M.γ = l * M.γ at hlγ
  change -conj M.α = l * M.δ at hlδ
  -- `|l| = 1`
  have hll : l * conj l = 1 := by
    have hα : (l * conj l - 1) * M.α = 0 := by
      have h1 := congrArg conj hlδ
      simp only [map_neg, map_mul, Complex.conj_conj] at h1
      linear_combination h1 - conj l * hlα
    have hβ : (l * conj l - 1) * M.β = 0 := by
      have h1 := congrArg conj hlβ
      simp only [map_mul, Complex.conj_conj] at h1
      linear_combination -h1 - conj l * hlβ
    have h1 : (l * conj l - 1) * (M.α * M.δ - M.β * M.γ) = 0 := by
      linear_combination M.δ * hα - M.γ * hβ
    have h2 := (mul_eq_zero.mp h1).resolve_right M.det_ne_zero
    linear_combination h2
  -- normalise: `c M` has the shape of `LineOrCircle.toMob`
  obtain ⟨c, hc, hcl⟩ := mobCount_exists_conj_mul_eq hll
  obtain ⟨c₃, hc3⟩ : ∃ r : ℝ, (r : ℂ) = c * M.γ :=
    ⟨_, Complex.conj_eq_iff_re.mp (by rw [map_mul, hlγ]; linear_combination M.γ * hcl)⟩
  obtain ⟨c₀, hc0⟩ : ∃ r : ℝ, (r : ℂ) = -(c * M.β) :=
    ⟨_, Complex.conj_eq_iff_re.mp (by
      rw [map_neg, map_mul, hlβ]; linear_combination -M.β * hcl)⟩
  obtain ⟨B, hBdef, hB⟩ : ∃ B : ℂ, B = c * M.δ ∧ conj B = -(c * M.α) :=
    ⟨_, rfl, by rw [map_mul]; linear_combination -conj c * hlα - M.α * hcl⟩
  -- the equation `M p = conj p` is the equation of the line or circle
  have key : ∀ p : ℂ, M.α * p + M.β = conj p * (M.γ * p + M.δ) →
      c₃ * Complex.normSq p + 2 * (conj B * p).re + c₀ = 0 := by
    intro p hp
    have h1 : ((c₃ * Complex.normSq p + 2 * (conj B * p).re + c₀ : ℝ) : ℂ) = 0 := by
      have h2 : ((2 * (conj B * p).re : ℝ) : ℂ) = conj B * p + B * conj p := by
        rw [← Complex.add_conj, map_mul, Complex.conj_conj]
      rw [Complex.ofReal_add, Complex.ofReal_add, h2, Complex.ofReal_mul, hc3, hc0,
        ← Complex.mul_conj, hB, hBdef]
      linear_combination -c * hp
    exact_mod_cast h1
  -- non-degeneracy
  have hnd : c₃ * c₀ < Complex.normSq B := by
    refine lt_of_le_of_ne ?_ ?_
    · have h1 := Complex.normSq_nonneg ((c₃ : ℂ) * a i + B)
      have h2 : Complex.normSq ((c₃ : ℂ) * a i + B) =
          c₃ * (c₃ * Complex.normSq (a i) + 2 * (conj B * a i).re + c₀)
            + Complex.normSq B - c₃ * c₀ := by
        rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc (c₃ : ℂ),
          Complex.re_ofReal_mul, mul_comm (a i)]
        ring
      rw [key _ hi] at h2
      linarith
    · intro heq
      have h1 : ((c₃ * c₀ : ℝ) : ℂ) = (Complex.normSq B : ℂ) := by rw [heq]
      rw [Complex.ofReal_mul, hc3, hc0, ← Complex.mul_conj, hB, hBdef] at h1
      have h2 : c * c * (M.α * M.δ - M.β * M.γ) = 0 := by linear_combination h1
      exact M.det_ne_zero ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc hc))
  refine ⟨⟨c₃, c₀, B, hnd⟩, ⟨c, hc, ?_, ?_, ?_, ?_⟩, key _ hi, key _ hj, key _ hk⟩
  · change -conj B = c * M.α
    rw [hB]; ring
  · change -(c₀ : ℂ) = c * M.β
    rw [hc0]; ring
  · exact hc3
  · exact hBdef

end count

/-- **Lemma 3.6 and Proposition 3.7 of certxiv:2612.00060v8, combined.**  Let `a` be `n ≥ 7` pairwise
different points of the plane.  For the graph `w = M z` of a Möbius transformation the functions
`f_i = (z - a_i) (w - conj a_i)` have odd order at no more than four points if and only if the
graph is the complexification of a line or circle to which the set of anchors is adapted. -/
theorem moebius_classification {n : ℕ} (a : Fin n → ℂ) (hn : 7 ≤ n) (ha : Function.Injective a)
    (M : Mob) :
    (oddSet a M).encard ≤ 4 ↔
      ∃ Γ : LineOrCircle, M.Proportional Γ.toMob ∧ Γ.Adapted (Set.range a) := by
  constructor
  · intro h
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := three_fixes_of_oddSet a hn ha M h
    obtain ⟨Γ, hΓ, -⟩ := exists_lineOrCircle_of_three_fixes a ha M hij hik hjk hi hj hk
    refine ⟨Γ, hΓ, ?_⟩
    rw [← oddSet_toMob_encard_le_four_iff, ← oddSet_eq_of_proportional a hΓ]
    exact h
  · rintro ⟨Γ, hΓ, hA⟩
    rw [oddSet_eq_of_proportional a hΓ]
    exact (oddSet_toMob_encard_le_four_iff a Γ).mpr hA

end CrossDist
end
