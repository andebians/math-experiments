/-
Lemma 6.1 of the note: a set of at least eight points is adapted to at most two lines or circles.
-/
import CrossDist.RealCircles

set_option autoImplicit false

open scoped ComplexConjugate

namespace CrossDist

namespace LineOrCircle

/-! ### Auxiliary lemmas: counting -/

private theorem adaptedCount_encard_le_two {α : Type*} {S : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a = b ∨ a = c ∨ b = c) : S.encard ≤ 2 := by
  by_cases hS : S.encard ≤ 1
  · exact hS.trans one_le_two
  · rw [not_le, Set.one_lt_encard_iff] at hS
    obtain ⟨a, b, ha, hb, hab⟩ := hS
    have hsub : S ⊆ {a, b} := by
      intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases h a ha b hb c hc with h1 | h1 | h1
      · exact absurd h1 hab
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    exact (Set.encard_le_encard hsub).trans (Set.encard_pair hab).le

private theorem adaptedCount_exists_three {α : Type*} {S : Set α} (h : 2 < S.encard) :
    ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_contra hcon
  refine absurd (adaptedCount_encard_le_two fun a ha b hb c hc => ?_) (not_le.mpr h)
  by_contra hne
  simp only [not_or] at hne
  exact hcon ⟨a, b, c, ha, hb, hc, hne.1, hne.2.1, hne.2.2⟩

private theorem adaptedCount_encard_three_le {α : Type*} (x₁ x₂ x₃ : α) :
    ({x₁, x₂, x₃} : Set α).encard ≤ 3 := by
  classical
  have h : ({x₁, x₂, x₃} : Set α) = ↑({x₁, x₂, x₃} : Finset α) := by
    simp
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_le_three

private theorem adaptedCount_encard_four_le {α : Type*} (x₁ x₂ x₃ x₄ : α) :
    ({x₁, x₂, x₃, x₄} : Set α).encard ≤ 4 := by
  classical
  have h : ({x₁, x₂, x₃, x₄} : Set α) = ↑({x₁, x₂, x₃, x₄} : Finset α) := by
    simp
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_le_four

private theorem adaptedCount_union_three {α : Type*} {A X Y Z : Set α} (h : A ⊆ X ∪ Y ∪ Z)
    {a b c : ℕ∞} (hX : X.encard ≤ a) (hY : Y.encard ≤ b) (hZ : Z.encard ≤ c) :
    A.encard ≤ a + b + c :=
  (Set.encard_le_encard h).trans ((Set.encard_union_le _ _).trans
    (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hX hY)) hZ))

/-- Three distinct elements of a set with three elements exhaust it. -/
private theorem adaptedCount_pigeon_three {α : Type*} (P : α → Prop) {x₁ x₂ x₃ a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = x₁ ∨ a = x₂ ∨ a = x₃) (hb : b = x₁ ∨ b = x₂ ∨ b = x₃)
    (hc : c = x₁ ∨ c = x₂ ∨ c = x₃) (hPa : P a) (hPb : P b) (hPc : P c) :
    P x₁ ∧ P x₂ ∧ P x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> tauto

/-- Three distinct elements of `{x₁, x₂, x₃, x₄}` contain `x₁` and `x₂ ≠ x₁`, or `x₃` and
`x₄ ≠ x₃`; and they meet both `{x₁, x₂}` and `{x₃, x₄}`. -/
private theorem adaptedCount_pigeon_four {α : Type*} (P : α → Prop) {x₁ x₂ x₃ x₄ a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = x₁ ∨ a = x₂ ∨ a = x₃ ∨ a = x₄) (hb : b = x₁ ∨ b = x₂ ∨ b = x₃ ∨ b = x₄)
    (hc : c = x₁ ∨ c = x₂ ∨ c = x₃ ∨ c = x₄) (hPa : P a) (hPb : P b) (hPc : P c) :
    ((P x₁ ∧ P x₂ ∧ x₁ ≠ x₂) ∨ (P x₃ ∧ P x₄ ∧ x₃ ≠ x₄)) ∧ (P x₁ ∨ P x₂) ∧ (P x₃ ∨ P x₄) := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> tauto

/-! ### Auxiliary lemmas: lines and circles in real coordinates -/

/-- The equation of `Γ` in real coordinates. -/
private theorem adaptedCount_mem_carrier_iff (Γ : LineOrCircle) (ζ : ℂ) :
    ζ ∈ Γ.carrier ↔
      Γ.c₃ * (ζ.re * ζ.re + ζ.im * ζ.im) + 2 * (Γ.B.re * ζ.re + Γ.B.im * ζ.im) + Γ.c₀ = 0 := by
  have h : Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ =
      Γ.c₃ * (ζ.re * ζ.re + ζ.im * ζ.im) + 2 * (Γ.B.re * ζ.re + Γ.B.im * ζ.im) + Γ.c₀ := by
    rw [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  show Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ = 0 ↔ _
  rw [h]

private theorem adaptedCount_line_normSq_ne_zero (Γ : LineOrCircle) (h : Γ.c₃ = 0) :
    Γ.B.re * Γ.B.re + Γ.B.im * Γ.B.im ≠ 0 := by
  have h1 := Γ.nondeg
  rw [h, zero_mul, Complex.normSq_apply] at h1
  exact h1.ne'

private theorem adaptedCount_param_re (P Q : ℂ) (t : ℝ) :
    (P + t * (Q - P)).re = P.re + t * (Q.re - P.re) := by
  simp

private theorem adaptedCount_param_im (P Q : ℂ) (t : ℝ) :
    (P + t * (Q - P)).im = P.im + t * (Q.im - P.im) := by
  simp

/-- Three points with vanishing cross product lie on a line. -/
private theorem adaptedCount_collinear {P Q Z : ℂ} (hPQ : P ≠ Q)
    (hC : (Q.re - P.re) * (Z.im - P.im) - (Q.im - P.im) * (Z.re - P.re) = 0) :
    ∃ t : ℝ, Z = P + t * (Q - P) := by
  have hN : (Q.re - P.re) * (Q.re - P.re) + (Q.im - P.im) * (Q.im - P.im) ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := mul_self_add_mul_self_eq_zero.mp h0
    exact hPQ (Complex.ext (by linarith) (by linarith))
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      t * ((Q.re - P.re) * (Q.re - P.re) + (Q.im - P.im) * (Q.im - P.im)) =
        (Q.re - P.re) * (Z.re - P.re) + (Q.im - P.im) * (Z.im - P.im) :=
    ⟨_, div_mul_cancel₀ _ hN⟩
  refine ⟨t, ?_⟩
  apply Complex.ext
  · rw [adaptedCount_param_re]
    apply mul_right_cancel₀ hN
    linear_combination (-(Q.im - P.im)) * hC - (Q.re - P.re) * ht
  · rw [adaptedCount_param_im]
    apply mul_right_cancel₀ hN
    linear_combination (Q.re - P.re) * hC - (Q.im - P.im) * ht

/-- A line is parametrised by two of its points. -/
private theorem adaptedCount_line_param (Γ : LineOrCircle) (h : Γ.c₃ = 0) {P Q Z : ℂ}
    (hP : P ∈ Γ.carrier) (hQ : Q ∈ Γ.carrier) (hZ : Z ∈ Γ.carrier) (hPQ : P ≠ Q) :
    ∃ t : ℝ, Z = P + t * (Q - P) := by
  rw [adaptedCount_mem_carrier_iff, h, zero_mul, zero_add] at hP hQ hZ
  have hN := adaptedCount_line_normSq_ne_zero Γ h
  apply adaptedCount_collinear hPQ
  apply mul_left_cancel₀ hN
  linear_combination
    (Γ.B.re * (Z.im - P.im) - Γ.B.im * (Z.re - P.re)) / 2 * (hQ - hP) -
      (Γ.B.re * (Q.im - P.im) - Γ.B.im * (Q.re - P.re)) / 2 * (hZ - hP)

private theorem adaptedCount_line_mem_param (Γ : LineOrCircle) (h : Γ.c₃ = 0) {P Q : ℂ}
    (hP : P ∈ Γ.carrier) (hQ : Q ∈ Γ.carrier) (t : ℝ) : P + t * (Q - P) ∈ Γ.carrier := by
  rw [adaptedCount_mem_carrier_iff, h, zero_mul, zero_add] at hP hQ ⊢
  rw [adaptedCount_param_re, adaptedCount_param_im]
  linear_combination (1 - t) * hP + t * hQ

/-- (F1) Two lines with two common points are equal. -/
private theorem adaptedCount_line_line (Γ₁ Γ₂ : LineOrCircle) (h₁ : Γ₁.c₃ = 0) (h₂ : Γ₂.c₃ = 0)
    {P Q : ℂ} (hP₁ : P ∈ Γ₁.carrier) (hQ₁ : Q ∈ Γ₁.carrier) (hP₂ : P ∈ Γ₂.carrier)
    (hQ₂ : Q ∈ Γ₂.carrier) (hPQ : P ≠ Q) : Γ₁.carrier = Γ₂.carrier := by
  ext Z
  constructor
  · intro hZ
    obtain ⟨t, rfl⟩ := adaptedCount_line_param Γ₁ h₁ hP₁ hQ₁ hZ hPQ
    exact adaptedCount_line_mem_param Γ₂ h₂ hP₂ hQ₂ t
  · intro hZ
    obtain ⟨t, rfl⟩ := adaptedCount_line_param Γ₂ h₂ hP₂ hQ₂ hZ hPQ
    exact adaptedCount_line_mem_param Γ₁ h₁ hP₁ hQ₁ t

/-- A line through two points of a circle meets the circle in no further point. -/
private theorem adaptedCount_circle_param (Γ : LineOrCircle) (h : Γ.c₃ ≠ 0) {P Q : ℂ} {t : ℝ}
    (hP : P ∈ Γ.carrier) (hQ : Q ∈ Γ.carrier) (hZ : P + t * (Q - P) ∈ Γ.carrier) :
    t = 0 ∨ t = 1 ∨ P = Q := by
  rw [adaptedCount_mem_carrier_iff] at hP hQ hZ
  rw [adaptedCount_param_re, adaptedCount_param_im] at hZ
  have key : Γ.c₃ * (t * ((1 - t) *
      ((Q.re - P.re) * (Q.re - P.re) + (Q.im - P.im) * (Q.im - P.im)))) = 0 := by
    linear_combination (-1 : ℝ) * hZ + (1 - t) * hP + t * hQ
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd h0 h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Or.inl h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (by linarith))
  · obtain ⟨h3, h4⟩ := mul_self_add_mul_self_eq_zero.mp h2
    exact Or.inr (Or.inr (Complex.ext (by linarith) (by linarith)))

/-- (F2) A line and a circle have at most two common points. -/
private theorem adaptedCount_line_circle (Γ₁ Γ₂ : LineOrCircle) (h₁ : Γ₁.c₃ = 0)
    (h₂ : Γ₂.c₃ ≠ 0) {a b c : ℂ} (ha₁ : a ∈ Γ₁.carrier) (hb₁ : b ∈ Γ₁.carrier)
    (hc₁ : c ∈ Γ₁.carrier) (ha₂ : a ∈ Γ₂.carrier) (hb₂ : b ∈ Γ₂.carrier)
    (hc₂ : c ∈ Γ₂.carrier) : a = b ∨ a = c ∨ b = c := by
  by_cases hab : a = b
  · exact Or.inl hab
  obtain ⟨t, rfl⟩ := adaptedCount_line_param Γ₁ h₁ ha₁ hb₁ hc₁ hab
  rcases adaptedCount_circle_param Γ₂ h₂ ha₂ hb₂ hc₂ with h | h | h
  · right; left; rw [h]; simp
  · right; right; rw [h]; simp
  · exact Or.inl h

/-- (F3) Two circles with three common points are equal. -/
private theorem adaptedCount_circle_circle (Γ₁ Γ₂ : LineOrCircle) (h₁ : Γ₁.c₃ ≠ 0)
    (h₂ : Γ₂.c₃ ≠ 0) {a b c : ℂ} (ha₁ : a ∈ Γ₁.carrier) (hb₁ : b ∈ Γ₁.carrier)
    (hc₁ : c ∈ Γ₁.carrier) (ha₂ : a ∈ Γ₂.carrier) (hb₂ : b ∈ Γ₂.carrier)
    (hc₂ : c ∈ Γ₂.carrier) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Γ₁.carrier = Γ₂.carrier := by
  by_cases hC : (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) = 0
  · -- collinear points do not lie on a circle
    exfalso
    obtain ⟨t, rfl⟩ := adaptedCount_collinear hab hC
    rcases adaptedCount_circle_param Γ₁ h₁ ha₁ hb₁ hc₁ with h | h | h
    · apply hac; rw [h]; simp
    · apply hbc; rw [h]; simp
    · exact hab h
  · -- the difference of the two normalised equations vanishes at three non-collinear points
    have ha₁' := (adaptedCount_mem_carrier_iff Γ₁ a).mp ha₁
    have hb₁' := (adaptedCount_mem_carrier_iff Γ₁ b).mp hb₁
    have hc₁' := (adaptedCount_mem_carrier_iff Γ₁ c).mp hc₁
    have ha₂' := (adaptedCount_mem_carrier_iff Γ₂ a).mp ha₂
    have hb₂' := (adaptedCount_mem_carrier_iff Γ₂ b).mp hb₂
    have hc₂' := (adaptedCount_mem_carrier_iff Γ₂ c).mp hc₂
    have hu : (Γ₂.c₃ * Γ₁.B.re - Γ₁.c₃ * Γ₂.B.re) * (b.re - a.re) +
        (Γ₂.c₃ * Γ₁.B.im - Γ₁.c₃ * Γ₂.B.im) * (b.im - a.im) = 0 := by
      linear_combination (Γ₂.c₃ / 2) * (hb₁' - ha₁') - (Γ₁.c₃ / 2) * (hb₂' - ha₂')
    have hv : (Γ₂.c₃ * Γ₁.B.re - Γ₁.c₃ * Γ₂.B.re) * (c.re - a.re) +
        (Γ₂.c₃ * Γ₁.B.im - Γ₁.c₃ * Γ₂.B.im) * (c.im - a.im) = 0 := by
      linear_combination (Γ₂.c₃ / 2) * (hc₁' - ha₁') - (Γ₁.c₃ / 2) * (hc₂' - ha₂')
    have hβ : Γ₂.c₃ * Γ₁.B.re - Γ₁.c₃ * Γ₂.B.re = 0 := by
      apply mul_right_cancel₀ hC
      linear_combination (c.im - a.im) * hu - (b.im - a.im) * hv
    have hδ : Γ₂.c₃ * Γ₁.B.im - Γ₁.c₃ * Γ₂.B.im = 0 := by
      apply mul_right_cancel₀ hC
      linear_combination (b.re - a.re) * hv - (c.re - a.re) * hu
    have hε : Γ₂.c₃ * Γ₁.c₀ - Γ₁.c₃ * Γ₂.c₀ = 0 := by
      linear_combination Γ₂.c₃ * ha₁' - Γ₁.c₃ * ha₂' - 2 * a.re * hβ - 2 * a.im * hδ
    ext ζ
    rw [adaptedCount_mem_carrier_iff, adaptedCount_mem_carrier_iff]
    constructor
    · intro hζ
      apply mul_left_cancel₀ h₁
      linear_combination Γ₂.c₃ * hζ - 2 * ζ.re * hβ - 2 * ζ.im * hδ - hε
    · intro hζ
      apply mul_left_cancel₀ h₂
      linear_combination Γ₁.c₃ * hζ + 2 * ζ.re * hβ + 2 * ζ.im * hδ + hε

/-- (F4) The inverse of a point lies on the ray from the centre through the point. -/
private theorem adaptedCount_circle_sigma (Γ : LineOrCircle) (h : Γ.c₃ ≠ 0) {p : ℂ}
    (hp : p ≠ Γ.centre) : ∃ μ : ℝ, Γ.sigma p = Γ.centre + μ * (p - Γ.centre) := by
  obtain ⟨R, -, -, hσ⟩ := carrier_of_circle Γ h
  refine ⟨(R / dist p Γ.centre) ^ 2, ?_⟩
  rw [hσ p hp, EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
  ring

/-- The centre of a circle and a pair of inverse points are not three distinct points of
another circle. -/
private theorem adaptedCount_circle_orbit (Γ₁ Γ₂ : LineOrCircle) (h₁ : Γ₁.c₃ ≠ 0)
    (h₂ : Γ₂.c₃ ≠ 0) {p : ℂ} (hp : p ≠ Γ₁.centre) (hc : Γ₁.centre ∈ Γ₂.carrier)
    (hp₂ : p ∈ Γ₂.carrier) (hσ : Γ₁.sigma p ∈ Γ₂.carrier) :
    Γ₁.sigma p = Γ₁.centre ∨ Γ₁.sigma p = p := by
  obtain ⟨μ, hμ⟩ := adaptedCount_circle_sigma Γ₁ h₁ hp
  rw [hμ] at hσ ⊢
  rcases adaptedCount_circle_param Γ₂ h₂ hc hp₂ hσ with h | h | h
  · left; rw [h]; simp
  · right; rw [h]; simp
  · exact absurd h.symm hp

/-- The reflection in a line moves every point in the direction of the normal vector `B`. -/
private theorem adaptedCount_sigma_line (Γ : LineOrCircle) (h : Γ.c₃ = 0) (ζ : ℂ) :
    ∃ l : ℝ, Γ.sigma ζ = ζ - l * Γ.B := by
  have hN := adaptedCount_line_normSq_ne_zero Γ h
  have hB : Γ.B ≠ 0 := by
    intro hB
    apply hN
    rw [hB]
    simp
  have hcB : conj Γ.B ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hB
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l * (Γ.B.re * Γ.B.re + Γ.B.im * Γ.B.im) =
      2 * (Γ.B.re * ζ.re + Γ.B.im * ζ.im) + Γ.c₀ := ⟨_, div_mul_cancel₀ _ hN⟩
  refine ⟨l, ?_⟩
  have hs : Γ.sigma ζ = -(Γ.B * conj ζ + Γ.c₀) / conj Γ.B := by
    simp [LineOrCircle.sigma, h]
  rw [hs, div_eq_iff hcB]
  apply Complex.ext
  · simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination hl
  · simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

private theorem adaptedCount_sigma_re_im (Γ : LineOrCircle) (h : Γ.c₃ = 0) (ζ : ℂ) :
    ∃ l : ℝ, (Γ.sigma ζ).re = ζ.re - l * Γ.B.re ∧ (Γ.sigma ζ).im = ζ.im - l * Γ.B.im := by
  obtain ⟨l, hl⟩ := adaptedCount_sigma_line Γ h ζ
  refine ⟨l, ?_, ?_⟩ <;> rw [hl] <;> simp

/-- A line through a pair of distinct mirror images is perpendicular to the mirror. -/
private theorem adaptedCount_perp (Γ₁ Γ₂ : LineOrCircle) (h₁ : Γ₁.c₃ = 0) (h₂ : Γ₂.c₃ = 0)
    {x : ℂ} (hx : x ∈ Γ₂.carrier) (hσ : Γ₁.sigma x ∈ Γ₂.carrier) (hne : x ≠ Γ₁.sigma x) :
    (conj Γ₁.B * Γ₂.B).re = 0 := by
  obtain ⟨l, hre, him⟩ := adaptedCount_sigma_re_im Γ₁ h₁ x
  have hl : l ≠ 0 := by
    rintro rfl
    apply hne
    apply Complex.ext
    · rw [hre]; ring
    · rw [him]; ring
  rw [adaptedCount_mem_carrier_iff, h₂, zero_mul, zero_add] at hx hσ
  rw [hre, him] at hσ
  have key : l * (Γ₁.B.re * Γ₂.B.re + Γ₁.B.im * Γ₂.B.im) = 0 := by
    linear_combination (hx - hσ) / 2
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hl
  · linear_combination h

/-- The reflection in a line preserves every perpendicular line. -/
private theorem adaptedCount_sigma_mem_iff (Γ₁ Γ₂ : LineOrCircle) (h₁ : Γ₁.c₃ = 0)
    (h₂ : Γ₂.c₃ = 0) (hperp : (conj Γ₁.B * Γ₂.B).re = 0) (ζ : ℂ) :
    Γ₁.sigma ζ ∈ Γ₂.carrier ↔ ζ ∈ Γ₂.carrier := by
  obtain ⟨l, hre, him⟩ := adaptedCount_sigma_re_im Γ₁ h₁ ζ
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hperp
  rw [adaptedCount_mem_carrier_iff, adaptedCount_mem_carrier_iff, h₂, hre, him]
  constructor <;> intro h
  · linear_combination h + 2 * l * hperp
  · linear_combination h - 2 * l * hperp

private theorem adaptedCount_diff_le_four (Γ : LineOrCircle) (A : Set ℂ) (h : Γ.Adapted A) :
    (A \ Γ.carrier).encard ≤ 4 := by
  rcases h with ⟨-, p, q, hT⟩ | ⟨-, p, -, hT⟩
  · exact (Set.encard_le_encard hT).trans (adaptedCount_encard_four_le _ _ _ _)
  · exact ((Set.encard_le_encard hT).trans (adaptedCount_encard_three_le _ _ _)).trans
      (by norm_num)

private theorem adaptedCount_cover (A C₁ C₂ : Set ℂ) :
    A ⊆ (A ∩ C₁ ∩ C₂) ∪ ((A \ C₁) ∩ C₂) ∪ (A \ C₂) := by
  intro x hx
  by_cases h2 : x ∈ C₂
  · by_cases h1 : x ∈ C₁
    · exact Or.inl (Or.inl ⟨⟨hx, h1⟩, h2⟩)
    · exact Or.inl (Or.inr ⟨⟨hx, h1⟩, h2⟩)
  · exact Or.inr ⟨hx, h2⟩

/-! ### The targets -/

/-- A set of at least eight points on a line is adapted to no other line or circle. -/
theorem adapted_of_subset_line (A : Set ℂ) (hA : 8 ≤ A.encard) (Γ₀ Γ : LineOrCircle)
    (hl : Γ₀.c₃ = 0) (hsub : A ⊆ Γ₀.carrier) (h : Γ.Adapted A) : Γ.carrier = Γ₀.carrier := by
  by_contra hne
  have h4 := adaptedCount_diff_le_four Γ A h
  have h2 : (A ∩ Γ.carrier).encard ≤ 2 := by
    apply adaptedCount_encard_le_two
    rintro a ⟨haA, ha⟩ b ⟨hbA, hb⟩ c ⟨hcA, hc⟩
    by_cases hc₃ : Γ.c₃ = 0
    · by_contra hcon
      simp only [not_or] at hcon
      exact hne (adaptedCount_line_line Γ Γ₀ hc₃ hl ha hb (hsub haA) (hsub hbA) hcon.1)
    · exact adaptedCount_line_circle Γ₀ Γ hl hc₃ (hsub haA) (hsub hbA) (hsub hcA) ha hb hc
  have h6 : A.encard ≤ 4 + 2 := by
    rw [← Set.encard_sdiff_add_encard_inter A Γ.carrier]
    exact add_le_add h4 h2
  exact absurd (hA.trans h6) (by norm_num)

/-- A set of at least eight points is adapted to at most one circle. -/
theorem adapted_circle_unique (A : Set ℂ) (hA : 8 ≤ A.encard) (Γ₁ Γ₂ : LineOrCircle)
    (hc₁ : Γ₁.c₃ ≠ 0) (hc₂ : Γ₂.c₃ ≠ 0) (h₁ : Γ₁.Adapted A) (h₂ : Γ₂.Adapted A) :
    Γ₁.carrier = Γ₂.carrier := by
  by_contra hne
  rcases h₁ with ⟨h0, -⟩ | ⟨-, p, hp, hT⟩
  · exact hc₁ h0
  rcases h₂ with ⟨h0, -⟩ | ⟨-, p', -, hT'⟩
  · exact hc₂ h0
  have hX : (A ∩ Γ₁.carrier ∩ Γ₂.carrier).encard ≤ 2 := by
    apply adaptedCount_encard_le_two
    rintro a ⟨⟨-, ha₁⟩, ha₂⟩ b ⟨⟨-, hb₁⟩, hb₂⟩ c ⟨⟨-, hc₁'⟩, hc₂'⟩
    by_contra hcon
    simp only [not_or] at hcon
    exact hne (adaptedCount_circle_circle Γ₁ Γ₂ hc₁ hc₂ ha₁ hb₁ hc₁' ha₂ hb₂ hc₂'
      hcon.1 hcon.2.1 hcon.2.2)
  have hY : ((A \ Γ₁.carrier) ∩ Γ₂.carrier).encard ≤ 2 := by
    apply adaptedCount_encard_le_two
    rintro a ⟨haT, ha₂⟩ b ⟨hbT, hb₂⟩ c ⟨hcT, hc₂'⟩
    by_contra hcon
    simp only [not_or] at hcon
    have ha := hT haT
    have hb := hT hbT
    have hc := hT hcT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    obtain ⟨m₁, m₂, m₃, -, n₂, n₃⟩ := adaptedCount_pigeon_three (· ∈ Γ₂.carrier)
      hcon.1 hcon.2.1 hcon.2.2 ha hb hc ha₂ hb₂ hc₂'
    rcases adaptedCount_circle_orbit Γ₁ Γ₂ hc₁ hc₂ hp m₁ m₂ m₃ with h | h
    · exact n₂ h.symm
    · exact n₃ h.symm
  have hZ : (A \ Γ₂.carrier).encard ≤ 3 :=
    (Set.encard_le_encard hT').trans (adaptedCount_encard_three_le _ _ _)
  have h7 := adaptedCount_union_three (adaptedCount_cover A Γ₁.carrier Γ₂.carrier) hX hY hZ
  exact absurd (hA.trans h7) (by norm_num)

/-- If a set of at least eight points is adapted to two different lines, then the lines are
perpendicular and the set is contained in their union. -/
theorem adapted_two_lines (A : Set ℂ) (hA : 8 ≤ A.encard) (Γ₁ Γ₂ : LineOrCircle)
    (hl₁ : Γ₁.c₃ = 0) (hl₂ : Γ₂.c₃ = 0) (h₁ : Γ₁.Adapted A) (h₂ : Γ₂.Adapted A)
    (hne : Γ₁.carrier ≠ Γ₂.carrier) :
    (conj Γ₁.B * Γ₂.B).re = 0 ∧ A ⊆ Γ₁.carrier ∪ Γ₂.carrier := by
  have hZ := adaptedCount_diff_le_four Γ₂ A h₂
  rcases h₁ with ⟨-, p, q, hT⟩ | ⟨h0, -⟩
  swap
  · exact absurd hl₁ h0
  have hX : (A ∩ Γ₁.carrier ∩ Γ₂.carrier).encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨⟨-, ha₁⟩, ha₂⟩ ⟨⟨-, hb₁⟩, hb₂⟩
    by_contra hab
    exact hne (adaptedCount_line_line Γ₁ Γ₂ hl₁ hl₂ ha₁ hb₁ ha₂ hb₂ hab)
  have hY : 2 < ((A \ Γ₁.carrier) ∩ Γ₂.carrier).encard := by
    by_contra hcon
    rw [not_lt] at hcon
    have h7 := adaptedCount_union_three (adaptedCount_cover A Γ₁.carrier Γ₂.carrier) hX hcon hZ
    exact absurd (hA.trans h7) (by norm_num)
  obtain ⟨a, b, c, ⟨haT, ha₂⟩, ⟨hbT, hb₂⟩, ⟨hcT, hc₂⟩, hab, hac, hbc⟩ :=
    adaptedCount_exists_three hY
  have ha := hT haT
  have hb := hT hbT
  have hc := hT hcT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  obtain ⟨hpair, hp, hq⟩ := adaptedCount_pigeon_four (· ∈ Γ₂.carrier) hab hac hbc ha hb hc
    ha₂ hb₂ hc₂
  have hperp : (conj Γ₁.B * Γ₂.B).re = 0 := by
    rcases hpair with ⟨m₁, m₂, n⟩ | ⟨m₁, m₂, n⟩
    · exact adaptedCount_perp Γ₁ Γ₂ hl₁ hl₂ m₁ m₂ n
    · exact adaptedCount_perp Γ₁ Γ₂ hl₁ hl₂ m₁ m₂ n
  have hinv := adaptedCount_sigma_mem_iff Γ₁ Γ₂ hl₁ hl₂ hperp
  have hp₁ : p ∈ Γ₂.carrier := by
    rcases hp with h | h
    · exact h
    · exact (hinv p).mp h
  have hq₁ : q ∈ Γ₂.carrier := by
    rcases hq with h | h
    · exact h
    · exact (hinv q).mp h
  refine ⟨hperp, ?_⟩
  intro x hx
  by_cases h1 : x ∈ Γ₁.carrier
  · exact Or.inl h1
  · right
    have hx' := hT ⟨hx, h1⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    rcases hx' with h | h | h | h <;> rw [h]
    · exact hp₁
    · exact (hinv p).mpr hp₁
    · exact hq₁
    · exact (hinv q).mpr hq₁

/-- Two different lines and a third line or circle, all different. -/
private theorem adaptedCount_three_aux (A : Set ℂ) (hA : 8 ≤ A.encard)
    (Γ₁ Γ₂ Γ₃ : LineOrCircle) (hl₁ : Γ₁.c₃ = 0) (hl₂ : Γ₂.c₃ = 0) (h₁ : Γ₁.Adapted A)
    (h₂ : Γ₂.Adapted A) (h₃ : Γ₃.Adapted A) (h12 : Γ₁.carrier ≠ Γ₂.carrier)
    (h13 : Γ₁.carrier ≠ Γ₃.carrier) (h23 : Γ₂.carrier ≠ Γ₃.carrier) : False := by
  obtain ⟨hp12, hsub⟩ := adapted_two_lines A hA Γ₁ Γ₂ hl₁ hl₂ h₁ h₂ h12
  by_cases hl₃ : Γ₃.c₃ = 0
  · -- three pairwise perpendicular lines
    obtain ⟨hp13, -⟩ := adapted_two_lines A hA Γ₁ Γ₃ hl₁ hl₃ h₁ h₃ h13
    obtain ⟨hp23, -⟩ := adapted_two_lines A hA Γ₂ Γ₃ hl₂ hl₃ h₂ h₃ h23
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hp12 hp13 hp23
    have hN₁ := adaptedCount_line_normSq_ne_zero Γ₁ hl₁
    have hN₂ := adaptedCount_line_normSq_ne_zero Γ₂ hl₂
    have hN₃ := adaptedCount_line_normSq_ne_zero Γ₃ hl₃
    have hcross : Γ₂.B.re * Γ₃.B.im - Γ₃.B.re * Γ₂.B.im = 0 := by
      apply mul_left_cancel₀ hN₁
      linear_combination (Γ₁.B.re * Γ₃.B.im - Γ₁.B.im * Γ₃.B.re) * hp12 -
        (Γ₁.B.re * Γ₂.B.im - Γ₁.B.im * Γ₂.B.re) * hp13
    have hprod : (Γ₂.B.re * Γ₂.B.re + Γ₂.B.im * Γ₂.B.im) *
        (Γ₃.B.re * Γ₃.B.re + Γ₃.B.im * Γ₃.B.im) = 0 := by
      linear_combination (Γ₂.B.re * Γ₃.B.re + Γ₂.B.im * Γ₃.B.im) * hp23 +
        (Γ₂.B.re * Γ₃.B.im - Γ₃.B.re * Γ₂.B.im) * hcross
    rcases mul_eq_zero.mp hprod with h | h
    · exact hN₂ h
    · exact hN₃ h
  · -- two lines and a circle
    have hZ : (A \ Γ₃.carrier).encard ≤ 3 := by
      rcases h₃ with ⟨h0, -⟩ | ⟨-, p, -, hT⟩
      · exact absurd h0 hl₃
      · exact (Set.encard_le_encard hT).trans (adaptedCount_encard_three_le _ _ _)
    have hX : (Γ₁.carrier ∩ Γ₃.carrier).encard ≤ 2 := by
      apply adaptedCount_encard_le_two
      rintro a ⟨ha₁, ha₃⟩ b ⟨hb₁, hb₃⟩ c ⟨hc₁, hc₃⟩
      exact adaptedCount_line_circle Γ₁ Γ₃ hl₁ hl₃ ha₁ hb₁ hc₁ ha₃ hb₃ hc₃
    have hY : (Γ₂.carrier ∩ Γ₃.carrier).encard ≤ 2 := by
      apply adaptedCount_encard_le_two
      rintro a ⟨ha₁, ha₃⟩ b ⟨hb₁, hb₃⟩ c ⟨hc₁, hc₃⟩
      exact adaptedCount_line_circle Γ₂ Γ₃ hl₂ hl₃ ha₁ hb₁ hc₁ ha₃ hb₃ hc₃
    have hcov : A ⊆ (Γ₁.carrier ∩ Γ₃.carrier) ∪ (Γ₂.carrier ∩ Γ₃.carrier) ∪
        (A \ Γ₃.carrier) := by
      intro x hx
      by_cases h3 : x ∈ Γ₃.carrier
      · rcases hsub hx with h | h
        · exact Or.inl (Or.inl ⟨h, h3⟩)
        · exact Or.inl (Or.inr ⟨h, h3⟩)
      · exact Or.inr ⟨hx, h3⟩
    have h7 := adaptedCount_union_three hcov hX hY hZ
    exact absurd (hA.trans h7) (by norm_num)

/-- **Lemma 6.1 of the note**: among three lines or circles to which a set of at least eight
points is adapted, two are equal.  So the set `𝒢(A)` has at most two elements. -/
theorem adapted_carrier_le_two (A : Set ℂ) (hA : 8 ≤ A.encard) (Γ₁ Γ₂ Γ₃ : LineOrCircle)
    (h₁ : Γ₁.Adapted A) (h₂ : Γ₂.Adapted A) (h₃ : Γ₃.Adapted A) :
    Γ₁.carrier = Γ₂.carrier ∨ Γ₁.carrier = Γ₃.carrier ∨ Γ₂.carrier = Γ₃.carrier := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h12, h13, h23⟩ := hcon
  by_cases hl₁ : Γ₁.c₃ = 0
  · by_cases hl₂ : Γ₂.c₃ = 0
    · exact adaptedCount_three_aux A hA Γ₁ Γ₂ Γ₃ hl₁ hl₂ h₁ h₂ h₃ h12 h13 h23
    · by_cases hl₃ : Γ₃.c₃ = 0
      · exact adaptedCount_three_aux A hA Γ₁ Γ₃ Γ₂ hl₁ hl₃ h₁ h₃ h₂ h13 h12 (Ne.symm h23)
      · exact h23 (adapted_circle_unique A hA Γ₂ Γ₃ hl₂ hl₃ h₂ h₃)
  · by_cases hl₂ : Γ₂.c₃ = 0
    · by_cases hl₃ : Γ₃.c₃ = 0
      · exact adaptedCount_three_aux A hA Γ₂ Γ₃ Γ₁ hl₂ hl₃ h₂ h₃ h₁ h23 (Ne.symm h12)
          (Ne.symm h13)
      · exact h13 (adapted_circle_unique A hA Γ₁ Γ₃ hl₁ hl₃ h₁ h₃)
    · exact h12 (adapted_circle_unique A hA Γ₁ Γ₂ hl₁ hl₂ h₁ h₂)

end LineOrCircle

end CrossDist
