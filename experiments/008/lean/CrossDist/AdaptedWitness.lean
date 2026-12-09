/-
Lemma 6.2 of the note (a witness of three or four points for "not adapted"), and the monotonicity
of "adapted".
-/
import CrossDist.RealCircles

set_option autoImplicit false

open scoped ComplexConjugate

namespace CrossDist

namespace LineOrCircle

/-- A set of four points has at most four elements. -/
private theorem adaptedWitness_encard_four_le {α : Type*} (x₁ x₂ x₃ x₄ : α) :
    ({x₁, x₂, x₃, x₄} : Set α).encard ≤ 4 := by
  classical
  have h : ({x₁, x₂, x₃, x₄} : Set α) = ↑({x₁, x₂, x₃, x₄} : Finset α) := by
    simp
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_le_four

/-- Three points which are not collinear are pairwise distinct. -/
private theorem adaptedWitness_encard_three {a b d : ℂ}
    (h : ¬ Collinear ℝ ({a, b, d} : Set ℂ)) : ({a, b, d} : Set ℂ).encard = 3 := by
  have hab : a ≠ b := by
    rintro rfl
    apply h
    have h1 : ({a, a, d} : Set ℂ) = {a, d} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [h1]
    exact collinear_pair ℝ a d
  have had : a ≠ d := by
    rintro rfl
    apply h
    have h1 : ({a, b, a} : Set ℂ) = {a, b} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [h1]
    exact collinear_pair ℝ a b
  have hbd : b ≠ d := by
    rintro rfl
    apply h
    have h1 : ({a, b, b} : Set ℂ) = {a, b} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [h1]
    exact collinear_pair ℝ a b
  rw [Set.encard_eq_three]
  exact ⟨a, b, d, hab, had, hbd, rfl⟩

/-- A set which is not contained in a line contains, together with two distinct points `a` and
`b`, a point which does not lie on the line through `a` and `b`. -/
private theorem adaptedWitness_exists_not_collinear {A : Set ℂ} (hA : ¬ Collinear ℝ A) {a b : ℂ}
    (ha : a ∈ A) (hab : a ≠ b) : ∃ d ∈ A, ¬ Collinear ℝ ({a, b, d} : Set ℂ) := by
  by_contra hcon
  apply hA
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, fun d hd => ?_⟩
  have h : Collinear ℝ ({a, b, d} : Set ℂ) := by
    by_contra h
    exact hcon ⟨d, hd, h⟩
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv d (by simp)
  have hr₁0 : r₁ ≠ 0 := by
    rintro rfl
    apply hab
    rw [hr₁]
    simp
  refine ⟨r₂ / r₁, ?_⟩
  rw [hr₂, hr₁]
  simp only [vadd_eq_add, add_sub_cancel_right, smul_smul]
  rw [div_mul_cancel₀ _ hr₁0]

/-- First assertion of Lemma 6.1 of the note: a subset of a set adapted to `Γ` is adapted to `Γ`. -/
theorem Adapted.mono {Γ : LineOrCircle} {A A' : Set ℂ} (h : Γ.Adapted A) (hsub : A' ⊆ A) :
    Γ.Adapted A' := by
  rcases h with ⟨hc, p, q, hpq⟩ | ⟨hc, p, hp, hpq⟩
  · exact Or.inl ⟨hc, p, q, (Set.sdiff_subset_sdiff_left hsub).trans hpq⟩
  · exact Or.inr ⟨hc, p, hp, (Set.sdiff_subset_sdiff_left hsub).trans hpq⟩

/-- **Lemma 6.2 of the note**: if `A` is not contained in a line and not adapted to the line or
circle `Γ`, then some subset of `A` with three or four points is not contained in a line and not
adapted to `Γ`. -/
theorem exists_small_not_adapted (A : Set ℂ) (hA : ¬ Collinear ℝ A) (Γ : LineOrCircle)
    (hΓ : ¬ Γ.Adapted A) :
    ∃ F : Set ℂ, F ⊆ A ∧ 3 ≤ F.encard ∧ F.encard ≤ 4 ∧ ¬ Collinear ℝ F ∧ ¬ Γ.Adapted F := by
  by_cases hc : Γ.c₃ = 0
  · -- a line: three points of `A` outside the line in three different orbits of the reflection
    obtain ⟨hinv, -, -⟩ := sigma_line Γ hc
    have key : ∀ p q : ℂ, ∃ x ∈ A, x ∉ Γ.carrier ∧ x ≠ p ∧ x ≠ Γ.sigma p ∧ x ≠ q ∧
        x ≠ Γ.sigma q := by
      intro p q
      by_contra hcon
      apply hΓ
      refine Or.inl ⟨hc, p, q, ?_⟩
      rintro x ⟨hxA, hx⟩
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact hcon ⟨x, hxA, hx, hmem⟩
    obtain ⟨a, haA, ha, -⟩ := key 0 0
    obtain ⟨b, hbA, hb, hba, hbσa, -⟩ := key a a
    obtain ⟨c, hcA, hcΓ, hca, hcσa, hcb, hcσb⟩ := key a b
    -- two points of the same orbit
    have orb : ∀ p x y : ℂ, (x = p ∨ x = Γ.sigma p) → (y = p ∨ y = Γ.sigma p) →
        (y = x ∨ y = Γ.sigma x) := by
      intro p x y hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (hy.trans hx.symm)
      · exact Or.inr (by rw [hy, hx])
      · exact Or.inr (by rw [hy, hx, hinv])
      · exact Or.inl (hy.trans hx.symm)
    have hab : ∀ p : ℂ, (a = p ∨ a = Γ.sigma p) → (b = p ∨ b = Γ.sigma p) → False := by
      intro p h1 h2
      rcases orb p a b h1 h2 with h | h
      · exact hba h
      · exact hbσa h
    have hac : ∀ p : ℂ, (a = p ∨ a = Γ.sigma p) → (c = p ∨ c = Γ.sigma p) → False := by
      intro p h1 h2
      rcases orb p a c h1 h2 with h | h
      · exact hca h
      · exact hcσa h
    have hbc : ∀ p : ℂ, (b = p ∨ b = Γ.sigma p) → (c = p ∨ c = Γ.sigma p) → False := by
      intro p h1 h2
      rcases orb p b c h1 h2 with h | h
      · exact hcb h
      · exact hcσb h
    -- no set containing `a`, `b`, `c` is adapted to the line
    have hnot : ∀ F : Set ℂ, a ∈ F → b ∈ F → c ∈ F → ¬ Γ.Adapted F := by
      intro F haF hbF hcF hF
      rcases hF with ⟨-, p, q, hpq⟩ | ⟨hc', -⟩
      · have ha' : a ∈ ({p, Γ.sigma p, q, Γ.sigma q} : Set ℂ) := hpq ⟨haF, ha⟩
        have hb' : b ∈ ({p, Γ.sigma p, q, Γ.sigma q} : Set ℂ) := hpq ⟨hbF, hb⟩
        have hc' : c ∈ ({p, Γ.sigma p, q, Γ.sigma q} : Set ℂ) := hpq ⟨hcF, hcΓ⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← or_assoc] at ha' hb' hc'
        rw [or_assoc] at ha' hb' hc'
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc'
        · exact hab p ha' hb'
        · exact hab p ha' hb'
        · exact hac p ha' hc'
        · exact hbc q hb' hc'
        · exact hbc p hb' hc'
        · exact hac q ha' hc'
        · exact hab q ha' hb'
        · exact hab q ha' hb'
      · exact hc' hc
    by_cases hcol : Collinear ℝ ({a, b, c} : Set ℂ)
    · -- add a fourth point outside the line through `a` and `b`
      obtain ⟨d, hdA, hd⟩ := adaptedWitness_exists_not_collinear hA haA (Ne.symm hba)
      have hsub : ({a, b, d} : Set ℂ) ⊆ {a, b, c, d} := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto
      refine ⟨{a, b, c, d}, ?_, ?_, adaptedWitness_encard_four_le a b c d, ?_, ?_⟩
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [haA, hbA, hcA, hdA]
      · rw [← adaptedWitness_encard_three hd]
        exact Set.encard_le_encard hsub
      · exact fun h => hd (h.subset hsub)
      · exact hnot _ (by simp) (by simp) (by simp)
    · refine ⟨{a, b, c}, ?_, (adaptedWitness_encard_three hcol).ge, ?_, hcol,
        hnot _ (by simp) (by simp) (by simp)⟩
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        exacts [haA, hbA, hcA]
      · rw [adaptedWitness_encard_three hcol]
        norm_num
  · -- a circle: two points of `A` outside the circle, different from the centre, in two
    -- different orbits of the inversion, and a third point outside the line through them
    obtain ⟨R, hR, -, hsig⟩ := carrier_of_circle Γ hc
    have key : ∀ p : ℂ, p ≠ Γ.centre → ∃ x ∈ A, x ∉ Γ.carrier ∧ x ≠ Γ.centre ∧ x ≠ p ∧
        x ≠ Γ.sigma p := by
      intro p hp
      by_contra hcon
      apply hΓ
      refine Or.inr ⟨hc, p, hp, ?_⟩
      rintro x ⟨hxA, hx⟩
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact hcon ⟨x, hxA, hx, hmem⟩
    obtain ⟨a, haA, ha, hac, -⟩ := key (Γ.centre + 1) (by simp)
    obtain ⟨b, hbA, hb, hbc, hba, hbσa⟩ := key a hac
    obtain ⟨d, hdA, hd⟩ := adaptedWitness_exists_not_collinear hA haA (Ne.symm hba)
    refine ⟨{a, b, d}, ?_, (adaptedWitness_encard_three hd).ge, ?_, hd, ?_⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [haA, hbA, hdA]
    · rw [adaptedWitness_encard_three hd]
      norm_num
    · rintro (⟨hc', -⟩ | ⟨-, p, hp, hpq⟩)
      · exact hc hc'
      · have ha' : a ∈ ({Γ.centre, p, Γ.sigma p} : Set ℂ) := hpq ⟨by simp, ha⟩
        have hb' : b ∈ ({Γ.centre, p, Γ.sigma p} : Set ℂ) := hpq ⟨by simp, hb⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
        -- the inversion is an involution away from the centre
        have hσσ : Γ.sigma (Γ.sigma p) = p := by
          have h1 : Γ.sigma p = EuclideanGeometry.inversion Γ.centre R p := hsig p hp
          have h2 : Γ.sigma p ≠ Γ.centre := by
            rw [h1]
            exact fun h => hp ((EuclideanGeometry.inversion_eq_center hR.ne').mp h)
          rw [hsig _ h2, h1, EuclideanGeometry.inversion_inversion _ hR.ne']
        rcases ha' with ha' | ha' | ha'
        · exact hac ha'
        · rcases hb' with hb' | hb' | hb'
          · exact hbc hb'
          · exact hba (hb'.trans ha'.symm)
          · exact hbσa (by rw [hb', ha'])
        · rcases hb' with hb' | hb' | hb'
          · exact hbc hb'
          · exact hbσa (by rw [ha', hσσ, hb'])
          · exact hba (hb'.trans ha'.symm)

end LineOrCircle

end CrossDist
