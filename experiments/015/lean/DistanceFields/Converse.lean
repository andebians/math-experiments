import DistanceFields.Sides
import DistanceFields.Poles
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section
open Matrix IntermediateField
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Theorem 2: every totally real field within the bound occurs -/

/-- The case `K = ℚ`: rational points on `x_{i₀}² = 1` times the grid on one side, a thinned
grid on the other. -/
theorem converse_rational [Nonempty ι] (δ : ℕ)
    (hδ : δ + Fintype.card ι + 1 ≤ Module.finrank ℝ (quadFun ι)) :
    ∃ A B : Set (ι → ℝ), A.Finite ∧ B.Finite ∧ affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) ∧ defect A = 1 ∧ defect B = δ ∧
      distField A B = ⊥ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hu : ∀ i : ι, (0 : ℝ) < (fun _ : ι => (1 : ℝ)) i := fun _ => one_pos
  obtain ⟨X, hX1, hX2, hX3, hX4, hX5⟩ := sideA {i₀} i₀ (Finset.mem_singleton_self _)
    (fun _ => 1) (fun _ _ => one_pos) (fun _ => 1) hu (fun _ _ => rfl) {Pi.single i₀ 1}
    (Set.finite_singleton _) (by
      rintro ξ rfl
      refine ⟨by simp, fun i hi => ?_⟩
      have : i ≠ i₀ := by simpa using hi
      left; simp [Pi.single_apply, this]) (Set.singleton_nonempty _)
  obtain ⟨Y, hY1, hY2, hY3, hY4⟩ :=
    sideB (∅ : Finset ι) (fun _ => 1) hu (fun _ _ => rfl) δ (by simp) hδ
  have hc : ∀ ξ ∈ X, ∀ y ∈ Y,
      ∃ q : ℚ, sqDist (ptA (fun _ => 1) ξ) (ptB (fun _ => 1) y) = q := by
    intro ξ _ y _
    refine ⟨∑ i, (ξ i - y i) ^ 2, ?_⟩
    simp [sqDist, ptA, ptB]
  refine ⟨_, _, hX3.image _, hY2.image _, hX4, hY3, ?_, hX5, hY4, ?_⟩
  · rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨y, hy, rfl⟩; exact hc ξ hξ y hy
  · exact le_bot_iff.mp (distField_le ⊥ _ (fun _ => one_ne_zero)
      (fun _ => by simp only [one_pow]; exact one_mem _) X Y hc)

/-- **Theorem 2.** Let `0 ≤ δ ≤ N - r - 1` and let `F ⊆ ℝ` be a totally real number field of
degree at most `1 + min {r, δ}`. Then there are finite sets `A`, `B`, each spanning affinely,
with rational squared cross-distances, `δ(A) = 1`, `δ(B) = δ`, and field of squared distances
exactly `F`. -/
theorem converse [Nonempty ι] (δ : ℕ)
    (hδ : δ + Fintype.card ι + 1 ≤ (Fintype.card ι + 1) * (Fintype.card ι + 2) / 2)
    (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (htr : ∀ σ : F →+* ℂ, ∀ x, (σ x).im = 0)
    (hdeg : Module.finrank ℚ F ≤ 1 + min (Fintype.card ι) δ) :
    ∃ A B : Set (ι → ℝ), A.Finite ∧ B.Finite ∧ affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) ∧ defect A = 1 ∧ defect B = δ ∧
      distField A B = F := by
  rw [← finrank_quadFun] at hδ
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℚ F = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hF : F = ⊥ := IntermediateField.finrank_eq_one_iff.mp (by rw [hk, hk0])
    rw [hF]
    exact converse_rational δ hδ
  · obtain ⟨θ, s, ρ, C, i₀, κ, hθ, hs, hρ, hsec, hκ, hκ2⟩ := exists_poles F htr k hk hk1
    have hkr : k ≤ Fintype.card ι := by have := min_le_left (Fintype.card ι) δ; omega
    have hkδ : k ≤ δ := by have := min_le_right (Fintype.card ι) δ; omega
    obtain ⟨e⟩ : Nonempty (Fin k ↪ ι) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hkr)
    set P : Finset ι := Finset.univ.map e with hP
    set s' : ι → ℚ := Function.extend e s 0 with hs'd
    set ρ' : ι → ℚ := Function.extend e ρ 1 with hρ'd
    have hs'e : ∀ j, s' (e j) = s j := fun j => e.injective.extend_apply _ _ j
    have hρ'e : ∀ j, ρ' (e j) = ρ j := fun j => e.injective.extend_apply _ _ j
    have hPmem : ∀ i ∈ P, ∃ j, e j = i := by
      intro i hi; simpa [hP] using hi
    have hs' : ∀ i ∈ P, (s' i : ℝ) < θ := by
      intro i hi; obtain ⟨j, rfl⟩ := hPmem i hi; rw [hs'e]; exact hs j
    have hρ' : ∀ i ∈ P, 0 < ρ' i := by
      intro i hi; obtain ⟨j, rfl⟩ := hPmem i hi; rw [hρ'e]; exact hρ j
    have hsec' : θ + ∑ i ∈ P, (ρ' i : ℝ) / (θ - s' i) = C := by
      rw [hP, Finset.sum_map]; simp only [hs'e, hρ'e]; exact hsec
    have hquot : ∀ i ∈ P, 0 < (θ - s' i) / (ρ' i : ℝ) := fun i hi =>
      div_pos (sub_pos.mpr (hs' i hi)) (by exact_mod_cast hρ' i hi)
    set u : ι → ℝ := fun i => if i ∈ P then Real.sqrt ((θ - s' i) / ρ' i) else 1 with hu
    have hupos : ∀ i, 0 < u i := by
      intro i
      by_cases hi : i ∈ P
      · simp only [hu, if_pos hi]; exact Real.sqrt_pos.mpr (hquot i hi)
      · simp [hu, hi]
    have hu1 : ∀ i ∉ P, u i = 1 := fun i hi => by simp [hu, hi]
    have huP : ∀ i ∈ P, u i ^ 2 = (θ - s' i) / ρ' i := fun i hi => by
      simp only [hu, if_pos hi]; exact Real.sq_sqrt (hquot i hi).le
    have hu0 : ∀ i, u i ≠ 0 := fun i => (hupos i).ne'
    have hi₀ : e i₀ ∈ P := by simp [hP]
    have hpm : ∀ t : ℚ, t ^ 2 = κ ^ 2 → (Pi.single (e i₀) t : ι → ℚ) ∈ ellQ P ρ' := by
      intro t ht
      refine ⟨?_, fun i hi => ?_⟩
      · rw [Finset.sum_eq_single_of_mem (e i₀) hi₀]
        · rw [Pi.single_eq_same, hρ'e, hκ2, ht]; exact div_self (pow_ne_zero 2 hκ.ne')
        · intro l _ hl; simp [Pi.single_apply, hl]
      · have : i ≠ e i₀ := fun h => hi (h ▸ hi₀)
        left; simp [Pi.single_apply, this]
    obtain ⟨X, hX1, hX2, hX3, hX4, hX5⟩ := sideA P (e i₀) hi₀ ρ' hρ' u hupos hu1
      {Pi.single (e i₀) κ, Pi.single (e i₀) (-κ)} (by simp) (by
        rintro ξ (rfl | rfl)
        · exact hpm κ rfl
        · exact hpm (-κ) (by ring)) ⟨_, Set.mem_insert _ _⟩
    obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := sideB P u hupos hu1 δ (by simpa [hP] using hkδ) hδ
    have hc : ∀ ξ ∈ X, ∀ y ∈ Y, ∃ q : ℚ, sqDist (ptA u ξ) (ptB u y) = q := fun ξ hξ y hy =>
      cross_rational P s' ρ' θ C hs' hρ' hsec' u hu0 huP hu1 ξ (hX2 hξ) y (hY1 hy)
    have hθF : θ ∈ F := by rw [← hθ]; exact mem_adjoin_simple_self ℚ θ
    refine ⟨_, _, hX3.image _, hY2.image _, hX4, hY3, ?_, hX5, hY4, le_antisymm ?_ ?_⟩
    · rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨y, hy, rfl⟩; exact hc ξ hξ y hy
    · apply distField_le F u hu0 _ X Y hc
      intro i
      by_cases hi : i ∈ P
      · rw [huP i hi]; exact div_mem (sub_mem hθF (rat_mem F _)) (rat_mem F _)
      · rw [hu1 i hi, one_pow]; exact one_mem _
    · have hd : sqDist (ptA u (Pi.single (e i₀) κ)) (ptA u (Pi.single (e i₀) (-κ))) ∈
          distField (ptA u '' X) (ptB u '' Y) := by
        apply subset_adjoin
        exact ⟨_, Or.inl ⟨_, hX1 (Set.mem_insert _ _), rfl⟩, _,
          Or.inl ⟨_, hX1 (Set.mem_insert_of_mem _ rfl), rfl⟩, rfl⟩
      have hval : sqDist (ptA u (Pi.single (e i₀) κ)) (ptA u (Pi.single (e i₀) (-κ))) =
          4 * (θ - s i₀) := by
        simp only [sqDist, ptA]
        rw [Finset.sum_eq_single (e i₀)]
        · simp only [Pi.single_eq_same]
          have h1 : u (e i₀) ^ 2 = (θ - s i₀) / (κ : ℝ) ^ 2 := by
            rw [huP _ hi₀, hs'e, hρ'e, hκ2]; push_cast; rfl
          have hκ0 : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ.ne'
          push_cast
          have h2 : (u (e i₀) * (κ : ℝ) - u (e i₀) * -(κ : ℝ)) ^ 2 =
              4 * (u (e i₀) ^ 2 * (κ : ℝ) ^ 2) := by ring
          rw [h2, h1]; field_simp
        · intro l _ hl; simp [Pi.single_apply, hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hval] at hd
      have hθd : θ ∈ distField (ptA u '' X) (ptB u '' Y) := by
        have h3 : θ = 4 * (θ - s i₀) / 4 + s i₀ := by ring
        rw [h3]
        exact add_mem (div_mem hd (by simpa using rat_mem _ 4)) (rat_mem _ _)
      rw [← hθ]
      exact adjoin_simple_le_iff.mpr hθd

end DistanceFields
