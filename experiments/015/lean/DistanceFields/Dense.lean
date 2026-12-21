import DistanceFields.Geometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Topology in
/-- Rational points are dense in a rational ellipsoid cylinder that has one rational point:
a continuous function vanishing at the rational points vanishes at the real points. -/
theorem ell_dense (P : Finset ι) (ρ : ι → ℚ) (hρ : ∀ i ∈ P, 0 < ρ i) (ξ₀ : ι → ℚ)
    (h₀ : ∑ i ∈ P, ξ₀ i ^ 2 / ρ i = 1) (z : ι → ℚ) (f : (ι → ℝ) → ℝ) (hfc : Continuous f)
    (hf : ∀ ξ : ι → ℚ, ∑ i ∈ P, ξ i ^ 2 / ρ i = 1 → (∀ i ∉ P, ξ i = z i) →
      f (fun i => (ξ i : ℝ)) = 0) :
    ∀ x : ι → ℝ, ∑ i ∈ P, x i ^ 2 / (ρ i : ℝ) = 1 → (∀ i ∉ P, x i = (z i : ℝ)) → f x = 0 := by
  classical
  intro x hx hxz
  set pq : ι → ℚ := fun i => if i ∈ P then ξ₀ i else z i with hpq
  have hpP : ∀ i ∈ P, pq i = ξ₀ i := fun i hi => by simp [hpq, hi]
  have key : ∀ v : ι → ℚ, ∀ c : ℚ,
      c * (c * (∑ i ∈ P, v i * v i / ρ i) - 2 * ∑ i ∈ P, ξ₀ i * v i / ρ i) = 0 →
      f (fun i => ((pq i - c * (if i ∈ P then v i else 0) : ℚ) : ℝ)) = 0 := by
    intro v c hc
    apply hf
    · have h : ∀ i ∈ P, (pq i - c * (if i ∈ P then v i else 0)) ^ 2 / ρ i =
          ξ₀ i ^ 2 / ρ i - 2 * c * (ξ₀ i * v i / ρ i) + c ^ 2 * (v i * v i / ρ i) := by
        intro i hi; simp only [hpP i hi, hi, ite_true]; ring
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, h₀]
      linear_combination hc
    · intro i hi; simp [hpq, hi]
  let G : (ι → ℝ) → (ι → ℝ) := fun v i => (pq i : ℝ) -
    (2 * (∑ j ∈ P, (ξ₀ j : ℝ) * v j / ρ j) / (∑ j ∈ P, v j * v j / ρ j)) *
      (if i ∈ P then v i else 0)
  have hrat : ∀ v : ι → ℚ, f (G fun i => (v i : ℝ)) = 0 := by
    intro v
    have aux : ∀ b n : ℚ, (2 * b / n) * ((2 * b / n) * n - 2 * b) = 0 := by
      intro b n
      by_cases hn : n = 0
      · simp [hn]
      · field_simp; ring
    have hc := aux (∑ j ∈ P, ξ₀ j * v j / ρ j) (∑ j ∈ P, v j * v j / ρ j)
    have := key v _ hc
    convert this using 2
    funext i
    simp only [G]
    push_cast
    by_cases hi : i ∈ P <;> simp [hi]
  have h₀' : ∑ i ∈ P, (ξ₀ i : ℝ) ^ 2 / (ρ i : ℝ) = 1 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h₀
    push_cast at this
    exact this
  let vs : ι → ℝ := fun i => if i ∈ P then x i - ξ₀ i else 0
  set s : ℝ := ∑ i ∈ P, x i * ξ₀ i / ρ i with hs
  have hn : ∑ j ∈ P, vs j * vs j / ρ j = 2 - 2 * s := by
    have h : ∀ i ∈ P, vs i * vs i / ρ i =
        x i ^ 2 / ρ i - 2 * (x i * ξ₀ i / ρ i) + (ξ₀ i : ℝ) ^ 2 / ρ i := by
      intro i hi; simp only [vs, hi, ite_true]; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hx, h₀']
    ring
  have hb : ∑ j ∈ P, (ξ₀ j : ℝ) * vs j / ρ j = s - 1 := by
    have h : ∀ i ∈ P, (ξ₀ i : ℝ) * vs i / ρ i = x i * ξ₀ i / ρ i - (ξ₀ i : ℝ) ^ 2 / ρ i := by
      intro i hi; simp only [vs, hi, ite_true]; ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, h₀']
  by_cases hz : ∑ j ∈ P, vs j * vs j / ρ j = 0
  · have hnn : ∀ i ∈ P, 0 ≤ vs i * vs i / (ρ i : ℝ) := fun i hi =>
      div_nonneg (mul_self_nonneg _) (by exact_mod_cast (hρ i hi).le)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
    have := key 0 0 (by simp)
    convert this using 2
    funext i
    by_cases hi : i ∈ P
    · have h1 := hall i hi
      have hρi : (ρ i : ℝ) ≠ 0 := by exact_mod_cast (hρ i hi).ne'
      rw [div_eq_zero_iff] at h1
      have h2 : vs i = 0 := by
        rcases h1 with h1 | h1
        · exact mul_self_eq_zero.1 h1
        · exact absurd h1 hρi
      simp only [vs, hi, ite_true] at h2
      simp [hpq, hi]; linarith
    · simp [hpq, hi, hxz i hi]
  · have hGx : G vs = x := by
      funext i
      simp only [G]
      rw [hb, hn]
      rw [hn] at hz
      have h1 : 2 * (s - 1) / (2 - 2 * s) = -1 := by
        rw [div_eq_iff hz]; ring
      rw [h1]
      by_cases hi : i ∈ P
      · simp [vs, hpq, hi]
      · simp [vs, hpq, hi, hxz i hi]
    have hcont : ContinuousAt (fun v => f (G v)) vs := by
      refine hfc.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      refine continuousAt_const.sub (ContinuousAt.mul (ContinuousAt.div ?_ ?_ hz) ?_)
      · exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (continuous_const.mul (continuous_apply j)).div_const _)).continuousAt
      · exact (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).mul (continuous_apply j)).div_const _).continuousAt
      · by_cases hi : i ∈ P
        · simp only [hi, ite_true]; exact (continuous_apply i).continuousAt
        · simp only [hi, ite_false]; exact continuousAt_const
    have hd : DenseRange (fun v : ι → ℚ => fun i => (v i : ℝ)) := by
      intro y
      rw [show Set.range (fun v : ι → ℚ => fun i => (v i : ℝ)) =
        Set.pi Set.univ fun _ : ι => Set.range ((↑) : ℚ → ℝ) from ?_]
      · rw [closure_pi_set]
        intro i _
        exact Rat.denseRange_cast (𝕜 := ℝ) (y i)
      · ext w
        simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · rintro ⟨v, rfl⟩ i; exact ⟨v i, rfl⟩
        · intro h; choose v hv using h; exact ⟨v, funext hv⟩
    rw [← hGx]
    by_contra hne
    have ev := hcont.eventually_ne hne
    have fr := mem_closure_iff_frequently.1 (hd vs)
    obtain ⟨y, ⟨v, rfl⟩, hy⟩ := (fr.and_eventually ev).exists
    exact hy (hrat v)

end DistanceFields
