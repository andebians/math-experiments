import DistanceFields.Sides
import DistanceFields.Examples

/-! Theorem 3 in every dimension at least two, with both defects prescribed exactly. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.Prescribed
open IntermediateField Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The two scales of the rectangles of Section 7. Both `α²` and `α² + β²` are transcendental. -/
theorem scales : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    α ^ 2 + (α ^ 2)⁻¹ + (β ^ 2 + (β ^ 2)⁻¹) = 40 ∧
    Transcendental ℚ (α ^ 2) ∧ Transcendental ℚ (α ^ 2 + β ^ 2) := by
  obtain ⟨τ, h1, h2, htr⟩ := Dixon.exists_transcendental
  have hτ : 0 < τ := by linarith
  have hinv : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
  obtain ⟨c, hc⟩ : ∃ c, c = 40 - τ - τ⁻¹ := ⟨_, rfl⟩
  have hc2 : 2 ≤ c := by rw [hc]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (c ^ 2 - 4) := ⟨_, rfl⟩
  have hw2 : w ^ 2 = c ^ 2 - 4 := by rw [hw]; exact Real.sq_sqrt (by nlinarith)
  have hw0 : 0 ≤ w := by rw [hw]; exact Real.sqrt_nonneg _
  obtain ⟨m, hm⟩ : ∃ m, m = (c + w) / 2 := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; linarith
  have hminv : m⁻¹ = (c - w) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hm]
    linear_combination (-1 / 4 : ℝ) * hw2
  have hα2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hβ2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hmpos.le
  have hsum : τ + τ⁻¹ + (m + m⁻¹) = 40 := by rw [hminv, hm, hc]; ring
  refine ⟨Real.sqrt τ, Real.sqrt m, Real.sqrt_pos.mpr hτ, Real.sqrt_pos.mpr hmpos, ?_, ?_, ?_⟩
  · rw [hα2, hβ2]; exact hsum
  · rwa [hα2]
  · rw [hα2, hβ2]
    intro hs
    have num (n : ℕ) : IsAlgebraic ℚ (n : ℝ) := isAlgebraic_natCast n
    have hne : 40 - (τ + m) ≠ 0 := by
      have := inv_pos.mpr hτ
      have := inv_pos.mpr hmpos
      intro h; linarith
    have hprod : τ * m = (τ + m) * (40 - (τ + m))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hne]
      have h : 40 - (τ + m) = τ⁻¹ + m⁻¹ := by linarith
      rw [h]; field_simp; ring
    have h40 : IsAlgebraic ℚ (40 - (τ + m)) := by simpa using (num 40).sub hs
    have hp : IsAlgebraic ℚ (τ * m) := by rw [hprod]; exact hs.mul h40.inv
    have hd : IsAlgebraic ℚ ((τ - m) ^ 2) := by
      have e : (τ - m) ^ 2 = (τ + m) ^ 2 - ((4 : ℕ) : ℝ) * (τ * m) := by push_cast; ring
      rw [e]; exact (hs.pow 2).sub ((num 4).mul hp)
    have hd' : IsAlgebraic ℚ (τ - m) := hd.of_pow (by norm_num)
    apply htr
    have e : τ = ((τ + m) + (τ - m)) * (((2 : ℕ) : ℝ))⁻¹ := by push_cast; ring
    rw [e]; exact (hs.add hd').mul (num 2).inv

/-- **Theorem 3 of the manuscript.** For `r ≥ 2` and any two defects between two and
`N - r - 1` there are finite spanning sets with rational squared cross-distances and exactly
these defects whose distance field contains a transcendental number. -/
theorem transcendental (hr : 2 ≤ Fintype.card ι) (δA δB : ℕ) (hA : 2 ≤ δA) (hB : 2 ≤ δB)
    (hA' : δA + Fintype.card ι + 1 ≤ (Fintype.card ι + 1) * (Fintype.card ι + 2) / 2)
    (hB' : δB + Fintype.card ι + 1 ≤ (Fintype.card ι + 1) * (Fintype.card ι + 2) / 2) :
    ∃ A B : Set (ι → ℝ), A.Finite ∧ B.Finite ∧ affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ q : ℚ, sqDist a b = q) ∧ defect A = δA ∧ defect B = δB ∧
      ∃ x ∈ distField A B, Transcendental ℚ x := by
  rw [← finrank_quadFun] at hA' hB'
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  obtain ⟨α, β, ha, hb, hsum, t1, t2⟩ := scales
  let P : Finset ι := {i, j}
  have hP : P.card = 2 := Finset.card_pair hij
  let a : ι → ℝ := fun l => if l = i then α else if l = j then β else 1
  have ai : a i = α := by simp [a]
  have aj : a j = β := by simp [a, hij.symm]
  have pos (l) : 0 < a l := by
    by_cases h : l = i
    · simpa [a, h] using ha
    by_cases g : l = j
    · simpa [a, h, g, hij.symm] using hb
    · simp [a, h, g]
  have a1 (l) (hl : l ∉ P) : a l = 1 := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [a, hl.1, hl.2]
  have pos' (l) : 0 < (a l)⁻¹ := inv_pos.mpr (pos l)
  have a1' (l) (hl : l ∉ P) : (a l)⁻¹ = 1 := by rw [a1 l hl, inv_one]
  obtain ⟨X, hX, fX, sX, dX⟩ := sideB P (fun l => (a l)⁻¹) pos' a1' δA (by omega) hA'
  obtain ⟨Y, hY, fY, sY, dY⟩ := sideB P a pos a1 δB (by omega) hB'
  have sq (z : ι → ℚ) (hz : z ∈ boxQ P) (l) (hl : l ∈ P) : (z l : ℝ) ^ 2 = 1 := by
    rcases hz.1 l hl with h | h <;> simp [h]
  have split (f : ι → ℝ) : ∑ l, f l = f i + f j + ∑ l ∈ Pᶜ, f l := by
    rw [← Finset.sum_add_sum_compl P, Finset.sum_pair hij]
  refine ⟨_, _, fX.image _, fY.image _, sX, sY, ?_, dX, dY, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨40 - 2 * x i * y i - 2 * x j * y j + ∑ l ∈ Pᶜ, (x l - y l) ^ 2, ?_⟩
    have term (l) (hl : l ∈ P) : (ptB (fun l => (a l)⁻¹) x l - ptB a y l) ^ 2 =
        a l ^ 2 + (a l ^ 2)⁻¹ - 2 * x l * y l := by
      have h := (pos l).ne'
      have e : (ptB (fun l => (a l)⁻¹) x l - ptB a y l) ^ 2 =
          a l ^ 2 * (x l : ℝ) ^ 2 + (a l ^ 2)⁻¹ * (y l : ℝ) ^ 2 - 2 * x l * y l := by
        simp only [ptB]; field_simp; ring
      rw [e, sq x (hX hx) l hl, sq y (hY hy) l hl]; ring
    have rest : ∑ l ∈ Pᶜ, (ptB (fun l => (a l)⁻¹) x l - ptB a y l) ^ 2 =
        ∑ l ∈ Pᶜ, ((x l : ℝ) - y l) ^ 2 := by
      apply Finset.sum_congr rfl
      intro l hl
      simp [ptB, a1 l (Finset.mem_compl.mp hl)]
    rw [sqDist, split, term i (by simp [P]), term j (by simp [P]), rest, ai, aj]
    push_cast
    linear_combination hsum
  · -- two points of the first set differ in the coordinate `i`
    obtain ⟨p, hp⟩ : (ptB (fun l => (a l)⁻¹) '' X).Nonempty :=
      (affineSpan_nonempty ℝ).mp (by rw [sX]; exact ⟨0, trivial⟩)
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨z, hz, hne⟩ : ∃ z ∈ X, z i ≠ x i := by
      by_contra! h
      have := perp_zero sX ⟨x, hx, rfl⟩ (v := (Pi.single i 1 : ι → ℝ)) (by
        rintro _ ⟨z, hz, rfl⟩
        simp [ptB, h z hz])
      simpa using congrFun this i
    have hd : sqDist (ptB (fun l => (a l)⁻¹) z) (ptB (fun l => (a l)⁻¹) x) ∈
        distField (ptB (fun l => (a l)⁻¹) '' X) (ptB a '' Y) :=
      subset_adjoin _ _ ⟨_, Or.inl ⟨z, hz, rfl⟩, _, Or.inl ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, hd, ?_⟩
    have val : sqDist (ptB (fun l => (a l)⁻¹) z) (ptB (fun l => (a l)⁻¹) x) =
        α ^ 2 * ((z i : ℝ) - x i) ^ 2 + β ^ 2 * ((z j : ℝ) - x j) ^ 2 +
          ((∑ l ∈ Pᶜ, (z l - x l) ^ 2 : ℚ) : ℝ) := by
      rw [sqDist, split]
      have rest : ∑ l ∈ Pᶜ, (ptB (fun l => (a l)⁻¹) z l - ptB (fun l => (a l)⁻¹) x l) ^ 2 =
          ∑ l ∈ Pᶜ, ((z l : ℝ) - x l) ^ 2 := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [ptB, a1 l (Finset.mem_compl.mp hl)]
      rw [rest]
      simp only [ptB, ai, aj, div_inv_eq_mul]
      push_cast; ring
    have four (u v : ℚ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
        u = v ∨ ((u : ℝ) - v) ^ 2 = 4 := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num
    have e1 := (four _ _ ((hX hz).1 i (by simp [P])) ((hX hx).1 i (by simp [P]))).resolve_left hne
    rw [val, e1]
    intro alg
    have rat (q : ℚ) : IsAlgebraic ℚ (q : ℝ) := by simpa using isAlgebraic_algebraMap (A := ℝ) q
    have h1 := alg.sub (rat (∑ l ∈ Pᶜ, (z l - x l) ^ 2))
    rw [add_sub_cancel_right] at h1
    have h2 := h1.mul (rat (1 / 4))
    rcases four _ _ ((hX hz).1 j (by simp [P])) ((hX hx).1 j (by simp [P])) with h | h
    · apply t1
      convert h2 using 1
      rw [h]; push_cast; ring
    · apply t2
      convert h2 using 1
      rw [h]; push_cast; ring

end DistanceFields.Prescribed
