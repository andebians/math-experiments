/-
The combinatorial part of Proposition 4.8 of the note (added in revision 3): curves of genus at
most one for seven anchors.  The index set of the special values is `Option (Fin 7)`, the seven
anchors and the point at infinity.

What is proved here, from the fields of `FibreData` and the hypothesis `4 g + |Σ| ≤ 4` (the
inequality of Lemma 4.1 of the note, which is not derived in Lean): the bidegree is `(1, 1)` or
`(d, d)` with `d ≥ 3`; for `(d, d)`, `d ≥ 3`, the equalities `∑ μ_i = 4 d`, `4 g + |Σ| = 4`,
`u_i = u_i' = μ_i`, and the fact that every branch through a marked point has `α = β = 1` and lies
outside `Σ` (stated in the note in part (iii), for `d = 3`); for odd `d` the multiplicities; for
`(3, 3)` the points of `Σ` and the points `R_i` with `α = 2` (respectively `β = 2`) in the fibres of
`z` and of `w` over the eight special values, but not that these fibres consist of exactly the
points listed in the note.  At the end: data of bidegree `(3, 3)` that satisfy all these hypotheses
(so the theorems for `d = 3` are not vacuous, and the fields of `FibreData` do not exclude
bidegree `(3, 3)`).

What is NOT proved here: the fields of `FibreData` and the inequality `4 g + |Σ| ≤ 4` (standard
facts of curve theory, see `CurveCombinatorics.lean`); the parts of Proposition 4.8 that need more
than these (that the curve is smooth outside the points `p_i` with `μ_i = 2` and has ordinary nodes
there, that is the statements about delta-invariants; the absence of ramification outside the eight
fibres) and the two types for even `d`; the reality argument and Lemma 4.9 of the note in their
geometric form; and Proposition 4.10 (the exclusion of bidegree `(3, 3)`) and Theorem 4.11, which
use them.
-/
import CrossDist.CurveCombinatorics

set_option autoImplicit false

namespace CrossDist

namespace FibreData

variable {n : ℕ} (D : FibreData n)

/-- The coordinate `z` does not have degree two if `w` has degree at most two, for `n ≥ 7`
anchors (the argument of Proposition 4.5 of the note, with `n` in place of `8`). -/
theorem dz_ne_two_of_le (hn : 7 ≤ n) (h : 4 * D.g + D.oddPts.card ≤ 4) (hdw : D.dw ≤ 2) :
    D.dz ≠ 2 := by
  intro hdz
  have hram := D.ramification_z (by omega)
  have hsum : ∑ i, D.uZ i + ∑ i, D.μ i ≤ D.oddPts.card + ∑ i, D.μ i * D.μ i := by
    calc ∑ i, D.uZ i + ∑ i, D.μ i = ∑ i, (D.uZ i + D.μ i) := Finset.sum_add_distrib.symm
      _ ≤ ∑ i, ((D.oddPts.filter fun P => D.zv P = some i).card + D.μ i * D.μ i) :=
          Finset.sum_le_sum fun i _ => D.uZ_add_mu_le (by omega) hdz i
      _ = ∑ i, (D.oddPts.filter fun P => D.zv P = some i).card + ∑ i, D.μ i * D.μ i :=
          Finset.sum_add_distrib
      _ ≤ _ := Nat.add_le_add_right (D.sum_card_fibre_le D.oddPts) _
  have hsum' : (∑ i, (D.uZ i : ℤ)) + ∑ i, (D.μ i : ℤ) ≤
      D.oddPts.card + ∑ i, (D.μ i : ℤ) * D.μ i := by exact_mod_cast hsum
  have hgen : ∑ i, (D.μ i : ℤ) * D.μ i - ∑ i, (D.μ i : ℤ) ≤
      2 * ((D.dz : ℤ) - 1) * ((D.dw : ℤ) - 1) - 2 * D.g := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring)) D.genus_formula
  have hdz' : (D.dz : ℤ) = 2 := by exact_mod_cast hdz
  have hdw' : (D.dw : ℤ) ≤ 2 := by exact_mod_cast hdw
  have h' : 4 * (D.g : ℤ) + D.oddPts.card ≤ 4 := by exact_mod_cast h
  have hg0 : (0 : ℤ) ≤ D.g := Nat.cast_nonneg _
  have hn' : (7 : ℤ) ≤ n := by exact_mod_cast hn
  rw [hdz'] at hgen hram
  linarith

/-- The same for the coordinate `w`. -/
theorem dw_ne_two_of_le (hn : 7 ≤ n) (h : 4 * D.g + D.oddPts.card ≤ 4) (hdz : D.dz ≤ 2) :
    D.dw ≠ 2 :=
  D.swap.dz_ne_two_of_le hn (by rw [D.swap_oddPts]; exact h) hdz

/-- The genus formula in the form `∑ μ_i ^ 2 - ∑ μ_i ≤ 2 (dz - 1) (dw - 1) - 2 g`. -/
theorem genus_sq : ∑ i, (D.μ i : ℤ) ^ 2 - ∑ i, (D.μ i : ℤ) ≤
    2 * ((D.dz : ℤ) - 1) * ((D.dw : ℤ) - 1) - 2 * D.g := by
  rw [← Finset.sum_sub_distrib]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring)) D.genus_formula

end FibreData

namespace FibreData

variable (D : FibreData 7)

/-- The ramification bound for seven anchors: `4 dz ≤ ∑ μ_i` (Lemmas 4.3 and 4.4 of the note). -/
theorem seven_ram_z (h : 4 * D.g + D.oddPts.card ≤ 4) : 4 * (D.dz : ℤ) ≤ ∑ i, (D.μ i : ℤ) := by
  have hz := D.ramification_z (by norm_num)
  have h' : 4 * (D.g : ℤ) + D.oddPts.card ≤ 4 := by exact_mod_cast h
  have hU : ∑ i, (D.uZ i : ℤ) ≤ ∑ i, (D.μ i : ℤ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast D.uZ_le_mu i
  push_cast at hz
  linarith

/-- The same for the coordinate `w`: `4 dw ≤ ∑ μ_i`. -/
theorem seven_ram_w (h : 4 * D.g + D.oddPts.card ≤ 4) : 4 * (D.dw : ℤ) ≤ ∑ i, (D.μ i : ℤ) :=
  D.swap.seven_ram_z (by rw [D.swap_oddPts]; exact h)

/-- Cauchy–Schwarz over the eight marked points. -/
theorem seven_cs : (∑ i, (D.μ i : ℤ)) ^ 2 ≤ 8 * ∑ i, (D.μ i : ℤ) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (D.μ i : ℤ))
  simpa [Finset.card_univ, Fintype.card_option, Fintype.card_fin] using h

/-- **Proposition 4.8 (i) of the note.**  For seven anchors (and the point at infinity), if
`4 g + |Σ| ≤ 4`, then the curve has bidegree `(1, 1)`, or bidegree `(d, d)` with `d ≥ 3`. -/
theorem seven_bidegree (h : 4 * D.g + D.oddPts.card ≤ 4) :
    (D.dz = 1 ∧ D.dw = 1) ∨ (D.dz = D.dw ∧ 3 ≤ D.dz) := by
  have hz := D.seven_ram_z h
  have hw := D.seven_ram_w h
  have cs := D.seven_cs
  have hgen := D.genus_sq
  have hg0 : (0 : ℤ) ≤ D.g := Nat.cast_nonneg _
  have hdz1 : (1 : ℤ) ≤ D.dz := by exact_mod_cast D.dz_pos
  have hdw1 : (1 : ℤ) ≤ D.dw := by exact_mod_cast D.dw_pos
  -- if the larger degree `b` is at least three, the smaller degree `a` equals `b`
  have key : ∀ a b : ℤ, 1 ≤ a → a ≤ b → 3 ≤ b → 4 * b ≤ ∑ i, (D.μ i : ℤ) →
      ∑ i, (D.μ i : ℤ) ^ 2 - ∑ i, (D.μ i : ℤ) ≤ 2 * (a - 1) * (b - 1) → a = b := by
    intro a b ha hab hb hs hq
    by_contra hne
    have hlt : a ≤ b - 1 := by omega
    have h1 : 0 ≤ (∑ i, (D.μ i : ℤ) - 4 * b) * (∑ i, (D.μ i : ℤ) + 4 * b - 8) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : (a - 1) * (b - 1) ≤ (b - 2) * (b - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  rcases le_total D.dz D.dw with hzw | hwz
  · by_cases h3 : 3 ≤ D.dw
    · have e := key D.dz D.dw hdz1 (by exact_mod_cast hzw) (by exact_mod_cast h3) hw
        (by linarith)
      right
      exact ⟨by exact_mod_cast e, by have : (D.dz : ℤ) = D.dw := e; omega⟩
    · have hz2 := D.dz_ne_two_of_le (by norm_num) h (by omega)
      have hw2 := D.dw_ne_two_of_le (by norm_num) h (by omega)
      have := D.dz_pos
      have := D.dw_pos
      left
      omega
  · by_cases h3 : 3 ≤ D.dz
    · have e := key D.dw D.dz hdw1 (by exact_mod_cast hwz) (by exact_mod_cast h3) hz
        (by linarith)
      right
      exact ⟨by exact_mod_cast e.symm, h3⟩
    · have hz2 := D.dz_ne_two_of_le (by norm_num) h (by omega)
      have hw2 := D.dw_ne_two_of_le (by norm_num) h (by omega)
      have := D.dz_pos
      have := D.dw_pos
      left
      omega

/-- **Proposition 4.8 (ii) of the note, first part.**  For seven anchors with `4 g + |Σ| ≤ 4` and
bidegree `(d, d)`, `d ≥ 3`: `∑ μ_i = 4 d`, `4 g + |Σ| = 4`, `u_i = u_i' = μ_i` for every `i`, and
`∑ μ_i ^ 2 ≤ 2 d ^ 2 + 2 - 2 g`. -/
theorem seven_structure (h : 4 * D.g + D.oddPts.card ≤ 4) (hd : D.dz = D.dw) (h3 : 3 ≤ D.dz) :
    ∑ i, D.μ i = 4 * D.dz ∧ 4 * D.g + D.oddPts.card = 4 ∧
      (∀ i, D.uZ i = D.μ i ∧ D.uW i = D.μ i) ∧
      ∑ i, (D.μ i : ℤ) ^ 2 ≤ 2 * (D.dz : ℤ) ^ 2 + 2 - 2 * D.g := by
  have hz := D.seven_ram_z h
  have cs := D.seven_cs
  have hgen := D.genus_sq
  have hg0 : (0 : ℤ) ≤ D.g := Nat.cast_nonneg _
  have hd' : (D.dw : ℤ) = D.dz := by exact_mod_cast hd.symm
  have h3' : (3 : ℤ) ≤ D.dz := by exact_mod_cast h3
  rw [hd'] at hgen
  -- `∑ μ_i = 4 d`
  have hs4 : ∑ i, (D.μ i : ℤ) = 4 * D.dz := by
    by_contra hne
    have he : 4 * (D.dz : ℤ) + 1 ≤ ∑ i, (D.μ i : ℤ) := by omega
    have e1 : 0 ≤ (∑ i, (D.μ i : ℤ) - 4 * D.dz) * ((D.dz : ℤ) - 3) :=
      mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (∑ i, (D.μ i : ℤ) - 4 * D.dz - 1) * (∑ i, (D.μ i : ℤ) - 4 * D.dz + 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- `4 g + |Σ| = 4` and `∑ u_i = ∑ μ_i`, `∑ u_i' = ∑ μ_i`
  have hzr := D.ramification_z (by norm_num)
  have hwr := D.ramification_w (by norm_num)
  push_cast at hzr hwr
  rw [← hd'] at hs4
  have h' : 4 * (D.g : ℤ) + D.oddPts.card ≤ 4 := by exact_mod_cast h
  have hU : ∑ i, (D.uZ i : ℤ) ≤ ∑ i, (D.μ i : ℤ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast D.uZ_le_mu i
  have hW : ∑ i, (D.uW i : ℤ) ≤ ∑ i, (D.μ i : ℤ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast D.uW_le_mu i
  have hUeq : ∑ i, D.uZ i = ∑ i, D.μ i := by
    have : ∑ i, (D.uZ i : ℤ) = ∑ i, (D.μ i : ℤ) := by rw [hd'] at hs4; linarith
    exact_mod_cast this
  have hWeq : ∑ i, D.uW i = ∑ i, D.μ i := by
    have : ∑ i, (D.uW i : ℤ) = ∑ i, (D.μ i : ℤ) := by linarith
    exact_mod_cast this
  have hu := (Finset.sum_eq_sum_iff_of_le fun i _ => D.uZ_le_mu i).mp hUeq
  have hw := (Finset.sum_eq_sum_iff_of_le fun i _ => D.uW_le_mu i).mp hWeq
  refine ⟨?_, ?_, fun i => ⟨hu i (Finset.mem_univ _), hw i (Finset.mem_univ _)⟩, ?_⟩
  · rw [hd'] at hs4
    exact_mod_cast hs4
  · have : 4 * (D.g : ℤ) + D.oddPts.card = 4 := by rw [hd'] at hs4; linarith
    exact_mod_cast this
  · rw [hd'] at hs4
    nlinarith

/-- **Proposition 4.8 of the note, the branches through the marked points** (stated in the note in
part (iii), for `d = 3`; proved here for every `d ≥ 3`).  Under the hypotheses of
`seven_structure`, every branch of the curve through a marked point lies outside `Σ` and has
`α = β = 1`. -/
theorem seven_branches (h : 4 * D.g + D.oddPts.card ≤ 4) (hd : D.dz = D.dw) (h3 : 3 ≤ D.dz)
    (i : Option (Fin 7)) (P : D.Pt) (hz : D.zv P = some i) (hw : D.wv P = some i) :
    P ∉ D.oddPts ∧ D.α P = 1 ∧ D.β P = 1 := by
  obtain ⟨-, -, hu, -⟩ := D.seven_structure h hd h3
  have hcardB := D.branches_le i
  have hPB : P ∈ Finset.univ.filter fun P => D.zv P = some i ∧ D.wv P = some i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hw⟩
  -- the points counted by `u_i` are all the branches through the marked point
  have hU : (Finset.univ.filter fun P =>
      P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.α P = 1).card = D.μ i := (hu i).1
  have hsubU : (Finset.univ.filter fun P =>
      P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.α P = 1) ⊆
      Finset.univ.filter fun P => D.zv P = some i ∧ D.wv P = some i :=
    Finset.monotone_filter_right _ fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  have heqU := Finset.eq_of_subset_of_card_le hsubU (by omega)
  have hW : (Finset.univ.filter fun P =>
      P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.β P = 1).card = D.μ i := (hu i).2
  have hsubW : (Finset.univ.filter fun P =>
      P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.β P = 1) ⊆
      Finset.univ.filter fun P => D.zv P = some i ∧ D.wv P = some i :=
    Finset.monotone_filter_right _ fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  have heqW := Finset.eq_of_subset_of_card_le hsubW (by omega)
  have hPU := hPB
  rw [← heqU] at hPU
  have hPW := hPB
  rw [← heqW] at hPW
  obtain ⟨-, hodd, -, -, hα⟩ := Finset.mem_filter.mp hPU
  obtain ⟨-, -, -, -, hβ⟩ := Finset.mem_filter.mp hPW
  exact ⟨hodd, hα, hβ⟩

/-- **Proposition 4.8 (ii) of the note, odd degree.**  Bidegree `(2 k + 1, 2 k + 1)` with `k ≥ 1`:
`g = 0`, `|Σ| = 4`, every multiplicity is `k` or `k + 1`, exactly four are `k + 1`, and the genus
formula is an equality. -/
theorem seven_odd (h : 4 * D.g + D.oddPts.card ≤ 4) (hd : D.dz = D.dw) (k : ℕ)
    (hk : D.dz = 2 * k + 1) (hk1 : 1 ≤ k) :
    D.g = 0 ∧ D.oddPts.card = 4 ∧ (∀ i, D.μ i = k ∨ D.μ i = k + 1) ∧
      (Finset.univ.filter fun i => D.μ i = k + 1).card = 4 ∧
      ∑ i, (D.μ i : ℤ) * ((D.μ i : ℤ) - 1) =
        2 * ((D.dz : ℤ) - 1) * ((D.dw : ℤ) - 1) - 2 * D.g := by
  obtain ⟨hs, hsig, -, hq⟩ := D.seven_structure h hd (by omega)
  have hs' : ∑ i, (D.μ i : ℤ) = 4 * (2 * k + 1) := by
    have : ((∑ i, D.μ i : ℕ) : ℤ) = ((4 * D.dz : ℕ) : ℤ) := by rw [hs]
    push_cast at this
    rw [this, hk]
    push_cast
    ring
  have hk' : (D.dz : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  have hd' : (D.dw : ℤ) = 2 * k + 1 := by rw [← hk']; exact_mod_cast hd.symm
  rw [hk'] at hq
  -- the products `(μ_i - k) (μ_i - k - 1)` of consecutive integers are non-negative
  have hterm : ∀ i, (0 : ℤ) ≤ ((D.μ i : ℤ) - k) * ((D.μ i : ℤ) - k - 1) := by
    intro i
    rcases le_or_gt (D.μ i) k with hle | hlt
    · have : (D.μ i : ℤ) ≤ k := by exact_mod_cast hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (k : ℤ) + 1 ≤ D.μ i := by exact_mod_cast hlt
      exact mul_nonneg (by linarith) (by linarith)
  have hexp : ∑ i, ((D.μ i : ℤ) - k) * ((D.μ i : ℤ) - k - 1) =
      ∑ i, (D.μ i : ℤ) ^ 2 - (2 * k + 1) * ∑ i, (D.μ i : ℤ) + 8 * (k * (k + 1)) := by
    have e : ∀ i, ((D.μ i : ℤ) - k) * ((D.μ i : ℤ) - k - 1) =
        (D.μ i : ℤ) ^ 2 - (2 * k + 1) * (D.μ i : ℤ) + k * (k + 1) := fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  have hT0 : 0 ≤ ∑ i, ((D.μ i : ℤ) - k) * ((D.μ i : ℤ) - k - 1) :=
    Finset.sum_nonneg fun i _ => hterm i
  have hg0 : (0 : ℤ) ≤ D.g := Nat.cast_nonneg _
  have hg : (D.g : ℤ) = 0 := by rw [hexp, hs'] at hT0; nlinarith
  have hT : ∑ i, ((D.μ i : ℤ) - k) * ((D.μ i : ℤ) - k - 1) = 0 := by
    rw [hexp, hs'] at hT0 ⊢; nlinarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp hT
  have hdich : ∀ i, D.μ i = k ∨ D.μ i = k + 1 := by
    intro i
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ _)) with e | e
    · left; omega
    · right; omega
  have hgN : D.g = 0 := by exact_mod_cast hg
  refine ⟨hgN, by omega, hdich, ?_, ?_⟩
  · have hcount : ∑ i, D.μ i = ∑ i, (k + if D.μ i = k + 1 then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => by rcases hdich i with e | e <;> simp [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, Finset.sum_boole, hs, hk] at hcount
    simp only [smul_eq_mul, Nat.cast_id] at hcount
    omega
  · have hsplit : ∑ i, (D.μ i : ℤ) * ((D.μ i : ℤ) - 1) = ∑ i, (D.μ i : ℤ) ^ 2 - ∑ i, (D.μ i : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hk', hd', hg]
    rw [hexp, hs'] at hT
    rw [hs']
    nlinarith

/-- **Proposition 4.8 (iii) of the note, multiplicities.**  Bidegree `(3, 3)`: `g = 0`, `|Σ| = 4`,
four of the multiplicities are `2` and four are `1`, and the genus formula is an equality. -/
theorem three_three_mult (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 3) (hw : D.dw = 3) :
    D.g = 0 ∧ D.oddPts.card = 4 ∧ (∀ i, D.μ i = 1 ∨ D.μ i = 2) ∧
      (Finset.univ.filter fun i => D.μ i = 2).card = 4 ∧
      ∑ i, (D.μ i : ℤ) * ((D.μ i : ℤ) - 1) =
        2 * ((D.dz : ℤ) - 1) * ((D.dw : ℤ) - 1) - 2 * D.g :=
  D.seven_odd h (by rw [hz, hw]) 1 (by rw [hz]) le_rfl

/-- **Proposition 4.8 (iii) of the note, the fibres of `z`.**  Bidegree `(3, 3)`.  If `μ_i = 2`,
the fibre of `z` over the `i`-th value contains exactly one point of `Σ`.  If `μ_i = 1`, it
contains no point of `Σ`, and it contains a point `R` with `α R = 2` that is not a branch through
the `i`-th marked point.  (With `D.swap` in place of `D`, the same holds for `w`.) -/
theorem three_three_fibres (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 3) (hw : D.dw = 3)
    (i : Option (Fin 7)) :
    (D.μ i = 2 → (D.oddPts.filter fun P => D.zv P = some i).card = 1) ∧
    (D.μ i = 1 → (D.oddPts.filter fun P => D.zv P = some i) = ∅ ∧
      ∃ R, D.zv R = some i ∧ D.wv R ≠ some i ∧ R ∉ D.oddPts ∧ D.α R = 2) := by
  obtain ⟨-, hsig, hdich, hJ, -⟩ := D.three_three_mult h hz hw
  obtain ⟨-, -, hu, -⟩ := D.seven_structure h (by rw [hz, hw]) (by omega)
  -- notation: the fibre `F j` of `z`, the set `U j` counted by `u_j`, the numbers `c j = |Σ ∩ F j|`
  let F : Option (Fin 7) → Finset D.Pt := fun j => Finset.univ.filter fun P => D.zv P = some j
  let U : Option (Fin 7) → Finset D.Pt := fun j => Finset.univ.filter fun P =>
    P ∉ D.oddPts ∧ D.zv P = some j ∧ D.wv P = some j ∧ D.α P = 1
  let c : Option (Fin 7) → ℕ := fun j => (D.oddPts.filter fun P => D.zv P = some j).card
  have hUF : ∀ j, U j ⊆ F j := fun j P hP => by
    obtain ⟨-, -, h1, -, -⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hUcard : ∀ j, (U j).card = D.μ j := fun j => (hu j).1
  -- the rest of the fibre has degree `3 - μ_j`
  have hrest : ∀ j, ∑ P ∈ F j \ U j, D.α P + D.μ j = 3 := by
    intro j
    have hdeg : ∑ P ∈ F j, D.α P = 3 := by rw [← hz]; exact D.deg_z j
    have hUα : ∑ P ∈ U j, D.α P = D.μ j := by
      rw [← hUcard j, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun P hP => (Finset.mem_filter.mp hP).2.2.2.2
    rw [← hUα, Finset.sum_sdiff (hUF j), hdeg]
  -- a point of the rest outside `Σ` has `α ≥ 2` (parity)
  have hge2 : ∀ j, ∀ Q ∈ F j \ U j, Q ∉ D.oddPts → 2 ≤ D.α Q := by
    intro j Q hQ hodd
    obtain ⟨hQF, hQU⟩ := Finset.mem_sdiff.mp hQ
    have hQz : D.zv Q = some j := (Finset.mem_filter.mp hQF).2
    have hα1 := D.α_pos Q (by rw [hQz]; exact Option.some_ne_none _)
    by_contra hlt
    have hα : D.α Q = 1 := by omega
    have hQw : D.wv Q = some j := by
      by_contra hne
      have := (D.parity_z (by norm_num) Q hodd j hQz).1 hne
      rw [hα] at this
      exact absurd this (by decide)
    exact hQU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd, hQz, hQw, hα⟩)
  -- if `μ_j = 2`, the fibre contains a point of `Σ`
  have hc1 : ∀ j, D.μ j = 2 → 1 ≤ c j := by
    intro j hj
    have hr := hrest j
    rw [hj] at hr
    obtain ⟨Q, hQ, hQne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (s := F j \ U j) (f := D.α) (by omega)
    have hQle : D.α Q ≤ 1 := by
      have := Finset.single_le_sum (f := D.α) (fun _ _ => Nat.zero_le _) hQ
      omega
    have hQodd : Q ∈ D.oddPts := by
      by_contra hodd
      have := hge2 j Q hQ hodd
      omega
    have hQz : D.zv Q = some j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ).1).2
    exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQodd, hQz⟩⟩
  -- counting the points of `Σ`: `c j = 1` if `μ_j = 2`, and `c j = 0` if `μ_j = 1`
  have hsumc : ∑ j, c j ≤ 4 := hsig ▸ D.sum_card_fibre_le D.oddPts
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => D.μ j = 2) c
  have hJ1 : ∑ j ∈ Finset.univ.filter (fun j => D.μ j = 2), 1 ≤
      ∑ j ∈ Finset.univ.filter (fun j => D.μ j = 2), c j :=
    Finset.sum_le_sum fun j hj => hc1 j (Finset.mem_filter.mp hj).2
  rw [← Finset.card_eq_sum_ones, hJ] at hJ1
  have hnot : ∑ j ∈ Finset.univ.filter (fun j => ¬ D.μ j = 2), c j = 0 := by omega
  have hyes : ∑ j ∈ Finset.univ.filter (fun j => D.μ j = 2), c j =
      ∑ j ∈ Finset.univ.filter (fun j => D.μ j = 2), 1 := by
    rw [← Finset.card_eq_sum_ones, hJ]; omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have := (Finset.sum_eq_sum_iff_of_le fun j hj => hc1 j (Finset.mem_filter.mp hj).2).mp
      hyes.symm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact this.symm
  · have hci : c i = 0 := (Finset.sum_eq_zero_iff.mp hnot) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hempty : (D.oddPts.filter fun P => D.zv P = some i) = ∅ := Finset.card_eq_zero.mp hci
    refine ⟨hempty, ?_⟩
    have hr := hrest i
    rw [hi] at hr
    obtain ⟨R, hR, hRne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (s := F i \ U i) (f := D.α) (by omega)
    have hRz : D.zv R = some i := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
    have hRodd : R ∉ D.oddPts := fun hodd => by
      have : R ∈ D.oddPts.filter fun P => D.zv P = some i := Finset.mem_filter.mpr ⟨hodd, hRz⟩
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty _)
    have hRle : D.α R ≤ 2 := by
      have := Finset.single_le_sum (f := D.α) (fun _ _ => Nat.zero_le _) hR
      omega
    have hRα : D.α R = 2 := le_antisymm hRle (hge2 i R hR hRodd)
    have hRw : D.wv R ≠ some i := fun hRw => by
      have := (D.seven_branches h (by rw [hz, hw]) (by omega) i R hRz hRw).2.1
      omega
    exact ⟨R, hRz, hRw, hRodd, hRα⟩

/-- **Proposition 4.8 (iii) of the note, the fibres of `w`**: `three_three_fibres` for the data
with the two coordinates exchanged. -/
theorem three_three_fibres_w (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 3) (hw : D.dw = 3)
    (i : Option (Fin 7)) :
    (D.μ i = 2 → (D.oddPts.filter fun P => D.wv P = some i).card = 1) ∧
    (D.μ i = 1 → (D.oddPts.filter fun P => D.wv P = some i) = ∅ ∧
      ∃ R, D.wv R = some i ∧ D.zv R ≠ some i ∧ R ∉ D.oddPts ∧ D.β R = 2) := by
  have h' := D.swap.three_three_fibres (by rw [D.swap_oddPts]; exact h) hw hz i
  rw [D.swap_oddPts] at h'
  exact h'

end FibreData

/-! ### Non-vacuity for bidegree `(3, 3)`

The data below were constructed by a reviewer instance (see the audit of the experiment).
Indices `0, …, 3` stand for four anchors with `μ = 2` (the set `D` of the note), indices
`4, 5, 6` and `∞` for the four marked points with `μ = 1` (the set `S`).  Points `0`–`7`: two
points over each `p_k`, `k ∈ D`; points `8`–`11`: one point `Q_i` over each `p_i`, `i ∈ S`;
points `12`–`15`: one point `R_i` with `z = a_i`, `α = 2` and `w` not special, for `i ∈ S`;
points `16`–`19`: the same for `w`; points `20`–`23`: four points with `z = a_k` and
`w = ā_{k+1}` (indices modulo 4), which form `Σ`.  These are combinatorial data only: by
Proposition 4.10 of the note no curve on the distance surface has them. -/

namespace SevenExample

/-- The special value with index `k` (the anchor `a_k` for `z`, its conjugate for `w`). -/
def av (k : Fin 7) : Option (Option (Fin 7)) := some (some k)

/-- The special value `∞`. -/
def inf : Option (Option (Fin 7)) := some none

/-- A value that is not special. -/
def nb : Option (Option (Fin 7)) := none

/-- The values of `z` at the 24 points. -/
def zv : Fin 24 → Option (Option (Fin 7)) :=
  ![av 0, av 0, av 1, av 1, av 2, av 2, av 3, av 3,
    av 4, av 5, av 6, inf,
    av 4, av 5, av 6, inf,
    nb, nb, nb, nb,
    av 0, av 1, av 2, av 3]

/-- The values of `w` at the 24 points. -/
def wv : Fin 24 → Option (Option (Fin 7)) :=
  ![av 0, av 0, av 1, av 1, av 2, av 2, av 3, av 3,
    av 4, av 5, av 6, inf,
    nb, nb, nb, nb,
    av 4, av 5, av 6, inf,
    av 1, av 2, av 3, av 0]

/-- The orders `α`. -/
def α : Fin 24 → ℕ := ![1,1,1,1,1,1,1,1, 1,1,1,1, 2,2,2,2, 1,1,1,1, 1,1,1,1]

/-- The orders `β`. -/
def β : Fin 24 → ℕ := ![1,1,1,1,1,1,1,1, 1,1,1,1, 1,1,1,1, 2,2,2,2, 1,1,1,1]

/-- The multiplicities: `2` on `D`, `1` on `S`. -/
def μ : Option (Fin 7) → ℕ
  | some k => if k.val < 4 then 2 else 1
  | none => 1

end SevenExample

/-- **Non-vacuity for bidegree `(3, 3)`.**  Data for seven anchors with `dz = dw = 3`, `g = 0`
and four points of odd order, which satisfy all fields of `FibreData`. -/
def FibreData.threeThreeExample : FibreData 7 where
  Pt := Fin 24
  zv := SevenExample.zv
  wv := SevenExample.wv
  α := SevenExample.α
  β := SevenExample.β
  dz := 3
  dw := 3
  g := 0
  μ := SevenExample.μ
  α_pos := by decide +kernel
  β_pos := by decide +kernel
  deg_z := by decide +kernel
  deg_w := by decide +kernel
  rh_z := by decide +kernel
  rh_w := by decide +kernel
  branches_le := by decide +kernel
  genus_formula := by decide +kernel
  dz_pos := by decide
  dw_pos := by decide

/-- In the example `Σ` has four points. -/
theorem FibreData.threeThreeExample_oddPts : FibreData.threeThreeExample.oddPts.card = 4 := by
  decide +kernel

/-- The example satisfies the hypotheses of `FibreData.three_three_mult`,
`FibreData.three_three_fibres` and `FibreData.three_three_fibres_w`. -/
theorem FibreData.threeThreeExample_hyp :
    4 * FibreData.threeThreeExample.g + FibreData.threeThreeExample.oddPts.card ≤ 4 ∧
      FibreData.threeThreeExample.dz = 3 ∧ FibreData.threeThreeExample.dw = 3 := by
  refine ⟨?_, rfl, rfl⟩
  decide +kernel

/-- The conclusion of `FibreData.three_three_fibres` for the example. -/
example (i : Option (Fin 7)) :=
  FibreData.threeThreeExample.three_three_fibres FibreData.threeThreeExample_hyp.1 rfl rfl i

end CrossDist
