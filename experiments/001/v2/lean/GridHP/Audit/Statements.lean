import GridHP.Extremal

/-!
# Cross-checks of the formal statements against the wording of the note

This module was written by the model instance that audited the formal statements (its file
`Scratch3.lean`; see the directory `audit/lean` of the experiment). It is included unchanged except
for this comment. Everything here is proved from the audited development; nothing is assumed.

* `exc_iff'`, `excess_spec`, `excess_two_odd`: `excess n` is `c(D)` of Theorem 1.
* `optimal_iff_all`: parts (a), (b), (c) of Theorem 10 in one statement.
* `lam`, `loss2_eq_two_lam`, `lemma_step`: Lemma 3, with the loss `λ` defined as in Section 3.
* `W_parity`, `ends_odd`, `ends_two_odd`, `W_eq_zero_iff`: the weights of the endpoints in
  Theorem 10 (b), (c).
* `cls_eq_iff_sign`: `cls` encodes the class `{σ, -σ}`.
-/

open GridHP Finset

namespace Audit

/-! ### (a) The exceptional condition of `excess` is "2 × odd" -/

/-- For `r = 2` and all sides `≥ 2`: `(E n).card = 1 ∧ ∃ i, n i = 2` says that one side is `2` and
the other one is odd (and then `≥ 3`). -/
theorem exc_iff (n : Fin 2 → ℕ) (hn : ∀ i, 2 ≤ n i) :
    ((E n).card = 1 ∧ ∃ i, n i = 2) ↔ ∃ a b : Fin 2, a ≠ b ∧ n a = 2 ∧ Odd (n b) ∧ 3 ≤ n b := by
  constructor
  · rintro ⟨hc1, a, ha⟩
    obtain ⟨b, hba⟩ := exists_ne a
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc1
    have haE : a ∈ E n := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rw [ha]; exact even_two⟩
    have hbE : b ∉ E n := by
      intro hbE
      rw [hi0, Finset.mem_singleton] at haE hbE
      exact hba (hbE.trans haE.symm)
    have hb : Odd (n b) := by
      rw [← Nat.not_even_iff_odd]
      exact fun hev => hbE (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hev⟩)
    refine ⟨a, b, hba.symm, ha, hb, ?_⟩
    obtain ⟨c, hc⟩ := hb
    have := hn b
    omega
  · rintro ⟨a, b, hab, ha, hb, -⟩
    refine ⟨?_, a, ha⟩
    have hE : E n = {a} := by
      ext i
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases TwoOdd.eq_or_eq a b hab i with rfl | rfl
      · simp [ha]
      · simp [Nat.not_even_iff_odd.mpr hb, hab.symm]
    rw [hE, Finset.card_singleton]

/-- the same for a box of arbitrary dimension -/
theorem exc_iff' {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, 2 ≤ n i) :
    (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2) ↔
      (r = 2 ∧ ∃ a b : Fin r, a ≠ b ∧ n a = 2 ∧ Odd (n b)) := by
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, -⟩ := (exc_iff n hn).mp h
    exact ⟨rfl, a, b, h1, h2, h3⟩
  · rintro ⟨rfl, a, b, hab, ha, hb⟩
    refine ⟨rfl, (exc_iff n hn).mpr ⟨a, b, hab, ha, hb, ?_⟩⟩
    obtain ⟨c, hc⟩ := hb
    have := hn b
    omega

/-! ### (b) `excess` is `c(D)` of Theorem 1 -/

/-- `c(D)` in the three cases of Theorem 1; the third case is stated without truncated
subtraction: `2 c = 2 k + 2 ^ k - 2`. -/
theorem excess_spec {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, 2 ≤ n i) :
    ((E n).card = 0 → excess n = 1) ∧
    ((r = 2 ∧ ∃ a b : Fin r, a ≠ b ∧ n a = 2 ∧ Odd (n b)) → excess n = 2) ∧
    ((E n).card ≠ 0 → ¬ (r = 2 ∧ ∃ a b : Fin r, a ≠ b ∧ n a = 2 ∧ Odd (n b)) →
        2 * excess n = 2 * ((E n).card : ℤ) + 2 ^ (E n).card - 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h0 h => ?_⟩
  · unfold excess
    rw [if_pos h]
  · have hex := (exc_iff' n hn).mpr h
    have h0 : (E n).card ≠ 0 := by rw [hex.2.1]; exact one_ne_zero
    unfold excess
    rw [if_neg h0, if_pos hex]
  · have hex : ¬ (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2) := fun hex => h ((exc_iff' n hn).mp hex)
    unfold excess
    rw [if_neg h0, if_neg hex]
    obtain ⟨k, hk⟩ : ∃ k, (E n).card = k + 1 := ⟨(E n).card - 1, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- the target value `S n - 2` of `optimal_iff_two_odd` is `S n - excess n` -/
theorem excess_two_odd (n : Fin 2 → ℕ) (a b : Fin 2) (hab : a ≠ b) (ha : n a = 2)
    (hb : Odd (n b)) (hb3 : 3 ≤ n b) : excess n = 2 := by
  have hn : ∀ i, 2 ≤ n i := by
    intro i
    rcases TwoOdd.eq_or_eq a b hab i with h | h <;> rw [h] <;> omega
  exact (excess_spec n hn).2.1 ⟨rfl, a, b, hab, ha, hb⟩

/-- `S` without division of the product: `N / n_i = ∏_{j ≠ i} n_j` -/
theorem S_eq {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, 0 < n i) :
    S n = ∑ i, (∏ j ∈ univ.erase i, n j) * (n i ^ 2 / 2) := by
  unfold S
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : (∏ j, n j) / n i = ∏ j ∈ univ.erase i, n j := by
    rw [← Finset.mul_prod_erase univ n (Finset.mem_univ i)]
    exact Nat.mul_div_cancel_left _ (hn i)
  rw [h3]

/-- `⌊n²/2⌋` is `∑_{x=1}^{n} |2x - n - 1|`, the sum of the weights along one side -/
theorem floor_sq_half (n : ℕ) : ((n ^ 2 / 2 : ℕ) : ℤ) = ∑ x ∈ range n, |2 * ((x : ℤ) + 1) - n - 1| := by
  rw [← sum_abs_centered n]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  ring

/-! ### (c) The three theorems `optimal_iff_*` cover every box exactly once -/

/-- Theorem 10 of the note in one statement: for every box with `r ≥ 1` and all sides `≥ 2` and
every ordering `p`, optimality is equivalent to the condition of the regime of the box. -/
theorem optimal_iff_all {r : ℕ} (n : Fin r → ℕ) (hr : 0 < r) (hn : ∀ i, 2 ≤ n i)
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    (∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n) ↔
      if (E n).card = 0 then
        -- (b): no even side
        W n (p 0) + W n (p (Fin.last m)) = 2 ∧
          ∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0
      else if r = 2 ∧ ∃ a b : Fin r, a ≠ b ∧ n a = 2 ∧ Odd (n b) then
        -- (c): 2 × odd
        W n (p 0) + W n (p (Fin.last m)) = 4 ∧
          ∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0
      else
        -- (a): (E1), (E3), (E4), (E2), for any reference side `i0`
        ∀ i0 : Fin r, Even (n i0) →
          W n (p 0) = (E n).card ∧ W n (p (Fin.last m)) = (E n).card ∧
          (∀ t : Fin m, cls n i0 (p t.castSucc) = cls n i0 (p t.succ) →
              loss2 n (p t.castSucc) (p t.succ) = 0) ∧
          (∀ t : Fin m, cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) →
              loss2 n (p t.castSucc) (p t.succ) = 2) ∧
          (univ.filter fun t : Fin m => cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card
              = 2 ^ ((E n).card - 1) - 1 := by
  by_cases hc0 : (E n).card = 0
  · rw [if_pos hc0]
    have hodd : ∀ i, Odd (n i) := by
      intro i
      rw [← Nat.not_even_iff_odd]
      intro hev
      have hi : i ∈ E n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev⟩
      rw [Finset.card_eq_zero.mp hc0] at hi
      exact absurd hi (Finset.notMem_empty i)
    exact optimal_iff_odd n hr hn hodd m p hp
  · rw [if_neg hc0]
    by_cases hex : r = 2 ∧ ∃ a b : Fin r, a ≠ b ∧ n a = 2 ∧ Odd (n b)
    · rw [if_pos hex, (excess_spec n hn).2.1 hex]
      obtain ⟨rfl, a, b, hab, ha, hb⟩ := hex
      have hb3 : 3 ≤ n b := by
        obtain ⟨c, hc⟩ := hb
        have := hn b
        omega
      exact optimal_iff_two_odd n a b hab ha hb hb3 m p hp
    · rw [if_neg hex]
      have hex' : ¬ (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2) :=
        fun h => hex ((exc_iff' n hn).mp h)
      constructor
      · intro h i0 hi0
        exact (optimal_iff_even n hn i0 hi0 hex' m p hp).mp h
      · intro h
        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc0)
        have hev : Even (n i0) := (Finset.mem_filter.mp hi0).2
        exact (optimal_iff_even n hn i0 hev hex' m p hp).mpr (h i0 hev)

/-! ### (d) `loss2` is twice the loss `λ` of the note (Lemma 3) -/

variable {r : ℕ} (n : Fin r → ℕ)

/-- the loss of the note: `λ(u, v) = ∑_{i clash} min(|x_i(u)|, |x_i(v)|)`, where `i` is a clash if
`x_i(u) x_i(v) > 0` -/
def lam (u v : ∀ i, Fin (n i)) : ℤ :=
  ∑ i, if 0 < X n i u * X n i v then min |X n i u| |X n i v| else 0

theorem term_eq (x y : ℤ) : |x| + |y| - |x - y| = if 0 < x * y then 2 * min |x| |y| else 0 := by
  split_ifs with h
  · rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [abs_of_pos hx, abs_of_pos hy]
      rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hxy, abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg hx, abs_of_neg hy]
      rcases le_total x y with hxy | hxy
      · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · have h' : x * y ≤ 0 := not_lt.mp h
    rw [LM.abs_sub_of_mul_nonpos h']; ring

/-- Lean's `loss2` is twice the note's `λ` -/
theorem loss2_eq_two_lam (u v : ∀ i, Fin (n i)) : loss2 n u v = 2 * lam n u v := by
  rw [Extremal.loss2_eq_sum, lam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term_eq]
  split_ifs <;> simp

/-- Lemma 3 of the note: `d(u, v) = (w(u) + w(v)) / 2 - λ(u, v)`, multiplied by `2` -/
theorem lemma_step (u v : ∀ i, Fin (n i)) : 2 * dist1 n u v = W n u + W n v - 2 * lam n u v := by
  have h := loss2_eq_two_lam n u v
  unfold loss2 at h
  linarith

theorem lam_eq_zero_iff (u v : ∀ i, Fin (n i)) : lam n u v = 0 ↔ loss2 n u v = 0 := by
  rw [loss2_eq_two_lam]; omega

theorem lam_eq_one_iff (u v : ∀ i, Fin (n i)) : lam n u v = 1 ↔ loss2 n u v = 2 := by
  rw [loss2_eq_two_lam]; omega

/-! ### (e) Parity of the weight; the endpoint conditions of Theorem 10 (b), (c) -/

/-- `w(v) ≡ k (mod 2)` -/
theorem W_parity (v : ∀ i, Fin (n i)) : (2 : ℤ) ∣ W n v - (E n).card := by
  have hcard : ((E n).card : ℤ) = ∑ i : Fin r, (if Even (n i) then (1 : ℤ) else 0) :=
    (Finset.sum_boole (fun i => Even (n i)) univ).symm
  have hsum : W n v - ((E n).card : ℤ)
      = ∑ i, (|X n i v| - (if Even (n i) then (1 : ℤ) else 0)) := by
    rw [hcard, Finset.sum_sub_distrib]
    rfl
  rw [hsum]
  apply Finset.dvd_sum
  intro i _
  by_cases hev : Even (n i)
  · rw [if_pos hev]
    obtain ⟨a, ha⟩ := odd_X n hev v
    rw [ha]
    rcases abs_cases (2 * a + 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
  · rw [if_neg hev, sub_zero]
    obtain ⟨c, hc⟩ := Extremal.X_even n i (Nat.not_even_iff_odd.mp hev) v
    rw [hc]
    rcases abs_cases (2 * c) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

/-- Theorem 10 (b): `w(v_1) + w(v_N) = 2` is `{w(v_1), w(v_N)} = {0, 2}` when all sides are odd -/
theorem ends_odd (hodd : ∀ i, Odd (n i)) (u v : ∀ i, Fin (n i)) :
    W n u + W n v = 2 ↔ (W n u = 0 ∧ W n v = 2) ∨ (W n u = 2 ∧ W n v = 0) := by
  have hE : (E n).card = 0 := by
    rw [Finset.card_eq_zero, E, Finset.filter_eq_empty_iff]
    intro i _
    exact Nat.not_even_iff_odd.mpr (hodd i)
  have h1 := W_parity n u
  have h2 := W_parity n v
  rw [hE] at h1 h2
  have h3 := W_nonneg n u
  have h4 := W_nonneg n v
  simp only [Nat.cast_zero, sub_zero] at h1 h2
  omega

/-- Theorem 10 (c): `w(v_1) + w(v_N) = 4` is `{w(v_1), w(v_N)} = {1, 3}` in a box `2 × odd` -/
theorem ends_two_odd (n : Fin 2 → ℕ) (a b : Fin 2) (hab : a ≠ b) (ha : n a = 2) (hb : Odd (n b))
    (u v : ∀ i, Fin (n i)) :
    W n u + W n v = 4 ↔ (W n u = 1 ∧ W n v = 3) ∨ (W n u = 3 ∧ W n v = 1) := by
  obtain ⟨x, hx⟩ := Extremal.X_even n b hb u
  obtain ⟨y, hy⟩ := Extremal.X_even n b hb v
  rw [TwoOdd.W_eq n a b hab ha u, TwoOdd.W_eq n a b hab ha v, hx, hy]
  rcases abs_cases (2 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (2 * y) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  omega

/-- the centre is the only vertex of weight `0` -/
theorem W_eq_zero_iff (v : ∀ i, Fin (n i)) : W n v = 0 ↔ ∀ i, X n i v = 0 := by
  unfold W
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _]
  simp

/-! ### (f) `cls` and the classes `{σ, -σ}` of the note -/

theorem sign_eq_iff {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Int.sign x = Int.sign y ↔ (0 < x ↔ 0 < y) := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [Int.sign_eq_neg_one_of_neg hx', Int.sign_eq_neg_one_of_neg hy']
    constructor <;> intro _ <;> [constructor <;> intro <;> omega; rfl]
  · rw [Int.sign_eq_neg_one_of_neg hx', Int.sign_eq_one_of_pos hy']
    constructor <;> intro h <;> omega
  · rw [Int.sign_eq_one_of_pos hx', Int.sign_eq_neg_one_of_neg hy']
    constructor <;> intro h <;> omega
  · rw [Int.sign_eq_one_of_pos hx', Int.sign_eq_one_of_pos hy']
    constructor <;> intro _ <;> [constructor <;> intro <;> omega; rfl]

theorem sign_eq_neg_iff {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Int.sign x = - Int.sign y ↔ (0 < x ↔ ¬ 0 < y) := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [Int.sign_eq_neg_one_of_neg hx', Int.sign_eq_neg_one_of_neg hy']
    constructor <;> intro h <;> omega
  · rw [Int.sign_eq_neg_one_of_neg hx', Int.sign_eq_one_of_pos hy']
    constructor <;> intro _ <;> [constructor <;> intro <;> omega; rfl]
  · rw [Int.sign_eq_one_of_pos hx', Int.sign_eq_neg_one_of_neg hy']
    constructor <;> intro _ <;> [constructor <;> intro <;> omega; simp]
  · rw [Int.sign_eq_one_of_pos hx', Int.sign_eq_one_of_pos hy']
    constructor <;> intro h <;> omega

/-- two vertices have the same `cls` iff their sign vectors on the even sides are equal or
opposite, i.e. iff `{σ(u), -σ(u)} = {σ(v), -σ(v)}`; in particular this does not depend on `i0` -/
theorem cls_eq_iff_sign (i0 : Fin r) (hi0 : Even (n i0)) (u v : ∀ i, Fin (n i)) :
    cls n i0 u = cls n i0 v ↔
      (∀ i ∈ E n, Int.sign (X n i u) = Int.sign (X n i v)) ∨
      (∀ i ∈ E n, Int.sign (X n i u) = - Int.sign (X n i v)) := by
  have hne : ∀ i ∈ E n, ∀ w : (∀ i, Fin (n i)), X n i w ≠ 0 := by
    intro i hi w h0
    obtain ⟨a, ha⟩ := odd_X n (Finset.mem_filter.mp hi).2 w
    omega
  rw [cls_eq_iff n i0 hi0]
  constructor
  · rintro (h | h)
    · exact Or.inl fun i hi => (sign_eq_iff (hne i hi u) (hne i hi v)).mpr (h i hi)
    · exact Or.inr fun i hi => (sign_eq_neg_iff (hne i hi u) (hne i hi v)).mpr (h i hi)
  · rintro (h | h)
    · exact Or.inl fun i hi => (sign_eq_iff (hne i hi u) (hne i hi v)).mp (h i hi)
    · exact Or.inr fun i hi => (sign_eq_neg_iff (hne i hi u) (hne i hi v)).mp (h i hi)

end Audit

#print axioms Audit.optimal_iff_all
#print axioms Audit.excess_spec
#print axioms Audit.loss2_eq_two_lam
#print axioms Audit.cls_eq_iff_sign
