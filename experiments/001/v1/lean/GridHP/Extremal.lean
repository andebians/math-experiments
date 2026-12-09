import GridHP.Main

/-!
# The maximum Manhattan length of a Hamiltonian path in a box: the extremal paths

`GridHP.exact_formula` says that the maximum length of a Hamiltonian path of the box `D` is
`S(D) - c(D)`.  Here we characterise the paths that attain it.

The *loss* of a step `u → v` is `(W u + W v) / 2 - dist1 u v`; `loss2 n u v` is twice that.  It is
nonnegative (`loss2_nonneg`), it vanishes iff `u` and `v` lie on opposite sides of the centre in
every coordinate (`loss2_eq_zero_iff`), and it is `2` iff there is exactly one clash, on an even
side and next to the centre (`loss2_eq_two_iff`).  For every Hamiltonian path `p`

  `2 * length p = 2 * S - W (first) - W (last) - ∑ steps, loss2`        (`Extremal.key_identity`)

and the three cases of the upper bound `GridHP.Main.upper_bound` are refined to equivalences:

* `optimal_iff_even` (some side even, not `2 × odd`; `k` even sides): `p` is optimal iff both ends
  are central (`W = k`, see `W_eq_card_iff`), every step inside a class is loss-free, every step
  between two classes loses exactly one unit, and exactly `2 ^ (k - 1) - 1` steps change the class
  (the classes are those of `cls`, see `cls_eq_iff`);
* `optimal_iff_odd` (all sides odd): `p` is optimal iff `W (first) + W (last) = 2` and all steps
  are loss-free;
* `optimal_iff_two_odd` (the boxes `2 × odd`): `p` is optimal iff `W (first) + W (last) = 4` and
  all steps are loss-free.

In the last case the cost identity leaves two possibilities for a path of length `S - 2`:
`W (first) + W (last) = 4` without any loss, or `W (first) + W (last) = 2` with total loss `2`.
The second one is excluded modulo `4`.  Let `a` be the side of length `2` and `b` the odd side.
The loss of a step `u → v` is congruent to `X_a u + X_a v` (`Extremal.step_dvd`), and
`∑ v, X_a v = 0` (`Extremal.sum_X_two`), so the total loss of a Hamiltonian path is congruent to
`-(X_a (first) + X_a (last))`.  If the total loss were `2` and both ends had `W = 1`, i.e.
`X_b = 0`, then the two ends would have the same `X_a` and would coincide.

Auxiliary statements live in the namespace `GridHP.Extremal`.
-/

open Finset

namespace GridHP

variable {r : ℕ} (n : Fin r → ℕ)

/-- twice the loss of the step `u → v` -/
def loss2 (u v : ∀ i, Fin (n i)) : ℤ := W n u + W n v - 2 * dist1 n u v

namespace Extremal

/-! ### One coordinate -/

theorem term_nonneg (x y : ℤ) : 0 ≤ |x| + |y| - |x - y| :=
  sub_nonneg.mpr (abs_sub x y)

theorem term_eq_zero_iff (x y : ℤ) : |x| + |y| - |x - y| = 0 ↔ x * y ≤ 0 := by
  rw [mul_nonpos_iff]
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (x - y) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  omega

theorem term_even (x y : ℤ) : (2 : ℤ) ∣ |x| + |y| - |x - y| := by
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (x - y) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  omega

theorem term_eq_two_iff (x y : ℤ) :
    |x| + |y| - |x - y| = 2 ↔ 0 < x * y ∧ min |x| |y| = 1 := by
  rw [mul_pos_iff]
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (x - y) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  omega

/-- a sum of nonnegative even integers is `2` iff one term is `2` and all the others vanish -/
theorem sum_eq_two_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ)
    (hnn : ∀ i, 0 ≤ f i) (hev : ∀ i, (2 : ℤ) ∣ f i) :
    ∑ i, f i = 2 ↔ ∃ j, f j = 2 ∧ ∀ i, i ≠ j → f i = 0 := by
  constructor
  · intro h
    have hex : ∃ j, f j ≠ 0 := by
      by_contra hcon
      rw [not_exists] at hcon
      rw [Finset.sum_eq_zero fun i _ => not_not.mp (hcon i)] at h
      norm_num at h
    obtain ⟨j, hj⟩ := hex
    have hsplit := Finset.add_sum_erase univ f (Finset.mem_univ j)
    have hrest_nn : ∀ i ∈ (univ : Finset ι).erase j, 0 ≤ f i := fun i _ => hnn i
    have hrest := Finset.sum_nonneg hrest_nn
    have hjnn := hnn j
    have hjev := hev j
    have hj2 : f j = 2 := by omega
    have hrest0 : ∑ i ∈ (univ : Finset ι).erase j, f i = 0 := by omega
    exact ⟨j, hj2, fun i hi => (Finset.sum_eq_zero_iff_of_nonneg hrest_nn).mp hrest0 i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)⟩
  · rintro ⟨j, hj2, hothers⟩
    rw [← Finset.add_sum_erase univ f (Finset.mem_univ j), hj2,
      Finset.sum_eq_zero fun i hi => hothers i (Finset.ne_of_mem_erase hi), add_zero]

theorem xor_decide_eq_iff (a b c e : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable e] :
    xor (decide a) (decide b) = xor (decide c) (decide e) ↔ ((a ↔ c) ↔ (b ↔ e)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases he : e <;>
    simp [ha, hb, hc, he]

/-! ### The loss of a step and the cost identity -/

/-- on an odd side the doubled centred coordinate is even -/
theorem X_even (b : Fin r) (hb : Odd (n b)) (v : ∀ i, Fin (n i)) :
    ∃ c : ℤ, X n b v = 2 * c := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨((v b : ℕ) : ℤ) - c, ?_⟩
  unfold X
  omega

/-- the loss of a step is the sum of the losses of its coordinates -/
theorem loss2_eq_sum (u v : ∀ i, Fin (n i)) :
    loss2 n u v = ∑ i, (|X n i u| + |X n i v| - |X n i u - X n i v|) := by
  unfold loss2 W
  rw [two_mul_dist1, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- **The cost identity**: the doubled length of a Hamiltonian path is
`2 S - W (first) - W (last) - ∑ losses`. -/
theorem key_identity (hn : ∀ i, 0 < n i) (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i))
    (hp : Function.Bijective p) :
    2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
      = 2 * (S n : ℤ) - W n (p 0) - W n (p (Fin.last m))
        - ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) := by
  have hadj := sum_adjacent m fun t => W n (p t)
  have hsumW : ∑ t, W n (p t) = (S n : ℤ) := by
    rw [← sum_W n hn]
    exact hp.sum_comp (W n)
  have hmul : ∑ t : Fin m, 2 * dist1 n (p t.castSucc) (p t.succ)
      = 2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) := by
    rw [Finset.mul_sum]
  unfold loss2
  rw [Finset.sum_sub_distrib, hadj, hsumW, hmul]
  ring

end Extremal

theorem loss2_nonneg (u v : ∀ i, Fin (n i)) : 0 ≤ loss2 n u v := by
  unfold loss2
  rw [two_mul_dist1]
  exact sub_nonneg.mpr (dist_le n u v)

/-- a step is loss-free iff the two vertices are on opposite sides of the centre in every
coordinate -/
theorem loss2_eq_zero_iff (u v : ∀ i, Fin (n i)) :
    loss2 n u v = 0 ↔ ∀ i, X n i u * X n i v ≤ 0 := by
  have hnn : ∀ i ∈ (univ : Finset (Fin r)),
      0 ≤ |X n i u| + |X n i v| - |X n i u - X n i v| :=
    fun i _ => Extremal.term_nonneg _ _
  rw [Extremal.loss2_eq_sum, Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i
    exact (Extremal.term_eq_zero_iff _ _).mp (h i (Finset.mem_univ i))
  · intro h i _
    exact (Extremal.term_eq_zero_iff _ _).mpr (h i)

/-- a step loses exactly one unit iff there is exactly one clash, on an even side, next to the
centre -/
theorem loss2_eq_two_iff (u v : ∀ i, Fin (n i)) :
    loss2 n u v = 2 ↔ ∃ j, Even (n j) ∧ 0 < X n j u * X n j v ∧ min |X n j u| |X n j v| = 1 ∧
      ∀ i, i ≠ j → X n i u * X n i v ≤ 0 := by
  rw [Extremal.loss2_eq_sum,
    Extremal.sum_eq_two_iff (fun i => |X n i u| + |X n i v| - |X n i u - X n i v|)
      (fun i => Extremal.term_nonneg _ _) (fun i => Extremal.term_even _ _)]
  constructor
  · rintro ⟨j, hj2, hothers⟩
    obtain ⟨hpos, hmin⟩ := (Extremal.term_eq_two_iff _ _).mp hj2
    refine ⟨j, ?_, hpos, hmin, fun i hi => (Extremal.term_eq_zero_iff _ _).mp (hothers i hi)⟩
    -- the side `j` is even: on an odd side a clash costs at least two units
    by_contra hev
    obtain ⟨cu, hcu⟩ := Extremal.X_even n j (Nat.not_even_iff_odd.mp hev) u
    obtain ⟨cv, hcv⟩ := Extremal.X_even n j (Nat.not_even_iff_odd.mp hev) v
    rw [hcu, hcv] at hmin
    rcases abs_cases (2 * cu) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (2 * cv) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    omega
  · rintro ⟨j, -, hpos, hmin, hothers⟩
    exact ⟨j, (Extremal.term_eq_two_iff _ _).mpr ⟨hpos, hmin⟩,
      fun i hi => (Extremal.term_eq_zero_iff _ _).mpr (hothers i hi)⟩

/-- the class does not depend on the reference side -/
theorem cls_eq_iff (i0 : Fin r) (hi0 : Even (n i0)) (u v : ∀ i, Fin (n i)) :
    cls n i0 u = cls n i0 v ↔
      (∀ i ∈ E n, (0 < X n i u ↔ 0 < X n i v)) ∨ (∀ i ∈ E n, (0 < X n i u ↔ ¬ 0 < X n i v)) := by
  have hmem : ∀ i, i ∈ E n ↔ Even (n i) := fun i => by simp [E]
  -- at an even side `i` the classes agree iff
  -- "the signs agree at `i`" is equivalent to "the signs agree at `i0`"
  have hcls : ∀ i, Even (n i) → (cls n i0 u i = cls n i0 v i ↔
      ((0 < X n i u ↔ 0 < X n i v) ↔ (0 < X n i0 u ↔ 0 < X n i0 v))) := by
    intro i hev
    have h1 : ∀ w : ∀ i, Fin (n i),
        cls n i0 w i = xor (decide (0 < X n i w)) (decide (0 < X n i0 w)) := by
      intro w
      simp [cls, hev]
    rw [h1 u, h1 v]
    exact Extremal.xor_decide_eq_iff _ _ _ _
  constructor
  · intro h
    have key : ∀ i ∈ E n, ((0 < X n i u ↔ 0 < X n i v) ↔ (0 < X n i0 u ↔ 0 < X n i0 v)) :=
      fun i hi => (hcls i ((hmem i).mp hi)).mp (congrFun h i)
    by_cases h0 : (0 < X n i0 u ↔ 0 < X n i0 v)
    · exact Or.inl fun i hi => (key i hi).mpr h0
    · refine Or.inr fun i hi => ?_
      have := key i hi
      tauto
  · intro h
    funext i
    by_cases hev : Even (n i)
    · rw [hcls i hev]
      rcases h with h | h
      · have h1 := h i ((hmem i).mpr hev)
        have h2 := h i0 ((hmem i0).mpr hi0)
        tauto
      · have h1 := h i ((hmem i).mpr hev)
        have h2 := h i0 ((hmem i0).mpr hi0)
        tauto
    · simp [cls, hev]

/-- central vertices -/
theorem W_eq_card_iff (v : ∀ i, Fin (n i)) :
    W n v = (E n).card ↔ ∀ i, (Even (n i) → |X n i v| = 1) ∧ (¬ Even (n i) → X n i v = 0) := by
  have hcard : ((E n).card : ℤ) = ∑ i : Fin r, (if Even (n i) then (1 : ℤ) else 0) :=
    (Finset.sum_boole (fun i => Even (n i)) univ).symm
  have hterm : ∀ i ∈ (univ : Finset (Fin r)),
      0 ≤ |X n i v| - (if Even (n i) then (1 : ℤ) else 0) := by
    intro i _
    by_cases hev : Even (n i)
    · rw [if_pos hev]
      obtain ⟨a, ha⟩ := odd_X n hev v
      rw [ha]
      rcases abs_cases (2 * a + 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    · rw [if_neg hev, sub_zero]
      exact abs_nonneg _
  have hsum : W n v - ((E n).card : ℤ)
      = ∑ i, (|X n i v| - (if Even (n i) then (1 : ℤ) else 0)) := by
    rw [hcard, Finset.sum_sub_distrib]
    rfl
  rw [← sub_eq_zero, hsum, Finset.sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    constructor
    · intro hev
      rw [if_pos hev] at hi
      linarith
    · intro hev
      rw [if_neg hev, sub_zero] at hi
      exact abs_eq_zero.mp hi
  · intro h i _
    by_cases hev : Even (n i)
    · rw [if_pos hev, (h i).1 hev, sub_self]
    · rw [if_neg hev, (h i).2 hev, abs_zero, sub_zero]

/-- Regime "at least one even side, not 2 × odd". -/
theorem optimal_iff_even (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0))
    (hex : ¬ (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n ↔
      W n (p 0) = (E n).card ∧ W n (p (Fin.last m)) = (E n).card ∧
      (∀ t : Fin m, cls n i0 (p t.castSucc) = cls n i0 (p t.succ) →
          loss2 n (p t.castSucc) (p t.succ) = 0) ∧
      (∀ t : Fin m, cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) →
          loss2 n (p t.castSucc) (p t.succ) = 2) ∧
      (univ.filter fun t : Fin m => cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card
          = 2 ^ ((E n).card - 1) - 1 := by
  have hn0 : ∀ i, 0 < n i := fun i => lt_of_lt_of_le two_pos (hn i)
  have hkey := Extremal.key_identity n hn0 m p hp
  have hk : (E n).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩)
  -- the number of classes
  have hcl := card_classes n hn i0 hi0
  obtain ⟨P, hP⟩ : ∃ P : ℕ, 2 ^ ((E n).card - 1) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
  have hexc : excess n = ((E n).card : ℤ) + (P : ℤ) - 1 := by
    unfold excess
    rw [if_neg hk, if_neg hex, ← hP, Nat.cast_pow, Nat.cast_ofNat]
  rw [hexc, hP]
  rw [hP] at hcl
  -- the ends
  have hW0 := W_ge n (p 0)
  have hWl := W_ge n (p (Fin.last m))
  -- the number of class changes
  have hch : (univ.image fun t => cls n i0 (p t)).card ≤ 1 +
      (univ.filter fun t : Fin m => cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card :=
    card_image_le_changes m fun t => cls n i0 (p t)
  have himg : (univ.image fun t => cls n i0 (p t)) = univ.image (cls n i0) := by
    have hcomp : (fun t => cls n i0 (p t)) = (cls n i0) ∘ p := rfl
    rw [hcomp, ← Finset.image_image, Finset.image_univ_of_surjective hp.surjective]
  rw [himg] at hch
  -- every step loses at least `2` if it changes the class
  have hloss : ∀ t ∈ (univ : Finset (Fin m)),
      0 ≤ loss2 n (p t.castSucc) (p t.succ)
        - (if cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) then (2 : ℤ) else 0) := by
    intro t _
    by_cases ht : cls n i0 (p t.castSucc) = cls n i0 (p t.succ)
    · rw [if_neg (not_not.mpr ht), sub_zero]
      exact loss2_nonneg n _ _
    · rw [if_pos ht]
      have := step_bound n i0 hi0 _ _ ht
      unfold loss2
      rw [two_mul_dist1]
      linarith
  have hcsum : ∑ t : Fin m,
      (if cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) then (2 : ℤ) else 0)
      = 2 * ((univ.filter fun t : Fin m =>
          cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum := Finset.sum_nonneg hloss
  rw [Finset.sum_sub_distrib, hcsum] at hsum
  -- name the number of class changes
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (univ.filter fun t : Fin m =>
      cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card = c := ⟨_, rfl⟩
  rw [hc] at hch hsum hcsum ⊢
  have hPc : (P : ℤ) ≤ 1 + (c : ℤ) := by exact_mod_cast le_trans hcl hch
  constructor
  · intro h
    have hWeq0 : W n (p 0) = (E n).card := by linarith
    have hWeql : W n (p (Fin.last m)) = (E n).card := by linarith
    have hcz : (c : ℤ) = (P : ℤ) - 1 := by linarith
    have hzero : ∑ t : Fin m, (loss2 n (p t.castSucc) (p t.succ)
        - (if cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) then (2 : ℤ) else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, hcsum]
      linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hloss).mp hzero
    refine ⟨hWeq0, hWeql, fun t ht => ?_, fun t ht => ?_, by omega⟩
    · have := heach t (Finset.mem_univ t)
      rw [if_neg (not_not.mpr ht), sub_zero] at this
      exact this
    · have := heach t (Finset.mem_univ t)
      rw [if_pos ht] at this
      linarith
  · rintro ⟨hWeq0, hWeql, h0, h2, hcard⟩
    have hL : ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 2 * (c : ℤ) := by
      rw [← hcsum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : cls n i0 (p t.castSucc) = cls n i0 (p t.succ)
      · rw [if_neg (not_not.mpr ht)]
        exact h0 t ht
      · rw [if_pos ht]
        exact h2 t ht
    have hcz : (c : ℤ) = (P : ℤ) - 1 := by omega
    linarith

/-- Regime "all sides odd". -/
theorem optimal_iff_odd (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) (hodd : ∀ i, Odd (n i))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n ↔
      W n (p 0) + W n (p (Fin.last m)) = 2 ∧
      ∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 := by
  have hn0 : ∀ i, 0 < n i := fun i => lt_of_lt_of_le two_pos (hn i)
  have hkey := Extremal.key_identity n hn0 m p hp
  have hE : (E n).card = 0 := by
    rw [Finset.card_eq_zero, E, Finset.filter_eq_empty_iff]
    intro i _
    exact Nat.not_even_iff_odd.mpr (hodd i)
  have hexc : excess n = 1 := by
    unfold excess
    rw [if_pos hE]
  have hm : 1 ≤ m := by
    have h1 := Main.card_eq_prod n p hp
    have h2 := Main.two_le_prod n hr hn
    omega
  -- the two ends are not both the centre
  have hends : 2 ≤ W n (p 0) + W n (p (Fin.last m)) := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 := W_nonneg n (p 0)
    have h1 := W_nonneg n (p (Fin.last m))
    have e0 := X_eq_zero_of_W_lt_two n hodd (p 0) (by linarith)
    have e1 := X_eq_zero_of_W_lt_two n hodd (p (Fin.last m)) (by linarith)
    have heq : p 0 = p (Fin.last m) := eq_of_X_eq n _ _ fun i => by rw [e0 i, e1 i]
    have hv := congrArg Fin.val (hp.injective heq)
    rw [Fin.val_zero, Fin.val_last] at hv
    omega
  have hnn : ∀ t ∈ (univ : Finset (Fin m)), 0 ≤ loss2 n (p t.castSucc) (p t.succ) :=
    fun t _ => loss2_nonneg n _ _
  have hsum := Finset.sum_nonneg hnn
  rw [hexc]
  constructor
  · intro h
    have h0 : ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 := by linarith
    exact ⟨by linarith,
      fun t => (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 t (Finset.mem_univ t)⟩
  · rintro ⟨h1, h2⟩
    have h0 : ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 :=
      Finset.sum_eq_zero fun t _ => h2 t
    linarith

namespace Extremal

/-! ### The box `2 × odd` -/

/-- on a side of length `2` the doubled centred coordinates of all vertices add up to `0` -/
theorem sum_X_two (a : Fin r) (ha : n a = 2) : ∑ v : (∀ i, Fin (n i)), X n a v = 0 := by
  have h1 := sum_coord n a (fun j x => 2 * ((x : ℕ) : ℤ) - ((n j : ℤ) - 1))
  have h2 : ∑ x : Fin (n a), (2 * ((x : ℕ) : ℤ) - ((n a : ℤ) - 1)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => 2 * (x : ℤ) - ((n a : ℤ) - 1)) (n a), ha]
    norm_num [Finset.sum_range_succ]
  unfold X
  rw [h1, h2, zero_mul]

theorem four_dvd (α β x y : ℤ) (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) :
    (4 : ℤ) ∣ (1 + |2 * x|) + (1 + |2 * y|) - (|α - β| + |2 * x - 2 * y|) - (α + β) := by
  rcases abs_cases (2 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (2 * y) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (2 * x - 2 * y) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases (α - β) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  omega

/-- in the box `2 × odd` the loss of a step is, modulo `4`, the sum of the doubled centred
coordinates of its two ends on the side of length `2` -/
theorem step_dvd (n : Fin 2 → ℕ) (a b : Fin 2) (hab : a ≠ b) (ha : n a = 2) (hb : Odd (n b))
    (u v : ∀ i, Fin (n i)) : (4 : ℤ) ∣ loss2 n u v - (X n a u + X n a v) := by
  obtain ⟨x, hx⟩ := X_even n b hb u
  obtain ⟨y, hy⟩ := X_even n b hb v
  unfold loss2
  rw [two_mul_dist1, TwoOdd.W_eq n a b hab ha, TwoOdd.W_eq n a b hab ha, TwoOdd.sum_two a b hab,
    hx, hy]
  exact four_dvd _ _ _ _ (TwoOdd.Xa_cases n a ha u) (TwoOdd.Xa_cases n a ha v)

end Extremal

/-- Regime "2 × odd". -/
theorem optimal_iff_two_odd (n : Fin 2 → ℕ) (a b : Fin 2) (hab : a ≠ b) (ha : n a = 2)
    (hb : Odd (n b)) (hb3 : 3 ≤ n b)
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - 2 ↔
      W n (p 0) + W n (p (Fin.last m)) = 4 ∧
      ∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 := by
  have hn0 : ∀ i, 0 < n i := by
    intro i
    rcases TwoOdd.eq_or_eq a b hab i with h | h <;> rw [h] <;> omega
  have hkey := Extremal.key_identity n hn0 m p hp
  have hnn : ∀ t ∈ (univ : Finset (Fin m)), 0 ≤ loss2 n (p t.castSucc) (p t.succ) :=
    fun t _ => loss2_nonneg n _ _
  have hsum := Finset.sum_nonneg hnn
  constructor
  · intro h
    -- the weights of the two ends
    obtain ⟨x0, hx0⟩ := Extremal.X_even n b hb (p 0)
    obtain ⟨x1, hx1⟩ := Extremal.X_even n b hb (p (Fin.last m))
    have hW0 := TwoOdd.W_eq n a b hab ha (p 0)
    have hW1 := TwoOdd.W_eq n a b hab ha (p (Fin.last m))
    -- the total loss modulo `4`
    have hdvd : (4 : ℤ) ∣ ∑ t : Fin m, (loss2 n (p t.castSucc) (p t.succ)
        - (X n a (p t.castSucc) + X n a (p t.succ))) :=
      Finset.dvd_sum fun t _ => Extremal.step_dvd n a b hab ha hb _ _
    have hadj := sum_adjacent m fun t => X n a (p t)
    have hsumX : ∑ t, X n a (p t) = 0 := by
      rw [← Extremal.sum_X_two n a ha]
      exact hp.sum_comp (X n a)
    rw [Finset.sum_sub_distrib, hadj, hsumX] at hdvd
    -- the two ends are not both central
    have hne : ¬ (X n b (p 0) = 0 ∧ X n b (p (Fin.last m)) = 0) := by
      rintro ⟨h0, h1⟩
      rw [h0, abs_zero] at hW0
      rw [h1, abs_zero] at hW1
      have hL : ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 2 := by linarith
      rw [hL] at hdvd
      have hXa : X n a (p 0) = X n a (p (Fin.last m)) := by
        rcases TwoOdd.Xa_cases n a ha (p 0) with e0 | e0 <;>
        rcases TwoOdd.Xa_cases n a ha (p (Fin.last m)) with e1 | e1 <;>
        omega
      have heq : p 0 = p (Fin.last m) :=
        TwoOdd.eq_of_Xa_Xb n a b hab _ _ hXa (by rw [h0, h1])
      -- so the path has a single vertex and no loss at all
      have hv := congrArg Fin.val (hp.injective heq)
      rw [Fin.val_zero, Fin.val_last] at hv
      subst hv
      simp at hL
    rw [hx0] at hW0 hne
    rw [hx1] at hW1 hne
    have hfin : W n (p 0) + W n (p (Fin.last m)) = 4 ∧
        ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 := by
      rcases abs_cases (2 * x0) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases (2 * x1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      omega
    exact ⟨hfin.1,
      fun t => (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hfin.2 t (Finset.mem_univ t)⟩
  · rintro ⟨h1, h2⟩
    have h0 : ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 :=
      Finset.sum_eq_zero fun t _ => h2 t
    linarith

end GridHP

#print axioms GridHP.optimal_iff_even
#print axioms GridHP.optimal_iff_odd
#print axioms GridHP.optimal_iff_two_odd
