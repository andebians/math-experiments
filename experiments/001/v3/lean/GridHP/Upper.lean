import Mathlib

/-!
# The maximum Manhattan length of a Hamiltonian path in a box: upper bound

Box `D = ∏ i, Fin (n i)` (coordinates `0 .. n i - 1`), `dist1` the Manhattan distance.  A Hamiltonian
path is a bijection `p : Fin (m + 1) → (∀ i, Fin (n i))`; its length is
`∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)`.

`X n i v = 2 * v i - (n i - 1)` is the doubled coordinate measured from the centre of the box,
`W n v = ∑ i, |X n i v|`, `E n` the set of even sides, `S n = ∑ i, (∏ j, n j) / n i * (n i ^ 2 / 2)`.

Main statements (see RESULT.md, Proposition 5.1 and Lemma 4.2):

* `length_le_of_even`: all sides `≥ 2`, some side even, `k = (E n).card`:
  `length p ≤ S n - k - 2 ^ (k - 1) + 1`.
* `length_le_of_odd`: all sides odd, at least two vertices: `length p ≤ S n - 1`.
* `sum_W`: `∑ v, W n v = S n`.
* `box234`: the maximum for the box `2 × 3 × 4` is `101` (upper bound from `length_le_of_even`, lower
  bound from an explicit path checked by `decide`).

This file is the upper bound only (a verbatim copy of `lean/GridHP.lean` except for this paragraph).
The sharp bound for the exceptional family `2 × odd` is in `GridHP/TwoOdd.lean`, the matching
constructions for all boxes are in `GridHP/Exists.lean`, and the exact formula is assembled in
`GridHP/Main.lean` (`GridHP.exact_formula`).
-/

open Finset

namespace GridHP

/-! ### Abstract part -/

theorem sum_adjacent (m : ℕ) (f : Fin (m + 1) → ℤ) :
    ∑ t : Fin m, (f t.castSucc + f t.succ) = 2 * ∑ t, f t - f 0 - f (Fin.last m) := by
  have h1 := Fin.sum_univ_castSucc f
  have h2 := Fin.sum_univ_succ f
  rw [Finset.sum_add_distrib]
  linarith

/-- A sequence taking `c` distinct values changes value at least `c - 1` times. -/
theorem card_image_le_changes {α : Type*} [DecidableEq α] (m : ℕ) (g : Fin (m + 1) → α) :
    (univ.image g).card ≤ 1 + (univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).card := by
  have key : ∀ s : Fin (m + 1), g s ∈
      insert (g 0) ((univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).image fun t => g t.succ) := by
    intro s
    induction s using Fin.induction with
    | zero => exact Finset.mem_insert_self _ _
    | succ t ih =>
      by_cases h : g t.castSucc = g t.succ
      · rw [← h]; exact ih
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, by simp [h], rfl⟩)
  have hsub : univ.image g ⊆
      insert (g 0) ((univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).image fun t => g t.succ) := by
    intro a ha
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
    exact key s
  calc (univ.image g).card
      ≤ (insert (g 0) ((univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).image
          fun t => g t.succ)).card := Finset.card_le_card hsub
    _ ≤ ((univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).image fun t => g t.succ).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (univ.filter fun t : Fin m => g t.castSucc ≠ g t.succ).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = _ := by ring

/-- The star bound with losses: if every step costs at most `W u + W v`, and at most
`W u + W v - δ` when the two ends lie in different classes, then a sequence visiting `c` classes has
length at most `2 ∑ W - W(first) - W(last) - δ (c - 1)`. -/
theorem abstract_bound {V α : Type*} [DecidableEq α] (m : ℕ) (p : Fin (m + 1) → V)
    (d : V → V → ℤ) (W : V → ℤ) (cls : V → α) (δ : ℤ) (hδ : 0 ≤ δ)
    (h1 : ∀ u v, d u v ≤ W u + W v)
    (h2 : ∀ u v, cls u ≠ cls v → d u v ≤ W u + W v - δ) :
    ∑ t : Fin m, d (p t.castSucc) (p t.succ) ≤
      2 * ∑ t, W (p t) - W (p 0) - W (p (Fin.last m))
        - δ * (((univ.image fun t => cls (p t)).card : ℤ) - 1) := by
  set C := univ.filter fun t : Fin m => cls (p t.castSucc) ≠ cls (p t.succ) with hC
  have key : ∀ t : Fin m, d (p t.castSucc) (p t.succ) ≤
      (W (p t.castSucc) + W (p t.succ)) - (if t ∈ C then δ else 0) := by
    intro t
    by_cases ht : cls (p t.castSucc) = cls (p t.succ)
    · have hn : t ∉ C := by simp [hC, ht]
      rw [if_neg hn, sub_zero]
      exact h1 _ _
    · have hn : t ∈ C := by simp [hC, ht]
      rw [if_pos hn]
      exact h2 _ _ ht
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin m))) => key t
  rw [Finset.sum_sub_distrib, sum_adjacent m fun t => W (p t)] at hsum
  have hind : ∑ t : Fin m, (if t ∈ C then δ else 0) = δ * (C.card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hcard := card_image_le_changes m fun t => cls (p t)
  have hcard' : ((univ.image fun t => cls (p t)).card : ℤ) - 1 ≤ (C.card : ℤ) := by
    have : ((univ.image fun t => cls (p t)).card : ℤ) ≤ 1 + (C.card : ℤ) := by exact_mod_cast hcard
    linarith
  have := mul_le_mul_of_nonneg_left hcard' hδ
  rw [hind] at hsum
  linarith

/-! ### The box -/

variable {r : ℕ} (n : Fin r → ℕ)

/-- Doubled coordinate measured from the centre: `2 v_i - (n_i - 1)`. -/
def X (i : Fin r) (v : ∀ i, Fin (n i)) : ℤ := 2 * ((v i : ℕ) : ℤ) - ((n i : ℤ) - 1)

/-- Twice the Manhattan distance to the centre. -/
def W (v : ∀ i, Fin (n i)) : ℤ := ∑ i, |X n i v|

/-- Manhattan distance. -/
def dist1 (u v : ∀ i, Fin (n i)) : ℤ := ∑ i, |((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)|

/-- The set of even sides. -/
def E : Finset (Fin r) := univ.filter fun i => Even (n i)

theorem two_mul_dist1 (u v : ∀ i, Fin (n i)) :
    2 * dist1 n u v = ∑ i, |X n i u - X n i v| := by
  unfold dist1 X
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (2 * ((u i : ℕ) : ℤ) - ((n i : ℤ) - 1)) - (2 * ((v i : ℕ) : ℤ) - ((n i : ℤ) - 1))
      = 2 * (((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)) by ring, abs_mul]
  simp

theorem abs_sub_le_of_same_sign (x y : ℤ) (hx : Odd x) (hy : Odd y) (h : 0 < x ↔ 0 < y) :
    |x - y| ≤ |x| + |y| - 2 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rcases abs_cases (2 * a + 1 - (2 * b + 1)) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (2 * a + 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (2 * b + 1) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  omega

theorem odd_X {i : Fin r} (hi : Even (n i)) (v : ∀ i, Fin (n i)) : Odd (X n i v) := by
  obtain ⟨c, hc⟩ := hi
  refine ⟨((v i : ℕ) : ℤ) - c, ?_⟩
  unfold X
  omega

theorem dist_le (u v : ∀ i, Fin (n i)) : ∑ i, |X n i u - X n i v| ≤ W n u + W n v := by
  unfold W
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub _ _

theorem W_nonneg (v : ∀ i, Fin (n i)) : 0 ≤ W n v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem W_ge (v : ∀ i, Fin (n i)) : ((E n).card : ℤ) ≤ W n v := by
  unfold W
  calc ((E n).card : ℤ) = ∑ i ∈ E n, (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ E n, |X n i v| := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨a, ha⟩ := odd_X n (Finset.mem_filter.mp hi).2 v
        rw [ha]
        rcases abs_cases (2 * a + 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    _ ≤ ∑ i, |X n i v| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

/-- The class of a vertex: its sign pattern on the even sides, up to a global sign
(normalised by the sign on a reference even side `i0`). -/
def cls (i0 : Fin r) (v : ∀ i, Fin (n i)) : Fin r → Bool :=
  fun i => decide (Even (n i)) && xor (decide (0 < X n i v)) (decide (0 < X n i0 v))

/-- A step between different classes loses at least one unit (two in doubled units). -/
theorem step_bound (i0 : Fin r) (hi0 : Even (n i0)) (u v : ∀ i, Fin (n i))
    (h : cls n i0 u ≠ cls n i0 v) :
    ∑ i, |X n i u - X n i v| ≤ W n u + W n v - 2 := by
  have hj : ∃ j, Even (n j) ∧ (0 < X n j u ↔ 0 < X n j v) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    by_cases hev : Even (n i)
    · by_cases h0 : (0 < X n i0 u ↔ 0 < X n i0 v)
      · exact ⟨i0, hi0, h0⟩
      · refine ⟨i, hev, ?_⟩
        by_contra hi'
        apply hi
        have hu : cls n i0 u i = xor (decide (0 < X n i u)) (decide (0 < X n i0 u)) := by
          simp [cls, hev]
        have hv : cls n i0 v i = xor (decide (0 < X n i v)) (decide (0 < X n i0 v)) := by
          simp [cls, hev]
        rw [hu, hv]
        by_cases a : 0 < X n i u <;> by_cases b : 0 < X n i0 u <;>
        by_cases c : 0 < X n i v <;> by_cases e : 0 < X n i0 v <;> simp_all
    · exfalso; apply hi; simp [cls, hev]
  obtain ⟨j, hj, hs⟩ := hj
  have hstep : ∀ i ∈ (univ : Finset (Fin r)),
      |X n i u - X n i v| ≤ |X n i u| + |X n i v| - (if i = j then 2 else 0) := by
    intro i _
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact abs_sub_le_of_same_sign _ _ (odd_X n hj u) (odd_X n hj v) hs
    · rw [if_neg hij, sub_zero]
      exact abs_sub _ _
  have h3 : ∑ i : Fin r, (if i = j then (2 : ℤ) else 0) = 2 := by simp
  have := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h3] at this
  exact this

/-- The vertex in the corner that is high exactly on the sides in `T`. -/
def corner (hn : ∀ i, 2 ≤ n i) (T : Finset (Fin r)) : ∀ i, Fin (n i) :=
  fun i => if i ∈ T then ⟨n i - 1, by have := hn i; omega⟩ else ⟨0, by have := hn i; omega⟩

theorem X_corner_pos (hn : ∀ i, 2 ≤ n i) (T : Finset (Fin r)) (i : Fin r) :
    0 < X n i (corner n hn T) ↔ i ∈ T := by
  have := hn i
  unfold X corner
  by_cases hi : i ∈ T
  · simp only [hi, if_true, iff_true]
    omega
  · simp only [hi, if_false, iff_false]
    omega

/-- There are at least `2 ^ (k - 1)` classes. -/
theorem card_classes (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0)) :
    2 ^ ((E n).card - 1) ≤ (univ.image (cls n i0)).card := by
  have hcard : ((E n).erase i0).powerset.card = 2 ^ ((E n).card - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (by simp [E, hi0])]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun T i => decide (i ∈ T))
  · intro T hT
    have hT' : T ⊆ (E n).erase i0 := Finset.mem_powerset.mp hT
    refine Finset.mem_image.mpr ⟨corner n hn T, Finset.mem_univ _, ?_⟩
    funext i
    have h0 : ¬ 0 < X n i0 (corner n hn T) := by
      rw [X_corner_pos]
      intro h
      exact (Finset.mem_erase.mp (hT' h)).1 rfl
    by_cases hi : i ∈ T
    · have hev : Even (n i) := (Finset.mem_filter.mp (Finset.mem_erase.mp (hT' hi)).2).2
      have hp : 0 < X n i (corner n hn T) := (X_corner_pos n hn T i).mpr hi
      simp [cls, hev, hp, h0, hi]
    · have hp : ¬ 0 < X n i (corner n hn T) := fun h => hi ((X_corner_pos n hn T i).mp h)
      simp [cls, hp, h0, hi]
  · intro T _ T' _ h
    ext i
    have := congrFun h i
    simpa using this

/-- **Upper bound, at least one even side.** -/
theorem upper_bound_even (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) ≤
      2 * ∑ v, W n v - 2 * ((E n).card : ℤ) - 2 * (2 ^ ((E n).card - 1) - 1) := by
  have hab := abstract_bound m p (fun u v => ∑ i, |X n i u - X n i v|) (W n) (cls n i0) 2
    (by norm_num) (dist_le n) (fun u v h => step_bound n i0 hi0 u v h)
  have hlen : 2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
      = ∑ t : Fin m, ∑ i, |X n i (p t.castSucc) - X n i (p t.succ)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => two_mul_dist1 n _ _
  have hsumW : ∑ t, W n (p t) = ∑ v, W n v := hp.sum_comp (W n)
  have himg : (univ.image fun t => cls n i0 (p t)) = univ.image (cls n i0) := by
    have hcomp : (fun t => cls n i0 (p t)) = (cls n i0) ∘ p := rfl
    rw [hcomp, ← Finset.image_image, Finset.image_univ_of_surjective hp.surjective]
  have hc : ((2 : ℤ) ^ ((E n).card - 1)) ≤ ((univ.image (cls n i0)).card : ℤ) := by
    exact_mod_cast card_classes n hn i0 hi0
  have hw0 := W_ge n (p 0)
  have hw1 := W_ge n (p (Fin.last m))
  rw [hlen]
  rw [hsumW, himg] at hab
  linarith

theorem X_eq_zero_of_W_lt_two (hodd : ∀ i, Odd (n i)) (v : ∀ i, Fin (n i)) (h : W n v < 2)
    (i : Fin r) : X n i v = 0 := by
  have hle : |X n i v| ≤ W n v :=
    Finset.single_le_sum (f := fun i => |X n i v|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := hodd i
  have hX : X n i v = 2 * (((v i : ℕ) : ℤ) - c) := by
    unfold X
    omega
  rw [hX] at hle ⊢
  rcases abs_cases (2 * (((v i : ℕ) : ℤ) - c)) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> omega

theorem eq_of_X_eq (u v : ∀ i, Fin (n i)) (h : ∀ i, X n i u = X n i v) : u = v := by
  funext i
  have := h i
  unfold X at this
  apply Fin.ext
  omega

/-- **Upper bound, all sides odd.** -/
theorem upper_bound_odd (hodd : ∀ i, Odd (n i)) (m : ℕ) (hm : 1 ≤ m)
    (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) ≤ 2 * ∑ v, W n v - 2 := by
  have hab := abstract_bound m p (fun u v => ∑ i, |X n i u - X n i v|) (W n) (fun _ => ()) 0
    (le_refl 0) (dist_le n) (fun u v h => absurd rfl h)
  have hlen : 2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
      = ∑ t : Fin m, ∑ i, |X n i (p t.castSucc) - X n i (p t.succ)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => two_mul_dist1 n _ _
  have hsumW : ∑ t, W n (p t) = ∑ v, W n v := hp.sum_comp (W n)
  have hends : 2 ≤ W n (p 0) + W n (p (Fin.last m)) := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 := W_nonneg n (p 0)
    have h1 := W_nonneg n (p (Fin.last m))
    have e0 := X_eq_zero_of_W_lt_two n hodd (p 0) (by linarith)
    have e1 := X_eq_zero_of_W_lt_two n hodd (p (Fin.last m)) (by linarith)
    have heq : p 0 = p (Fin.last m) := eq_of_X_eq n _ _ fun i => by rw [e0 i, e1 i]
    have := hp.injective heq
    have hv := congrArg Fin.val this
    simp at hv
    omega
  rw [hlen]
  rw [hsumW] at hab
  linarith

/-! ### The closed form of `∑ v, W n v` -/

theorem sum_abs_centered : ∀ n : ℕ,
    ∑ x ∈ range n, |2 * (x : ℤ) - ((n : ℤ) - 1)| = ((n ^ 2 / 2 : ℕ) : ℤ)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := sum_abs_centered n
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∀ x : ℕ, |2 * ((x + 1 : ℕ) : ℤ) - (((n + 2 : ℕ) : ℤ) - 1)|
        = |2 * (x : ℤ) - ((n : ℤ) - 1)| := by
      intro x
      congr 1
      push_cast
      ring
    simp only [hmid]
    rw [ih]
    have e1 : |2 * ((0 : ℕ) : ℤ) - (((n + 2 : ℕ) : ℤ) - 1)| = (n : ℤ) + 1 := by
      rcases abs_cases (2 * ((0 : ℕ) : ℤ) - (((n + 2 : ℕ) : ℤ) - 1)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        omega
    have e2 : |2 * (n : ℤ) - ((n : ℤ) - 1)| = (n : ℤ) + 1 := by
      rcases abs_cases (2 * (n : ℤ) - ((n : ℤ) - 1)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    rw [e1, e2]
    have h : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
    have h' : (n + 2) ^ 2 / 2 = n ^ 2 / 2 + 2 * n + 2 := by omega
    rw [h']
    push_cast
    ring

/-- Summing over the box a function of one coordinate. -/
theorem sum_coord (i : Fin r) (g : ∀ j, Fin (n j) → ℤ) :
    ∑ v : (∀ j, Fin (n j)), g i (v i)
      = (∑ x : Fin (n i), g i x) * ∏ j ∈ univ.erase i, (n j : ℤ) := by
  have h := Finset.prod_univ_sum (fun j => (univ : Finset (Fin (n j))))
    (fun j (x : Fin (n j)) => if j = i then g j x else 1)
  rw [Fintype.piFinset_univ] at h
  have hR : ∀ v : (∀ j, Fin (n j)), ∏ j, (if j = i then g j (v j) else 1) = g i (v i) := by
    intro v
    simp
  simp only [hR] at h
  rw [← h, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]

/-- `S(D) = ∑ i, (N / n i) * ⌊n i ^ 2 / 2⌋`. -/
def S : ℕ := ∑ i, (∏ j, n j) / n i * (n i ^ 2 / 2)

theorem sum_W (hn : ∀ i, 0 < n i) : ∑ v, W n v = (S n : ℤ) := by
  unfold W S
  rw [Finset.sum_comm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := sum_coord n i (fun j x => |2 * ((x : ℕ) : ℤ) - ((n j : ℤ) - 1)|)
  have h2 : ∑ x : Fin (n i), |2 * ((x : ℕ) : ℤ) - ((n i : ℤ) - 1)| = ((n i ^ 2 / 2 : ℕ) : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => |2 * (x : ℤ) - ((n i : ℤ) - 1)|) (n i)]
    exact sum_abs_centered (n i)
  have h3 : (∏ j, n j) / n i = ∏ j ∈ univ.erase i, n j := by
    rw [← Finset.mul_prod_erase univ n (Finset.mem_univ i)]
    exact Nat.mul_div_cancel_left _ (hn i)
  rw [h3]
  unfold X
  rw [h1, h2]
  push_cast
  ring

/-! ### Final statements -/

/-- **Theorem (upper bound), `k ≥ 1` even sides:** `length ≤ S - k - 2^(k-1) + 1`. -/
theorem length_le_of_even (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
      ≤ (S n : ℤ) - ((E n).card : ℤ) - 2 ^ ((E n).card - 1) + 1 := by
  have h := upper_bound_even n hn i0 hi0 m p hp
  rw [sum_W n fun i => by have := hn i; omega] at h
  linarith

/-- **Theorem (upper bound), all sides odd:** `length ≤ S - 1`. -/
theorem length_le_of_odd (hodd : ∀ i, Odd (n i)) (m : ℕ) (hm : 1 ≤ m)
    (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) ≤ (S n : ℤ) - 1 := by
  have h := upper_bound_odd n hodd m hm p hp
  rw [sum_W n fun i => (hodd i).pos] at h
  linarith

/-- The smallest case left open in arXiv:2611.19908: no Hamiltonian path of the `2 × 3 × 4` box is
longer than `101`. -/
theorem box234_le (p : Fin 24 → ∀ i, Fin (![2, 3, 4] i)) (hp : Function.Bijective p) :
    ∑ t : Fin 23, dist1 ![2, 3, 4] (p t.castSucc) (p t.succ) ≤ 101 := by
  have h := length_le_of_even ![2, 3, 4] (by decide) 0 (by decide) 23 p hp
  have hE : (E ![2, 3, 4]).card = 2 := by decide
  have hS : S ![2, 3, 4] = 104 := by
    simp [S, Fin.sum_univ_succ, Fin.prod_univ_succ]
  rw [hE, hS] at h
  norm_num at h
  exact h

/-! ### The `2 × 3 × 4` box: an explicit path of length `101` -/

/-- The ordering produced by `construct.py` for the box `2 × 3 × 4` (coordinates from `0`). -/
def tbl234 : Fin 24 → Fin 2 × Fin 3 × Fin 4 :=
  ![(1,1,2), (0,0,0), (1,2,3), (0,0,1), (1,2,2), (0,1,0), (1,0,3), (0,2,0), (1,0,2), (0,2,1),
    (1,1,3), (0,1,1), (1,1,1), (0,0,3), (1,2,0), (0,0,2), (1,2,1), (0,1,3), (1,0,0), (0,2,3),
    (1,0,1), (0,2,2), (1,1,0), (0,1,2)]

def path234 (t : Fin 24) : ∀ i, Fin (![2, 3, 4] i) :=
  fun i => match i with
    | 0 => (tbl234 t).1
    | 1 => (tbl234 t).2.1
    | 2 => (tbl234 t).2.2

theorem tbl234_injective : Function.Injective tbl234 := by decide +kernel

theorem path234_bijective : Function.Bijective path234 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro t t' h
    apply tbl234_injective
    have h0 : (tbl234 t).1 = (tbl234 t').1 := congrFun h 0
    have h1 : (tbl234 t).2.1 = (tbl234 t').2.1 := congrFun h 1
    have h2 : (tbl234 t).2.2 = (tbl234 t').2.2 := congrFun h 2
    exact Prod.ext h0 (Prod.ext h1 h2)
  · simp [Fin.prod_univ_succ]

theorem path234_length :
    ∑ t : Fin 23, dist1 ![2, 3, 4] (path234 t.castSucc) (path234 t.succ) = 101 := by
  decide +kernel

/-- **The smallest case left open in arXiv:2611.19908:** the maximum Manhattan length of a
Hamiltonian path of the `2 × 3 × 4` box is `101`. -/
theorem box234 :
    IsGreatest {L : ℤ | ∃ p : Fin 24 → ∀ i, Fin (![2, 3, 4] i), Function.Bijective p ∧
      L = ∑ t : Fin 23, dist1 ![2, 3, 4] (p t.castSucc) (p t.succ)} 101 :=
  ⟨⟨path234, path234_bijective, path234_length.symm⟩,
    fun _ ⟨p, hp, hL⟩ => hL ▸ box234_le p hp⟩

end GridHP

#print axioms GridHP.length_le_of_even
#print axioms GridHP.length_le_of_odd
#print axioms GridHP.sum_W
#print axioms GridHP.box234_le
#print axioms GridHP.box234
