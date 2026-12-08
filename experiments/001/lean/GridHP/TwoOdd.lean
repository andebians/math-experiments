import GridHP.Upper

/-!
# The exceptional family `2 × odd`: the upper bound `S - 2`

For the box `2 × n` with `n ≥ 3` odd exactly one side is even, so `length_le_of_even` only gives
`length ≤ S - 1`.  Here we show that this value is not attained:

* `length_le_two_odd`: every Hamiltonian path of the `2 × n` grid (`n ≥ 3` odd) has Manhattan
  length at most `S - 2`.

Sketch.  Write `X_a ∈ {-1, 1}` for the doubled centred coordinate on the side of length `2` and
`X_b ∈ 2ℤ` for the one on the odd side, so that `W = 1 + |X_b|`.  A path of length `S - 1` would
have no loss at all: both ends have `W = 1` (so `X_b = 0` there), and for every step `u → v` and
every coordinate `i` we have `|X_i u - X_i v| = |X_i u| + |X_i v|`.  Hence `f = X_a * X_b` satisfies
`f u * f v ≥ 0` along every step.  The only two vertices with `f = 0` are the two ends, so `f` has a
constant strict sign on the interior of the path; but the interior contains vertices with `f = 2`
and with `f = -2`.
-/

open Finset

namespace GridHP

namespace TwoOdd

/-! ### Elementary facts -/

/-- A sum over `Fin 2` split along two distinct indices. -/
theorem sum_two (a b : Fin 2) (hab : a ≠ b) (f : Fin 2 → ℤ) : ∑ i, f i = f a + f b := by
  have h : (univ : Finset (Fin 2)) = {a, b} := by
    revert a b
    decide
  rw [h, Finset.sum_pair hab]

theorem eq_or_eq (a b : Fin 2) (hab : a ≠ b) (i : Fin 2) : i = a ∨ i = b := by
  revert a b i
  decide

/-- A step without loss between two vertices whose first coordinates are `±1`: the products
`α * x` and `β * y` do not have opposite strict signs. -/
theorem int_step (α β x y : ℤ) (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1)
    (h : (1 + |x|) + (1 + |y|) ≤ |α - β| + |x - y|) : 0 ≤ (α * x) * (β * y) := by
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (x - y) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rw [h1, h2, h3] at h <;> norm_num at h <;> nlinarith

theorem pos_iff_of_mul_nonneg (x y : ℤ) (h : 0 ≤ x * y) (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < y ↔ 0 < x := by
  constructor
  · intro hy'
    by_contra hx'
    have : x < 0 := lt_of_le_of_ne (not_lt.mp hx') hx
    nlinarith
  · intro hx'
    by_contra hy'
    have : y < 0 := lt_of_le_of_ne (not_lt.mp hy') hy
    nlinarith

/-- Discrete intermediate value theorem: a sequence whose consecutive values never have opposite
strict signs and which does not vanish at interior positions has a constant sign there. -/
theorem sign_const (m : ℕ) (g : Fin (m + 1) → ℤ)
    (hstep : ∀ t : Fin m, 0 ≤ g t.castSucc * g t.succ)
    (hnz : ∀ t : Fin (m + 1), t ≠ 0 → t ≠ Fin.last m → g t ≠ 0)
    (s s' : Fin (m + 1)) (hs : s ≠ 0) (hs' : s ≠ Fin.last m)
    (ht : s' ≠ 0) (ht' : s' ≠ Fin.last m) :
    0 < g s ↔ 0 < g s' := by
  have key : ∀ k (hk : k + 1 < m), (0 < g ⟨k + 1, by omega⟩ ↔ 0 < g ⟨1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact Iff.rfl
    | succ k ih =>
      intro hk
      have h1 := hstep ⟨k + 1, by omega⟩
      have h2 : g ⟨k + 1, by omega⟩ ≠ 0 :=
        hnz _ (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega)
          (by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega)
      have h3 : g ⟨k + 1 + 1, by omega⟩ ≠ 0 :=
        hnz _ (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega)
          (by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega)
      rw [← ih (by omega)]
      exact pos_iff_of_mul_nonneg _ _ h1 h2 h3
  obtain ⟨sv, hsv⟩ := s
  obtain ⟨tv, htv⟩ := s'
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hs hs' ht ht'
  obtain ⟨k, rfl⟩ : ∃ k, sv = k + 1 := ⟨sv - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, tv = l + 1 := ⟨tv - 1, by omega⟩
  exact (key k (by omega)).trans (key l (by omega)).symm

/-! ### The box `2 × odd` -/

section Box

variable (n : Fin 2 → ℕ) (a b : Fin 2)

theorem Xa_cases (ha : n a = 2) (v : ∀ i, Fin (n i)) : X n a v = 1 ∨ X n a v = -1 := by
  have h := (v a).isLt
  unfold X
  omega

theorem W_eq (hab : a ≠ b) (ha : n a = 2) (v : ∀ i, Fin (n i)) : W n v = 1 + |X n b v| := by
  unfold W
  rw [sum_two a b hab]
  rcases Xa_cases n a ha v with h | h <;> rw [h] <;> simp

theorem eq_of_Xa_Xb (hab : a ≠ b) (u v : ∀ i, Fin (n i)) (h1 : X n a u = X n a v)
    (h2 : X n b u = X n b v) : u = v := by
  apply eq_of_X_eq n
  intro i
  rcases eq_or_eq a b hab i with h | h <;> rw [h] <;> assumption

theorem X_update_self (v : ∀ i, Fin (n i)) (x : Fin (n b)) :
    X n b (Function.update v b x) = 2 * ((x : ℕ) : ℤ) - ((n b : ℤ) - 1) := by
  unfold X
  rw [Function.update_self]

theorem X_update_ne (hab : a ≠ b) (v : ∀ i, Fin (n i)) (x : Fin (n b)) :
    X n a (Function.update v b x) = X n a v := by
  unfold X
  rw [Function.update_of_ne hab]

end Box

end TwoOdd

open TwoOdd in
/-- **The exceptional family `2 × odd`:** in the grid `2 × n` with `n ≥ 3` odd every Hamiltonian
path has Manhattan length at most `S - 2`. -/
theorem length_le_two_odd (n : Fin 2 → ℕ) (a b : Fin 2) (hab : a ≠ b) (ha : n a = 2)
    (hb : Odd (n b)) (hb3 : 3 ≤ n b)
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) ≤ (S n : ℤ) - 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have hn : ∀ i, 0 < n i := by
    intro i
    rcases eq_or_eq a b hab i with h | h <;> rw [h] <;> omega
  -- the cost identity
  have hlen : 2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
      = ∑ t : Fin m, ∑ i, |X n i (p t.castSucc) - X n i (p t.succ)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => two_mul_dist1 n _ _
  have hsumW : ∑ t, W n (p t) = (S n : ℤ) := by
    rw [← sum_W n hn]
    exact hp.sum_comp (W n)
  have hadj := sum_adjacent m fun t => W n (p t)
  have hloss_nonneg : ∀ t : Fin m, 0 ≤ W n (p t.castSucc) + W n (p t.succ)
      - ∑ i, |X n i (p t.castSucc) - X n i (p t.succ)| :=
    fun t => sub_nonneg.mpr (dist_le n _ _)
  have hloss_sum : ∑ t : Fin m, (W n (p t.castSucc) + W n (p t.succ)
      - ∑ i, |X n i (p t.castSucc) - X n i (p t.succ)|)
      = 2 * (S n : ℤ) - W n (p 0) - W n (p (Fin.last m))
        - 2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) := by
    rw [Finset.sum_sub_distrib, hadj, hsumW, hlen]
  have hsum_nonneg := Finset.sum_nonneg fun t (_ : t ∈ (univ : Finset (Fin m))) => hloss_nonneg t
  have hW0 : 1 ≤ W n (p 0) := by
    rw [W_eq n a b hab ha]
    have := abs_nonneg (X n b (p 0))
    linarith
  have hW1 : 1 ≤ W n (p (Fin.last m)) := by
    rw [W_eq n a b hab ha]
    have := abs_nonneg (X n b (p (Fin.last m)))
    linarith
  -- both ends have weight `1`, and no step loses anything
  have hW0' : W n (p 0) = 1 := by linarith
  have hW1' : W n (p (Fin.last m)) = 1 := by linarith
  have hloss_zero : ∀ t : Fin m, W n (p t.castSucc) + W n (p t.succ)
      - ∑ i, |X n i (p t.castSucc) - X n i (p t.succ)| = 0 := by
    intro t
    exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hloss_nonneg t).mp (by linarith) t
      (Finset.mem_univ t)
  have hXb0 : X n b (p 0) = 0 := by
    rw [W_eq n a b hab ha] at hW0'
    exact abs_eq_zero.mp (by linarith)
  have hXb1 : X n b (p (Fin.last m)) = 0 := by
    rw [W_eq n a b hab ha] at hW1'
    exact abs_eq_zero.mp (by linarith)
  -- `f = X_a * X_b` never changes strict sign along a step
  have hstep : ∀ t : Fin m, 0 ≤ (X n a (p t.castSucc) * X n b (p t.castSucc))
      * (X n a (p t.succ) * X n b (p t.succ)) := by
    intro t
    have h0 := hloss_zero t
    rw [W_eq n a b hab ha, W_eq n a b hab ha, sum_two a b hab] at h0
    exact int_step _ _ _ _ (Xa_cases n a ha _) (Xa_cases n a ha _) (by linarith)
  -- two vertices with `f = ±2`
  obtain ⟨c, hc⟩ := hb
  obtain ⟨sp, hsp⟩ := hp.surjective (Function.update (p 0) b ⟨c + 1, by omega⟩)
  obtain ⟨sm, hsm⟩ := hp.surjective (Function.update (p 0) b ⟨c - 1, by omega⟩)
  have hXbp : X n b (p sp) = 2 := by
    rw [hsp, X_update_self]
    show 2 * ((c + 1 : ℕ) : ℤ) - ((n b : ℤ) - 1) = 2
    omega
  have hXbm : X n b (p sm) = -2 := by
    rw [hsm, X_update_self]
    show 2 * ((c - 1 : ℕ) : ℤ) - ((n b : ℤ) - 1) = -2
    omega
  have hXap : X n a (p sp) = X n a (p 0) := by rw [hsp, X_update_ne n a b hab]
  have hXam : X n a (p sm) = X n a (p 0) := by rw [hsm, X_update_ne n a b hab]
  -- they are interior
  have hsp0 : sp ≠ 0 := by
    intro h
    rw [h, hXb0] at hXbp
    norm_num at hXbp
  have hsp1 : sp ≠ Fin.last m := by
    intro h
    rw [h, hXb1] at hXbp
    norm_num at hXbp
  have hsm0 : sm ≠ 0 := by
    intro h
    rw [h, hXb0] at hXbm
    norm_num at hXbm
  have hsm1 : sm ≠ Fin.last m := by
    intro h
    rw [h, hXb1] at hXbm
    norm_num at hXbm
  have h0last : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    have h1 : sp.val ≠ 0 := fun h' => hsp0 (Fin.ext (by rw [h', Fin.val_zero]))
    have h2 : sp.val ≠ m := fun h' => hsp1 (Fin.ext (by rw [h', Fin.val_last]))
    have h3 := sp.isLt
    have h4 := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_last] at h4
    omega
  -- the two ends are the only zeros of `f`
  have hXa0 := Xa_cases n a ha (p 0)
  have hXa1 := Xa_cases n a ha (p (Fin.last m))
  have hXa01 : X n a (p 0) ≠ X n a (p (Fin.last m)) := by
    intro h
    exact h0last (hp.injective (eq_of_Xa_Xb n a b hab _ _ h (by rw [hXb0, hXb1])))
  have hnz : ∀ t : Fin (m + 1), t ≠ 0 → t ≠ Fin.last m → X n a (p t) * X n b (p t) ≠ 0 := by
    intro t ht0 ht1 hgt
    have hXat := Xa_cases n a ha (p t)
    have hXbt : X n b (p t) = 0 := by
      rcases hXat with h | h <;> rw [h] at hgt <;> linarith
    have hor : X n a (p t) = X n a (p 0) ∨ X n a (p t) = X n a (p (Fin.last m)) := by omega
    rcases hor with h | h
    · exact ht0 (hp.injective (eq_of_Xa_Xb n a b hab _ _ h (by rw [hXbt, hXb0])))
    · exact ht1 (hp.injective (eq_of_Xa_Xb n a b hab _ _ h (by rw [hXbt, hXb1])))
  -- contradiction
  have hfin : (0 < X n a (p sp) * X n b (p sp) ↔ 0 < X n a (p sm) * X n b (p sm)) :=
    sign_const m (fun t => X n a (p t) * X n b (p t)) hstep hnz sp sm hsp0 hsp1 hsm0 hsm1
  rw [hXbp, hXap, hXbm, hXam] at hfin
  rcases hXa0 with h | h <;> rw [h] at hfin <;> norm_num at hfin

end GridHP

#print axioms GridHP.length_le_two_odd
