import GridHP.Extremal

/-!
Audit scratch file 2: sanity tests on concrete instances.
-/

open GridHP Finset

/-! ## 1. Values of `S` and `excess` -/

-- evaluation by the compiler/interpreter
#eval S ![2,3,4]
#eval excess ![2,3,4]
#eval (S ![2,3,4] : ℤ) - excess ![2,3,4]
#eval (excess ![2,5], excess ![5,2], excess ![3,3], excess ![2,2], excess ![4], excess ![2,3,3],
  excess ![2,2,5])
#eval ((S ![3,3,3] : ℤ) - excess ![3,3,3], (S ![4,4,4] : ℤ) - excess ![4,4,4],
  (S ![2,2,2,2] : ℤ) - excess ![2,2,2,2], (S ![2,4] : ℤ) - excess ![2,4], (S ![2,3] : ℤ) - excess ![2,3])

-- kernel-checked versions
example : S ![2,3,4] = 104 := by decide
example : excess ![2,3,4] = 3 := by decide
example : excess ![2,5] = 2 := by decide
example : excess ![5,2] = 2 := by decide
example : excess ![3,3] = 1 := by decide
example : excess ![2,2] = 3 := by decide
example : excess ![4] = 1 := by decide
example : excess ![2,3,3] = 1 := by decide
example : excess ![2,2,5] = 3 := by decide
example : excess ![2] = 1 := by decide
example : excess ![4,4,4] = 6 := by decide
example : excess ![2,2,2,2] = 11 := by decide
example : excess ![4,3] = 1 := by decide
example : excess ![6,2] = 3 := by decide
example : S ![4,4,4] = 384 := by decide
example : S ![3,3,3] = 108 := by decide
example : (E ![2,3,4]).card = 2 := by decide
example : E ![2,3,4] = {0, 2} := by decide

/-! ## 2. Vertices, `dist1`, `X`, `W`, `loss2`, `cls` on the box `2 × 3 × 4` -/

/-- the vertex `(a, b, c)` of the box `2 × 3 × 4` (coordinates from 0) -/
def mk234 (a : Fin 2) (b : Fin 3) (c : Fin 4) : ∀ i, Fin (![2, 3, 4] i) :=
  fun i => match i with
    | 0 => a
    | 1 => b
    | 2 => c

#eval dist1 ![2,3,4] (mk234 0 0 0) (mk234 1 2 3)
#eval (List.finRange 3).map fun i => X ![2,3,4] i (mk234 0 0 0)
#eval (List.finRange 3).map fun i => X ![2,3,4] i (mk234 1 1 2)
#eval (W ![2,3,4] (mk234 0 0 0), W ![2,3,4] (mk234 1 1 2), W ![2,3,4] (mk234 1 2 3))
#eval loss2 ![2,3,4] (mk234 1 1 2) (mk234 0 0 0)
#eval loss2 ![2,3,4] (mk234 0 0 0) (mk234 0 0 1)
#eval (List.finRange 3).map (cls ![2,3,4] 0 (mk234 0 0 0))
#eval (List.finRange 3).map (cls ![2,3,4] 0 (mk234 0 0 3))
#eval (List.finRange 3).map (cls ![2,3,4] 0 (mk234 1 2 0))

example : dist1 ![2,3,4] (mk234 0 0 0) (mk234 1 2 3) = 6 := by decide
example : dist1 ![2,3,4] (mk234 1 2 3) (mk234 0 0 0) = 6 := by decide
example : dist1 ![2,3,4] (mk234 1 1 1) (mk234 1 1 1) = 0 := by decide
example : W ![2,3,4] (mk234 0 0 0) = 6 := by decide
example : W ![2,3,4] (mk234 1 1 2) = 2 := by decide
example : X ![2,3,4] 2 (mk234 0 0 0) = -3 := by decide
example : X ![2,3,4] 1 (mk234 0 1 0) = 0 := by decide
example : loss2 ![2,3,4] (mk234 1 1 2) (mk234 0 0 0) = 0 := by decide
-- the vertex set has the expected size
example : Fintype.card (∀ i, Fin (![2, 3, 4] i)) = 24 := by
  simp [Fintype.card_pi, Fin.prod_univ_succ]

/-! ## 3. `exact_formula` specialised -/

theorem audit_box234 : IsGreatest (lengths ![2, 3, 4]) 101 := by
  have h := exact_formula ![2, 3, 4] (by norm_num) (by decide)
  have hS : S ![2, 3, 4] = 104 := by decide
  have hc : excess ![2, 3, 4] = 3 := by decide
  rw [hS, hc] at h
  norm_num at h
  exact h

#print axioms audit_box234

/-- the unfolded statement: 101 is the largest length of an ordering `p 0, …, p m` of the 24 vertices -/
theorem audit_box234_unfolded :
    (∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (![2, 3, 4] i)), Function.Bijective p ∧
        (101 : ℤ) = ∑ t : Fin m, dist1 ![2, 3, 4] (p t.castSucc) (p t.succ)) ∧
    ∀ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (![2, 3, 4] i)), Function.Bijective p →
        ∑ t : Fin m, dist1 ![2, 3, 4] (p t.castSucc) (p t.succ) ≤ 101 := by
  refine ⟨audit_box234.1, fun m p hp => audit_box234.2 ⟨m, p, hp, rfl⟩⟩

/-- `m` is forced: a bijection `Fin (m + 1) → D` exists only for `m + 1 = |D|` -/
theorem audit_m_forced {r : ℕ} (n : Fin r → ℕ) (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i))
    (hp : Function.Bijective p) : m + 1 = ∏ i, n i := by
  have h := Fintype.card_of_bijective hp
  simpa using h

/-- so `lengths ![2,3,4]` is the set of `box234` in `Upper.lean`, where `m = 23` is fixed -/
theorem audit_lengths_234 : lengths ![2, 3, 4] =
    {L : ℤ | ∃ p : Fin 24 → ∀ i, Fin (![2, 3, 4] i), Function.Bijective p ∧
      L = ∑ t : Fin 23, dist1 ![2, 3, 4] (p t.castSucc) (p t.succ)} := by
  ext L
  constructor
  · rintro ⟨m, p, hp, rfl⟩
    have hm : m + 1 = 24 := by
      have := audit_m_forced _ m p hp
      simpa [Fin.prod_univ_succ] using this
    obtain rfl : m = 23 := by omega
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨23, p, hp, rfl⟩

theorem audit_box22 : IsGreatest (lengths ![2, 2]) 5 := by
  have h := exact_formula ![2, 2] (by norm_num) (by decide)
  have hS : S ![2, 2] = 8 := by decide
  have hc : excess ![2, 2] = 3 := by decide
  rw [hS, hc] at h
  norm_num at h
  exact h

theorem audit_box25 : IsGreatest (lengths ![2, 5]) 32 := by
  have h := exact_formula ![2, 5] (by norm_num) (by decide)
  have hS : S ![2, 5] = 34 := by decide
  have hc : excess ![2, 5] = 2 := by decide
  rw [hS, hc] at h
  norm_num at h
  exact h

theorem audit_path5 : IsGreatest (lengths ![5]) 11 := by
  have h := exact_formula ![5] (by norm_num) (by decide)
  have hS : S ![5] = 12 := by decide
  have hc : excess ![5] = 1 := by decide
  rw [hS, hc] at h
  norm_num at h
  exact h

/-! ## 4. The hypotheses are needed and the statement is not vacuous -/

/-- with the hypotheses the set of lengths is nonempty -/
theorem audit_nonempty {r : ℕ} (n : Fin r → ℕ) (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) :
    (lengths n).Nonempty := ⟨_, (exact_formula n hr hn).1⟩

/-- a box with a side of length `0` has no ordering at all -/
theorem audit_empty {r : ℕ} (n : Fin r → ℕ) (i : Fin r) (h : n i = 0) : lengths n = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨m, p, -, -⟩
  have x : Fin (n i) := p 0 i
  rw [h] at x
  exact x.elim0

/-- `r = 0` (a single vertex): the only length is `0`, but `S - excess = -1`;
so `hr` cannot be dropped -/
theorem audit_r0 : ¬ IsGreatest (lengths (fun i : Fin 0 => i.elim0))
    ((S (fun i : Fin 0 => i.elim0) : ℤ) - excess (fun i : Fin 0 => i.elim0)) := by
  intro h
  have h0 : (0 : ℤ) ∈ lengths (fun i : Fin 0 => i.elim0) :=
    ⟨0, fun _ i => i.elim0, ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
      fun b => ⟨0, funext fun i => i.elim0⟩⟩, by simp⟩
  have h1 := h.2 h0
  simp [S, excess, E] at h1

/-- a side of length `1` (`D = [1]`, a single vertex): `S - excess = -1`, so `hn` cannot be dropped -/
theorem audit_side1 : ¬ IsGreatest (lengths ![1]) ((S ![1] : ℤ) - excess ![1]) := by
  intro h
  have h0 : (0 : ℤ) ∈ lengths ![1] :=
    ⟨0, fun _ i => ⟨0, by fin_cases i; decide⟩,
      ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun b => ⟨0, by
        funext i
        fin_cases i
        exact Subsingleton.elim (α := Fin 1) _ _⟩⟩, by simp⟩
  have h1 := h.2 h0
  have hS : S ![1] = 0 := by decide
  have hc : excess ![1] = 1 := by decide
  rw [hS, hc] at h1
  norm_num at h1

-- values for boxes excluded by the hypotheses (for the record)
#eval ((S ![2,1] : ℤ) - excess ![2,1], (S ![1,2,5] : ℤ) - excess ![1,2,5], (S ![1,5] : ℤ) - excess ![1,5])

/-! ## 5. The hypotheses of the three `optimal_iff_*` theorems are satisfiable, and both sides of the
equivalences are attained -/

/-- `optimal_iff_even` applied to the explicit path of `Upper.lean` in the box `2 × 3 × 4` -/
example :
    W ![2, 3, 4] (path234 0) = (E ![2, 3, 4]).card ∧
    W ![2, 3, 4] (path234 (Fin.last 23)) = (E ![2, 3, 4]).card ∧
    (∀ t : Fin 23, cls ![2, 3, 4] 0 (path234 t.castSucc) = cls ![2, 3, 4] 0 (path234 t.succ) →
        loss2 ![2, 3, 4] (path234 t.castSucc) (path234 t.succ) = 0) ∧
    (∀ t : Fin 23, cls ![2, 3, 4] 0 (path234 t.castSucc) ≠ cls ![2, 3, 4] 0 (path234 t.succ) →
        loss2 ![2, 3, 4] (path234 t.castSucc) (path234 t.succ) = 2) ∧
    (univ.filter fun t : Fin 23 =>
        cls ![2, 3, 4] 0 (path234 t.castSucc) ≠ cls ![2, 3, 4] 0 (path234 t.succ)).card
        = 2 ^ ((E ![2, 3, 4]).card - 1) - 1 := by
  have hS : S ![2, 3, 4] = 104 := by decide
  have hc : excess ![2, 3, 4] = 3 := by decide
  refine (optimal_iff_even ![2, 3, 4] (by decide) 0 (by decide) (by decide) 23 path234
    path234_bijective).mp ?_
  rw [path234_length, hS, hc]
  norm_num

/-- `optimal_iff_two_odd` in the box `2 × 3`: its hypotheses hold and its right-hand side is attained -/
example : ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (![2, 3] i)), Function.Bijective p ∧
    W ![2, 3] (p 0) + W ![2, 3] (p (Fin.last m)) = 4 ∧
    ∀ t : Fin m, loss2 ![2, 3] (p t.castSucc) (p t.succ) = 0 := by
  obtain ⟨m, p, hp, hL⟩ := exists_path_of_length ![2, 3] (by norm_num) (by decide)
  have hc : excess ![2, 3] = 2 := by decide
  rw [hc] at hL
  exact ⟨m, p, hp,
    (optimal_iff_two_odd ![2, 3] 0 1 (by decide) rfl (by decide) (by decide) m p hp).mp hL⟩

/-- `optimal_iff_odd` in the box `3 × 3` -/
example : ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (![3, 3] i)), Function.Bijective p ∧
    W ![3, 3] (p 0) + W ![3, 3] (p (Fin.last m)) = 2 ∧
    ∀ t : Fin m, loss2 ![3, 3] (p t.castSucc) (p t.succ) = 0 := by
  obtain ⟨m, p, hp, hL⟩ := exists_path_of_length ![3, 3] (by norm_num) (by decide)
  exact ⟨m, p, hp, (optimal_iff_odd ![3, 3] (by norm_num) (by decide) (by decide) m p hp).mp hL⟩
