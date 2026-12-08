import Mathlib

/-!
# An infinite family of volumes with exactly two integral boxes of minimal surface:
the combinatorial core (Lemma 4.2 and Proposition 4.3 of the paper), checked by the Lean kernel.

Nine linear forms `L_j(s,u) = m_j * s + b_j * u` (`forms` below) are arranged in a 3 × 3 matrix
(row-major).  For every distribution `as : Fin 3` of the nine values over the three sides of a box,

  `Fval s u as = Σ_k ∏_{j : as j ≠ k} L_j(s,u)`

is the half-surface `ab + ac + bc` of the box whose sides are the products of the values assigned
to them.  `minimality` states that on the sector `1 ≤ s`, `-4.94 s ≤ u ≤ 0.96 s` the rows
distribution (and the columns distribution, which ties with it identically) is strictly better
than every other distribution.

Proof idea: put `A = 100 u + 494 s ≥ 0`, `B = 96 s - 100 u ≥ 0`.  Then `59000 * L_j = P_j A + Q_j B`
with positive integers `P_j, Q_j`, every product of forms becomes a homogeneous polynomial in
`A, B` with positive coefficients, and for every distribution other than rows/columns the
polynomial `F(distribution) - F(rows)` (suitably homogenised when the three sides do not all get
three values) has only positive coefficients.  The coefficient comparison is a finite computation
(`chk_all`, by `decide +kernel`).
-/

namespace BoxFamily

/-! ### Homogeneous polynomials in two variables as coefficient lists -/

/-- `[c₀, …, c_d] ↦ Σ c_k A^k B^(d-k)`. -/
def evalH : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: p, A, B => c * B ^ p.length + A * evalH p A B

/-- Multiplication by the linear form `P * A + Q * B` (with a carry). -/
def mulLinAux (P Q : ℤ) : ℤ → List ℤ → List ℤ
  | carry, [] => [carry]
  | carry, c :: l => (Q * c + carry) :: mulLinAux P Q (P * c) l

/-- Multiplication by the linear form `P * A + Q * B`. -/
def mulLin (P Q : ℤ) (l : List ℤ) : List ℤ := mulLinAux P Q 0 l

theorem length_mulLinAux (P Q : ℤ) (l : List ℤ) (carry : ℤ) :
    (mulLinAux P Q carry l).length = l.length + 1 := by
  induction l generalizing carry with
  | nil => rfl
  | cons c l ih => simp [mulLinAux, ih]

theorem length_mulLin (P Q : ℤ) (l : List ℤ) : (mulLin P Q l).length = l.length + 1 :=
  length_mulLinAux P Q l 0

theorem evalH_mulLinAux (P Q A B : ℤ) (l : List ℤ) (carry : ℤ) :
    evalH (mulLinAux P Q carry l) A B
      = carry * B ^ l.length + (P * A + Q * B) * evalH l A B := by
  induction l generalizing carry with
  | nil => simp [mulLinAux, evalH]
  | cons c l ih =>
    simp only [mulLinAux, evalH, ih, length_mulLinAux, List.length_cons]
    ring

theorem evalH_mulLin (P Q A B : ℤ) (l : List ℤ) :
    evalH (mulLin P Q l) A B = (P * A + Q * B) * evalH l A B := by
  simp [mulLin, evalH_mulLinAux]

/-- Coefficientwise sum (used only for lists of equal length). -/
def addL : List ℤ → List ℤ → List ℤ
  | a :: l, b :: m => (a + b) :: addL l m
  | _, _ => []

theorem length_addL : ∀ (l m : List ℤ), l.length = m.length → (addL l m).length = m.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
    have h' : l.length = m.length := by simpa using h
    simp [addL, length_addL l m h']

theorem evalH_addL : ∀ (l m : List ℤ) (A B : ℤ), l.length = m.length →
    evalH (addL l m) A B = evalH l A B + evalH m A B
  | [], [], _, _, _ => by simp [addL, evalH]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: m, A, B, h => by
    have h' : l.length = m.length := by simpa using h
    simp only [addL, evalH, evalH_addL l m A B h', length_addL l m h', h']
    ring

/-- Coefficientwise strict comparison of two lists of the same length. -/
def ltL : List ℤ → List ℤ → Bool
  | [], [] => true
  | a :: l, b :: m => decide (a < b) && ltL l m
  | _, _ => false

theorem ltL_length : ∀ (l m : List ℤ), ltL l m = true → l.length = m.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ltL] at h
  | _ :: _, [], h => by simp [ltL] at h
  | a :: l, b :: m, h => by
    simp only [ltL, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [ltL_length l m h.2]

theorem evalH_le_of_ltL : ∀ (l m : List ℤ) (A B : ℤ), ltL l m = true → 0 ≤ A → 0 ≤ B →
    evalH l A B ≤ evalH m A B
  | [], [], _, _, _, _, _ => le_refl _
  | [], _ :: _, _, _, h, _, _ => by simp [ltL] at h
  | _ :: _, [], _, _, h, _, _ => by simp [ltL] at h
  | a :: l, b :: m, A, B, h, hA, hB => by
    simp only [ltL, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlen := ltL_length l m h.2
    have ih := evalH_le_of_ltL l m A B h.2 hA hB
    simp only [evalH, hlen]
    have hBp : 0 ≤ B ^ m.length := pow_nonneg hB _
    have h1 : a * B ^ m.length ≤ b * B ^ m.length :=
      mul_le_mul_of_nonneg_right (le_of_lt h.1) hBp
    have h2 : A * evalH l A B ≤ A * evalH m A B := mul_le_mul_of_nonneg_left ih hA
    linarith

/-- Positive coefficients give a positive value on the closed quadrant minus the origin. -/
theorem evalH_lt_of_ltL : ∀ (l m : List ℤ) (A B : ℤ), ltL l m = true → l ≠ [] →
    0 ≤ A → 0 ≤ B → 0 < A + B → evalH l A B < evalH m A B
  | [], _, _, _, _, hne, _, _, _ => absurd rfl hne
  | _ :: _, [], _, _, h, _, _, _, _ => by simp [ltL] at h
  | a :: l, b :: m, A, B, h, _, hA, hB, hAB => by
    simp only [ltL, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlen := ltL_length l m h.2
    simp only [evalH, hlen]
    have hBp : 0 ≤ B ^ m.length := pow_nonneg hB _
    have h1 : a * B ^ m.length ≤ b * B ^ m.length :=
      mul_le_mul_of_nonneg_right (le_of_lt h.1) hBp
    have h2 : A * evalH l A B ≤ A * evalH m A B :=
      mul_le_mul_of_nonneg_left (evalH_le_of_ltL l m A B h.2 hA hB) hA
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : 0 < B := by omega
      have h3 : a * B ^ m.length < b * B ^ m.length :=
        mul_lt_mul_of_pos_right h.1 (pow_pos hB0 _)
      linarith
    · by_cases hl : l = []
      · subst hl
        have hm : m = [] := by
          cases m with
          | nil => rfl
          | cons c m => simp [ltL] at h
        subst hm
        simp only [evalH, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
        exact h.1
      · have ih := evalH_lt_of_ltL l m A B h.2 hl hA hB hAB
        have h3 : A * evalH l A B < A * evalH m A B := mul_lt_mul_of_pos_left ih hApos
        linarith

/-! ### The nine forms and the distributions -/

/-- The nine forms `(m_j, b_j)`, `L_j(s,u) = m_j * s + b_j * u`, as a 3 × 3 matrix in row-major order. -/
def forms : List (ℤ × ℤ) :=
  [(1367, 59), (277, 1), (87, -1), (107, -1), (1877, 65), (193, 1), (238, 1), (61, -1), (2273, 71)]

/-- `∏_{j : as j ≠ k} L_j(s,u)`: the product of the two sides other than side `k`. -/
def termVal (k : Fin 3) (s u : ℤ) : List (Fin 3) → List (ℤ × ℤ) → ℤ
  | a :: as, mb :: t =>
      if a = k then termVal k s u as t else (mb.1 * s + mb.2 * u) * termVal k s u as t
  | _, _ => 1

/-- Half-surface `ab + ac + bc` of the box defined by the distribution `as`. -/
def Fval (s u : ℤ) (as : List (Fin 3)) : ℤ :=
  termVal 0 s u as forms + termVal 1 s u as forms + termVal 2 s u as forms

/-- The polynomial in `A = 100u + 494s`, `B = 96s - 100u` of `∏_{j : as j ≠ k} (59000 * L_j)`. -/
def term (k : Fin 3) : List (Fin 3) → List (ℤ × ℤ) → List ℤ
  | a :: as, mb :: t =>
      if a = k then term k as t
      else mulLin (100 * mb.1 + 96 * mb.2) (100 * mb.1 - 494 * mb.2) (term k as t)
  | _, _ => [1]

/-- Number of values not on side `k`. -/
def deg (k : Fin 3) : List (Fin 3) → List (ℤ × ℤ) → ℕ
  | a :: as, _ :: t => if a = k then deg k as t else deg k as t + 1
  | _, _ => 0

theorem length_term (k : Fin 3) : ∀ (as : List (Fin 3)) (t : List (ℤ × ℤ)),
    (term k as t).length = deg k as t + 1
  | [], _ => by simp [term, deg]
  | _ :: _, [] => by simp [term, deg]
  | a :: as, mb :: t => by
    by_cases h : a = k
    · simp [term, deg, h, length_term k as t]
    · simp [term, deg, h, length_mulLin, length_term k as t]

theorem evalH_term (k : Fin 3) (s u : ℤ) : ∀ (as : List (Fin 3)) (t : List (ℤ × ℤ)),
    evalH (term k as t) (100 * u + 494 * s) (96 * s - 100 * u)
      = 59000 ^ deg k as t * termVal k s u as t
  | [], _ => by simp [term, deg, termVal, evalH]
  | _ :: _, [] => by simp [term, deg, termVal, evalH]
  | a :: as, mb :: t => by
    by_cases h : a = k
    · simp [term, deg, termVal, h, evalH_term k s u as t]
    · simp only [term, deg, termVal, h, if_false, evalH_mulLin, evalH_term k s u as t]
      ring

/-- All forms in the list are positive on the closed sector (both Bernstein coefficients positive). -/
def PosForms (t : List (ℤ × ℤ)) : Prop :=
  ∀ mb ∈ t, 0 < 100 * mb.1 + 96 * mb.2 ∧ 0 < 100 * mb.1 - 494 * mb.2

theorem lin_pos {m b s u : ℤ} (hP : 0 < 100 * m + 96 * b) (hQ : 0 < 100 * m - 494 * b)
    (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s) : 0 < m * s + b * u := by
  have hA : 0 ≤ 100 * u + 494 * s := by linarith
  have hB : 0 ≤ 96 * s - 100 * u := by linarith
  have key : 59000 * (m * s + b * u)
      = (100 * m + 96 * b) * (100 * u + 494 * s) + (100 * m - 494 * b) * (96 * s - 100 * u) := by
    ring
  have h3 : 0 ≤ (100 * m + 96 * b) * (100 * u + 494 * s) := mul_nonneg (le_of_lt hP) hA
  have h4 : 0 ≤ (100 * m - 494 * b) * (96 * s - 100 * u) := mul_nonneg (le_of_lt hQ) hB
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hBpos : 0 < 96 * s - 100 * u := by linarith
    have h5 : 0 < (100 * m - 494 * b) * (96 * s - 100 * u) := mul_pos hQ hBpos
    linarith
  · have h5 : 0 < (100 * m + 96 * b) * (100 * u + 494 * s) := mul_pos hP hApos
    linarith

theorem termVal_pos (k : Fin 3) {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u)
    (h2 : 100 * u ≤ 96 * s) : ∀ (as : List (Fin 3)) (t : List (ℤ × ℤ)), PosForms t →
    0 < termVal k s u as t
  | [], _, _ => by simp [termVal]
  | _ :: _, [], _ => by simp [termVal]
  | a :: as, mb :: t, hpos => by
    have hpos' : PosForms t := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ih := termVal_pos k hs h1 h2 as t hpos'
    by_cases h : a = k
    · simpa [termVal, h] using ih
    · have hmb := hpos mb (List.mem_cons_self ..)
      have hl := lin_pos hmb.1 hmb.2 hs h1 h2
      simpa [termVal, h] using mul_pos hl ih

theorem posForms_forms : PosForms forms := by
  unfold PosForms forms
  decide

/-! ### The checker -/

/-- The rows distribution. -/
def rowsA : List (Fin 3) := [0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- The twelve distributions giving the rows box or the columns box. -/
def special : List (List (Fin 3)) :=
  [[0, 0, 0, 1, 1, 1, 2, 2, 2], [0, 0, 0, 2, 2, 2, 1, 1, 1], [1, 1, 1, 0, 0, 0, 2, 2, 2],
   [1, 1, 1, 2, 2, 2, 0, 0, 0], [2, 2, 2, 0, 0, 0, 1, 1, 1], [2, 2, 2, 1, 1, 1, 0, 0, 0],
   [0, 1, 2, 0, 1, 2, 0, 1, 2], [0, 2, 1, 0, 2, 1, 0, 2, 1], [1, 0, 2, 1, 0, 2, 1, 0, 2],
   [1, 2, 0, 1, 2, 0, 1, 2, 0], [2, 0, 1, 2, 0, 1, 2, 0, 1], [2, 1, 0, 2, 1, 0, 2, 1, 0]]

/-- Polynomial of `59000^6 * F` for a distribution with three values on every side. -/
def Fpoly (as : List (Fin 3)) : List ℤ :=
  addL (addL (term 0 as forms) (term 1 as forms)) (term 2 as forms)

/-- Polynomial of `59000^6 * F(rows)`. -/
def Rpoly : List ℤ := Fpoly rowsA

/-- `(100 A + 100 B)^j * Rpoly`. -/
def Rhom (j : ℕ) : List ℤ := (mulLin 100 100)^[j] Rpoly

/-- Side `k` carries at most two values: the product of the other two sides alone beats `F(rows)`. -/
def chkSmall (k : Fin 3) (as : List (Fin 3)) : Bool :=
  ltL (Rhom (deg k as forms - 6)) (term k as forms)

/-- Three values on every side: compare all coefficients of `F - F(rows)`. -/
def chkBalanced (as : List (Fin 3)) : Bool :=
  decide (as ∈ special) ||
    (decide (deg 0 as forms = 6) && decide (deg 1 as forms = 6) && decide (deg 2 as forms = 6)
      && ltL Rpoly (Fpoly as))

/-- The complete check for one distribution. -/
def chk (as : List (Fin 3)) : Bool :=
  if 7 ≤ deg 0 as forms then chkSmall 0 as
  else if 7 ≤ deg 1 as forms then chkSmall 1 as
  else if 7 ≤ deg 2 as forms then chkSmall 2 as
  else chkBalanced as

/-- The finite computation: all `3^9 = 19683` distributions pass the coefficient check. -/
theorem chk_all : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 3,
    chk [a0, a1, a2, a3, a4, a5, a6, a7, a8] = true := by
  decide +kernel

/-! ### Soundness of the checker -/

theorem deg_rows : deg 0 rowsA forms = 6 ∧ deg 1 rowsA forms = 6 ∧ deg 2 rowsA forms = 6 := by
  decide

theorem evalH_Fpoly (s u : ℤ) (as : List (Fin 3)) (h0 : deg 0 as forms = 6)
    (h1 : deg 1 as forms = 6) (h2 : deg 2 as forms = 6) :
    evalH (Fpoly as) (100 * u + 494 * s) (96 * s - 100 * u) = 59000 ^ 6 * Fval s u as := by
  have l0 := length_term 0 as forms
  have l1 := length_term 1 as forms
  have l2 := length_term 2 as forms
  have e01 : (term 0 as forms).length = (term 1 as forms).length := by rw [l0, l1, h0, h1]
  have e12 : (addL (term 0 as forms) (term 1 as forms)).length = (term 2 as forms).length := by
    rw [length_addL _ _ e01, l1, l2, h1, h2]
  unfold Fpoly Fval
  rw [evalH_addL _ _ _ _ e12, evalH_addL _ _ _ _ e01, evalH_term, evalH_term, evalH_term,
    h0, h1, h2]
  ring

theorem evalH_Rpoly (s u : ℤ) :
    evalH Rpoly (100 * u + 494 * s) (96 * s - 100 * u) = 59000 ^ 6 * Fval s u rowsA :=
  evalH_Fpoly s u rowsA deg_rows.1 deg_rows.2.1 deg_rows.2.2

theorem evalH_Rhom (A B : ℤ) (j : ℕ) :
    evalH (Rhom j) A B = (100 * A + 100 * B) ^ j * evalH Rpoly A B := by
  induction j with
  | zero => simp [Rhom]
  | succ j ih =>
    unfold Rhom at ih ⊢
    rw [Function.iterate_succ_apply', evalH_mulLin, ih]
    ring

theorem Fval_rows_pos {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    (as : List (Fin 3)) : 0 < Fval s u as := by
  have p0 := termVal_pos 0 hs h1 h2 as forms posForms_forms
  have p1 := termVal_pos 1 hs h1 h2 as forms posForms_forms
  have p2 := termVal_pos 2 hs h1 h2 as forms posForms_forms
  unfold Fval
  linarith

/-- If side `k` carries at most two values, the product of the other two sides exceeds `F(rows)`. -/
theorem sound_small (k : Fin 3) {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u)
    (h2 : 100 * u ≤ 96 * s) (as : List (Fin 3)) (hdeg : 7 ≤ deg k as forms)
    (h : chkSmall k as = true) : Fval s u rowsA < termVal k s u as forms := by
  have hA0 : 0 ≤ 100 * u + 494 * s := by linarith
  have hB0 : 0 ≤ 96 * s - 100 * u := by linarith
  have hAB : 0 < (100 * u + 494 * s) + (96 * s - 100 * u) := by linarith
  unfold chkSmall at h
  have hne : Rhom (deg k as forms - 6) ≠ [] := by
    intro h0
    have hl := ltL_length _ _ h
    rw [h0, length_term] at hl
    simp at hl
  have key := evalH_lt_of_ltL _ _ _ _ h hne hA0 hB0 hAB
  rw [evalH_Rhom, evalH_Rpoly, evalH_term] at key
  obtain ⟨j, hj⟩ : ∃ j, deg k as forms = j + 6 := ⟨deg k as forms - 6, by omega⟩
  rw [hj] at key
  simp only [Nat.add_sub_cancel] at key
  have hR := Fval_rows_pos hs h1 h2 rowsA
  have hbase : (59000 : ℤ) ≤ 100 * (100 * u + 494 * s) + 100 * (96 * s - 100 * u) := by linarith
  have hpow : (59000 : ℤ) ^ j ≤ (100 * (100 * u + 494 * s) + 100 * (96 * s - 100 * u)) ^ j :=
    pow_le_pow_left₀ (by norm_num) hbase j
  have hR6 : (0 : ℤ) ≤ 59000 ^ 6 * Fval s u rowsA := by positivity
  have h3 : (59000 : ℤ) ^ j * (59000 ^ 6 * Fval s u rowsA)
      < 59000 ^ (j + 6) * termVal k s u as forms :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hR6) key
  have hc : (0 : ℤ) < 59000 ^ (j + 6) := by positivity
  have h4 : (59000 : ℤ) ^ (j + 6) * Fval s u rowsA < 59000 ^ (j + 6) * termVal k s u as forms := by
    rw [pow_add]
    rw [pow_add] at h3
    linarith
  exact lt_of_mul_lt_mul_left h4 (le_of_lt hc)

/-- A distribution that passes the check is rows/columns or strictly worse than rows. -/
theorem sound {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    (as : List (Fin 3)) (h : chk as = true) :
    as ∈ special ∨ Fval s u rowsA < Fval s u as := by
  have p0 := termVal_pos 0 hs h1 h2 as forms posForms_forms
  have p1 := termVal_pos 1 hs h1 h2 as forms posForms_forms
  have p2 := termVal_pos 2 hs h1 h2 as forms posForms_forms
  unfold chk at h
  split_ifs at h with c0 c1 c2
  · right
    have := sound_small 0 hs h1 h2 as c0 h
    unfold Fval at this ⊢
    linarith
  · right
    have := sound_small 1 hs h1 h2 as c1 h
    unfold Fval at this ⊢
    linarith
  · right
    have := sound_small 2 hs h1 h2 as c2 h
    unfold Fval at this ⊢
    linarith
  · unfold chkBalanced at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨⟨d0, d1⟩, d2⟩, hlt⟩
    · left; exact h
    · right
      have hA0 : 0 ≤ 100 * u + 494 * s := by linarith
      have hB0 : 0 ≤ 96 * s - 100 * u := by linarith
      have hAB : 0 < (100 * u + 494 * s) + (96 * s - 100 * u) := by linarith
      have hne : Rpoly ≠ [] := by
        intro h0
        have hl := ltL_length _ _ hlt
        have l2 := length_term 2 as forms
        have e01 : (term 0 as forms).length = (term 1 as forms).length := by
          rw [length_term, length_term, d0, d1]
        have e12 : (addL (term 0 as forms) (term 1 as forms)).length
            = (term 2 as forms).length := by
          rw [length_addL _ _ e01, length_term, length_term, d1, d2]
        rw [h0] at hl
        unfold Fpoly at hl
        rw [length_addL _ _ e12, l2, d2] at hl
        simp at hl
      have key := evalH_lt_of_ltL _ _ _ _ hlt hne hA0 hB0 hAB
      rw [evalH_Rpoly, evalH_Fpoly s u as d0 d1 d2] at key
      exact lt_of_mul_lt_mul_left key (by positivity)

/-- The check for a list of length nine. -/
theorem chk_of_length (as : List (Fin 3)) (h : as.length = 9) : chk as = true := by
  rcases as with _ | ⟨a0, as⟩
  · simp at h
  rcases as with _ | ⟨a1, as⟩
  · simp at h
  rcases as with _ | ⟨a2, as⟩
  · simp at h
  rcases as with _ | ⟨a3, as⟩
  · simp at h
  rcases as with _ | ⟨a4, as⟩
  · simp at h
  rcases as with _ | ⟨a5, as⟩
  · simp at h
  rcases as with _ | ⟨a6, as⟩
  · simp at h
  rcases as with _ | ⟨a7, as⟩
  · simp at h
  rcases as with _ | ⟨a8, as⟩
  · simp at h
  rcases as with _ | ⟨a9, as⟩
  · exact chk_all a0 a1 a2 a3 a4 a5 a6 a7 a8
  · simp only [List.length_cons] at h
    omega

/-- **Combinatorial core** (Lemma 4.2 and Proposition 4.3 of the paper).  On the sector
`1 ≤ s`, `-4.94 s ≤ u ≤ 0.96 s`, every distribution of the nine values over the three sides is
either one of the twelve labelled versions of rows/columns, or has strictly larger half-surface
than the rows box. -/
theorem minimality {s u : ℤ} (hs : 1 ≤ s) (h1 : -494 * s ≤ 100 * u) (h2 : 100 * u ≤ 96 * s)
    (as : List (Fin 3)) (hlen : as.length = 9) :
    as ∈ special ∨ Fval s u rowsA < Fval s u as :=
  sound hs h1 h2 as (chk_of_length as hlen)

/-- The twelve special distributions all have the half-surface of the rows box
(for the columns versions this is the identical tie). -/
theorem special_tie (s u : ℤ) (as : List (Fin 3)) (h : as ∈ special) :
    Fval s u as = Fval s u rowsA := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Fval, termVal, forms, rowsA] <;> ring

/-- Explicit form of the half-surface of the rows box. -/
theorem Fval_rowsA (s u : ℤ) :
    Fval s u rowsA
      = ((1367 * s + 59 * u) * (277 * s + u) * (87 * s - u))
          * ((107 * s - u) * (1877 * s + 65 * u) * (193 * s + u))
        + ((1367 * s + 59 * u) * (277 * s + u) * (87 * s - u))
          * ((238 * s + u) * (61 * s - u) * (2273 * s + 71 * u))
        + ((107 * s - u) * (1877 * s + 65 * u) * (193 * s + u))
          * ((238 * s + u) * (61 * s - u) * (2273 * s + 71 * u)) := by
  simp [Fval, termVal, forms, rowsA]
  ring

end BoxFamily
