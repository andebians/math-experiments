import GridHP.TwoOdd
import GridHP.Exists

/-!
# The maximum Manhattan length of a Hamiltonian path in a box: the exact formula

The box is `D = ∏ i, Fin (n i)` with `r ≥ 1` sides, all of length `n i ≥ 2`.  Let `k = (E n).card`
be the number of even sides.  The *excess cost* of the box is

* `c(D) = 1` if `k = 0` (all sides odd),
* `c(D) = 2` if `D` is a `2 × odd` box (`r = 2`, `k = 1`, some side equal to `2`),
* `c(D) = k + 2 ^ (k - 1) - 1` otherwise,

and the maximum length of a Hamiltonian path of `D` is `S(D) - c(D)`:

* `exact_formula`: `IsGreatest (lengths n) (S n - excess n)`;
* `exists_path_of_length`, `length_le`: the two halves of `exact_formula` spelled out.

This file only assembles the result.  The upper bound is `length_le_of_odd`, `length_le_two_odd`
and `length_le_of_even`; the lower bound is the construction `LM.exists_path` in the list model,
which is transported back to the box here (auxiliary statements: namespace `GridHP.Main`).
-/

open Finset

namespace GridHP

variable {r : ℕ} (n : Fin r → ℕ)

/-- the excess cost `c(D)` -/
def excess : ℤ :=
  if (E n).card = 0 then 1
  else if r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2 then 2
  else ((E n).card : ℤ) + 2 ^ ((E n).card - 1) - 1

/-- the set of lengths of Hamiltonian paths of the box -/
def lengths : Set ℤ :=
  {L | ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)), Function.Bijective p ∧
        L = ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)}

/-! The auxiliary statements of the assembly live in the namespace `GridHP.Main`. -/

namespace Main

/-! ### The upper bound -/

/-- a Hamiltonian path `Fin (m + 1) → D` has `m + 1 = |D|` vertices -/
theorem card_eq_prod {m : ℕ} (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    m + 1 = ∏ i, n i := by
  have h := Fintype.card_of_bijective hp
  simp only [Fintype.card_fin, Fintype.card_pi] at h
  exact h

/-- a box with at least one side, all sides `≥ 2`, has at least two vertices -/
theorem two_le_prod (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) : 2 ≤ ∏ i, n i := by
  have h1 : n ⟨0, hr⟩ * ∏ j ∈ univ.erase (⟨0, hr⟩ : Fin r), n j = ∏ j, n j :=
    Finset.mul_prod_erase univ n (Finset.mem_univ _)
  have h2 : 0 < ∏ j ∈ univ.erase (⟨0, hr⟩ : Fin r), n j :=
    Finset.prod_pos fun j _ => by have := hn j; omega
  rw [← h1]
  exact le_trans (hn ⟨0, hr⟩) (Nat.le_mul_of_pos_right _ h2)

/-- **Upper bound**: no Hamiltonian path is longer than `S - c`. -/
theorem upper_bound (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) (m : ℕ)
    (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) ≤ (S n : ℤ) - excess n := by
  unfold excess
  by_cases hc0 : (E n).card = 0
  · -- all sides odd
    rw [if_pos hc0]
    have hE : E n = ∅ := Finset.card_eq_zero.mp hc0
    have hodd : ∀ i, Odd (n i) := by
      intro i
      rw [← Nat.not_even_iff_odd]
      intro hev
      have hi : i ∈ E n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev⟩
      rw [hE] at hi
      exact absurd hi (Finset.notMem_empty i)
    have hm : 1 ≤ m := by
      have h1 := card_eq_prod n p hp
      have h2 := two_le_prod n hr hn
      omega
    exact length_le_of_odd n hodd m hm p hp
  · rw [if_neg hc0]
    by_cases hex : r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2
    · -- the exceptional boxes `2 × odd`
      rw [if_pos hex]
      obtain ⟨hr2, hc1, a, ha⟩ := hex
      subst hr2
      obtain ⟨b, hba⟩ := exists_ne a
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc1
      have haE : a ∈ E n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rw [ha]; exact even_two⟩
      have hbE : b ∉ E n := by
        intro hbE
        rw [hi0, Finset.mem_singleton] at haE hbE
        exact hba (hbE.trans haE.symm)
      have hb : Odd (n b) := by
        rw [← Nat.not_even_iff_odd]
        exact fun hev => hbE (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hev⟩)
      have hb3 : 3 ≤ n b := by
        obtain ⟨c, hc⟩ := hb
        have := hn b
        omega
      exact length_le_two_odd n a b hba.symm ha hb hb3 m p hp
    · -- at least one even side, not exceptional
      rw [if_neg hex]
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc0)
      have h := length_le_of_even n hn i0 (Finset.mem_filter.mp hi0).2 m p hp
      linarith

/-! ### The bridge to the list model -/

/-- the vertex `v` in the list model: its doubled centred coordinates, in the order `is` -/
def toV (is : List (Fin r)) (v : ∀ i, Fin (n i)) : LM.V := is.map fun i => X n i v

theorem toV_mem_verts (is : List (Fin r)) (v : ∀ i, Fin (n i)) :
    toV n is v ∈ LM.verts (is.map n) := by
  induction is with
  | nil => exact LM.mem_verts_nil.mpr rfl
  | cons i is ih =>
    exact LM.mem_verts_cons.mpr
      ⟨X n i v, LM.mem_coords.mpr ⟨(v i : ℕ), (v i).isLt, rfl⟩, toV n is v, ih, rfl⟩

theorem dd_map (is : List (Fin r)) (f g : Fin r → ℤ) :
    LM.dd (is.map f) (is.map g) = (is.map fun i => |f i - g i|).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, LM.dd_cons, List.sum_cons, ih]

theorem wt_map (is : List (Fin r)) (f : Fin r → ℤ) :
    LM.wt (is.map f) = (is.map fun i => |f i|).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, LM.wt_cons, List.sum_cons, ih]

/-! From now on `is` lists every index exactly once. -/

theorem toFinset_eq_univ (is : List (Fin r)) (hall : ∀ i, i ∈ is) : is.toFinset = univ :=
  Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (hall i)

theorem sum_map_eq (is : List (Fin r)) (hnd : is.Nodup) (hall : ∀ i, i ∈ is) (h : Fin r → ℤ) :
    (is.map h).sum = ∑ i, h i := by
  rw [← List.sum_toFinset h hnd, toFinset_eq_univ is hall]

theorem prod_map_eq (is : List (Fin r)) (hnd : is.Nodup) (hall : ∀ i, i ∈ is) (h : Fin r → ℕ) :
    (is.map h).prod = ∏ i, h i := by
  rw [← List.prod_toFinset h hnd, toFinset_eq_univ is hall]

/-- `dd` is twice the Manhattan distance -/
theorem dd_toV (is : List (Fin r)) (hnd : is.Nodup) (hall : ∀ i, i ∈ is)
    (u v : ∀ i, Fin (n i)) : LM.dd (toV n is u) (toV n is v) = 2 * dist1 n u v := by
  rw [two_mul_dist1, toV, toV, dd_map, sum_map_eq is hnd hall]

/-- `wt` is the weight `W` -/
theorem wt_toV (is : List (Fin r)) (hnd : is.Nodup) (hall : ∀ i, i ∈ is)
    (v : ∀ i, Fin (n i)) : LM.wt (toV n is v) = W n v := by
  rw [toV, wt_map, sum_map_eq is hnd hall, W]

theorem toV_injective (is : List (Fin r)) (hall : ∀ i, i ∈ is) :
    Function.Injective (toV n is) := by
  intro u v h
  exact eq_of_X_eq n u v fun i => List.map_inj_left.mp h i (hall i)

/-- every vertex of the list model comes from a vertex of the box (by counting) -/
theorem exists_of_mem_verts (is : List (Fin r)) (hnd : is.Nodup) (hall : ∀ i, i ∈ is)
    {w : LM.V} (hw : w ∈ LM.verts (is.map n)) : ∃ v : ∀ i, Fin (n i), toV n is v = w := by
  have hsub : univ.image (toV n is) ⊆ (LM.verts (is.map n)).toFinset := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (toV_mem_verts n is v)
  have hcard : (LM.verts (is.map n)).toFinset.card ≤ (univ.image (toV n is)).card := by
    rw [Finset.card_image_of_injective _ (toV_injective n is hall), Finset.card_univ,
      Fintype.card_pi]
    calc (LM.verts (is.map n)).toFinset.card
        ≤ (LM.verts (is.map n)).length := List.toFinset_card_le _
      _ = (is.map n).prod := LM.length_verts _
      _ = ∏ i, n i := prod_map_eq is hnd hall n
      _ = ∏ i, Fintype.card (Fin (n i)) := by simp only [Fintype.card_fin]
  have hw' : w ∈ univ.image (toV n is) := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    exact List.mem_toFinset.mpr hw
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hw'
  exact ⟨v, hv⟩

/-! ### Lists and `Fin`-indexed sums -/

theorem sum_dd_get (a : LM.V) (l : List LM.V) :
    ∑ t : Fin l.length, LM.dd ((a :: l).get t.castSucc) ((a :: l).get t.succ)
      = LM.plen (a :: l) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [LM.plen_cons_cons, ← ih b]
    change ∑ t : Fin (l.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    rfl

theorem sum_map_get {α : Type*} (f : α → ℤ) (l : List α) :
    (l.map f).sum = ∑ t : Fin l.length, f (l.get t) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change _ = ∑ t : Fin (l.length + 1), _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ih]
    rfl

/-! ### From a path of the list model to a path of the box -/

/-- A list of all vertices of the list model, without repetition, of doubled length
`2 ∑ wt - 2 c`, yields a Hamiltonian path of the box of length `S - c`. -/
theorem exists_path_of_list (is : List (Fin r)) (hnd : is.Nodup) (hall : ∀ i, i ∈ is)
    (hn : ∀ i, 0 < n i) (c : ℤ) (l : List LM.V) (hl : l.Nodup)
    (hmem : ∀ w ∈ l, w ∈ LM.verts (is.map n))
    (hlen : l.length = (LM.verts (is.map n)).length)
    (hpl : LM.plen l = 2 * (l.map LM.wt).sum - 2 * c) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)), Function.Bijective p ∧
      ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - c := by
  have hlen' : l.length = ∏ i, n i := by
    rw [hlen, LM.length_verts, prod_map_eq is hnd hall]
  have hpos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  cases l with
  | nil =>
    rw [List.length_nil] at hlen'
    omega
  | cons a l' =>
    -- the `t`-th vertex of the path is a preimage of the `t`-th entry of the list
    have hex : ∀ t : Fin (l'.length + 1), ∃ v : ∀ i, Fin (n i), toV n is v = (a :: l').get t :=
      fun t => exists_of_mem_verts n is hnd hall (hmem _ (List.get_mem _ _))
    choose p hp using hex
    have hinj : Function.Injective p := by
      intro s t hst
      have h : (a :: l').get s = (a :: l').get t := by rw [← hp s, ← hp t, hst]
      exact (List.Nodup.get_inj_iff hl).mp h
    have hbij : Function.Bijective p := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj, ?_⟩
      simp only [Fintype.card_fin, Fintype.card_pi]
      exact hlen'
    refine ⟨l'.length, p, hbij, ?_⟩
    have h1 : 2 * ∑ t : Fin l'.length, dist1 n (p t.castSucc) (p t.succ)
        = LM.plen (a :: l') := by
      rw [← sum_dd_get, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hp, ← hp, dd_toV n is hnd hall]
    have h2 : ((a :: l').map LM.wt).sum = (S n : ℤ) := by
      rw [sum_map_get, ← sum_W n hn, ← hbij.sum_comp (W n)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hp, wt_toV n is hnd hall]
    rw [h2] at hpl
    linarith

/-! ### The even and the odd sides -/

/-- all indices, those of the even sides first -/
noncomputable def idx : List (Fin r) := (E n).toList ++ (univ \ E n).toList

/-- the even sides -/
noncomputable def es : List ℕ := (E n).toList.map n

/-- the odd sides -/
noncomputable def os : List ℕ := (univ \ E n).toList.map n

theorem map_idx : (idx n).map n = es n ++ os n := by
  simp only [idx, es, os, List.map_append]

theorem idx_nodup : (idx n).Nodup := by
  refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) ?_
  intro i h1 h2
  rw [Finset.mem_toList] at h1 h2
  exact (Finset.mem_sdiff.mp h2).2 h1

theorem mem_idx (i : Fin r) : i ∈ idx n := by
  by_cases hi : i ∈ E n
  · exact List.mem_append_left _ (Finset.mem_toList.mpr hi)
  · exact List.mem_append_right _
      (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩))

theorem es_spec (hn : ∀ i, 2 ≤ n i) : ∀ k ∈ es n, Even k ∧ 2 ≤ k := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2, hn i⟩

theorem os_spec (hn : ∀ i, 2 ≤ n i) : ∀ k ∈ os n, Odd k ∧ 3 ≤ k := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have hiE : i ∉ E n := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2
  have hodd : Odd (n i) := by
    rw [← Nat.not_even_iff_odd]
    exact fun hev => hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev⟩)
  refine ⟨hodd, ?_⟩
  obtain ⟨c, hc⟩ := hodd
  have := hn i
  omega

theorem es_append_os_ne_nil (hr : 0 < r) : es n ++ os n ≠ [] := by
  rw [← map_idx]
  exact List.ne_nil_of_mem (List.mem_map_of_mem (mem_idx n ⟨0, hr⟩))

theorem length_es : (es n).length = (E n).card := by
  rw [es, List.length_map, Finset.length_toList]

theorem length_os : (os n).length + (E n).card = r := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (E n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [os, List.length_map, Finset.length_toList]
  exact h

/-- the cost in the list model is the excess of the box -/
theorem cost_eq : LM.cost (es n) (os n) = excess n := by
  have h1 : es n = [] ↔ (E n).card = 0 := by
    rw [← List.length_eq_zero_iff, length_es]
  have h2 : (es n = [2] ∧ (os n).length = 1) ↔ (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2) := by
    have hlo := length_os n
    constructor
    · rintro ⟨he, ho⟩
      have hc1 : (E n).card = 1 := by rw [← length_es, he]; rfl
      refine ⟨by omega, hc1, ?_⟩
      have h2 : 2 ∈ es n := by rw [he]; exact List.mem_singleton_self 2
      obtain ⟨i, -, hi⟩ := List.mem_map.mp h2
      exact ⟨i, hi⟩
    · rintro ⟨hr2, hc1, i, hi⟩
      refine ⟨?_, by omega⟩
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc1
      have hiE : i ∈ E n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; exact even_two⟩
      rw [hi0, Finset.mem_singleton] at hiE
      rw [es, hi0, Finset.toList_singleton, List.map_singleton, ← hiE, hi]
  unfold LM.cost excess
  by_cases hc0 : (E n).card = 0
  · rw [if_pos (h1.mpr hc0), if_pos hc0]
  · by_cases hex : r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2
    · rw [if_neg (mt h1.mp hc0), if_pos (h2.mpr hex), if_neg hc0, if_pos hex]
    · rw [if_neg (mt h1.mp hc0), if_neg (mt h2.mp hex), if_neg hc0, if_neg hex, length_es]

/-- **Lower bound**: there is a Hamiltonian path of length `S - c`. -/
theorem lower_bound (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)), Function.Bijective p ∧
      ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n := by
  obtain ⟨l, hl, hmem, hlen, hpl⟩ :=
    LM.exists_path (es n) (os n) (es_spec n hn) (os_spec n hn) (es_append_os_ne_nil n hr)
  rw [← map_idx] at hmem hlen
  rw [cost_eq] at hpl
  exact exists_path_of_list n (idx n) (idx_nodup n) (mem_idx n)
    (fun i => by have := hn i; omega) (excess n) l hl hmem hlen hpl

end Main

/-! ### The main theorem -/

/-- **Main theorem.** -/
theorem exact_formula (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) :
    IsGreatest (lengths n) ((S n : ℤ) - excess n) := by
  constructor
  · obtain ⟨m, p, hp, hL⟩ := Main.lower_bound n hr hn
    exact ⟨m, p, hp, hL.symm⟩
  · rintro L ⟨m, p, hp, rfl⟩
    exact Main.upper_bound n hr hn m p hp

/-- there is a Hamiltonian path of length `S - c` -/
theorem exists_path_of_length (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)), Function.Bijective p ∧
      ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n := by
  obtain ⟨m, p, hp, hL⟩ := (exact_formula n hr hn).1
  exact ⟨m, p, hp, hL.symm⟩

/-- no Hamiltonian path is longer than `S - c` -/
theorem length_le (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) (m : ℕ)
    (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) ≤ (S n : ℤ) - excess n :=
  (exact_formula n hr hn).2 ⟨m, p, hp, rfl⟩

end GridHP

#print axioms GridHP.exact_formula
