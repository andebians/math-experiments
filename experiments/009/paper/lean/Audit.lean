import Main

/-! Statement audit for experiment 009 (manuscript, December 2026).

This file adds no new mathematics to the transfer.  It connects the
definitions used in `Bridge.all_lengths` with the conventional notions used
in the manuscript:

* `qnear_iff`: `QNear N x y` says exactly that the reduced fraction `x / y`
  has numerator and denominator of absolute value at most `N`.
* `qminimal_iff`: `QMinimal xs` is the usual nondegeneracy of a zero sum: no
  nonempty proper subfamily of positions has sum zero.
* `vertexList_all`, `vertexList_nodup`, `vertex_count`: the vertex type of
  `G_k` has exactly `N(k) = 2^⌊k/2⌋ + 2^⌊(k-1)/2⌋ - 1` elements.  (The list
  `nodes k` of `Decode.lean` names the common origin of the two arms twice;
  only membership in it is used there, so this is harmless.)
* `arcs_nodup`, `sparse_irrefl`, `sparse_asymm`, `arcs_complete`,
  `arcs_count`, `edge_formula`: `arcs k` lists every edge of a simple graph
  exactly once, with one fixed orientation, and there are `3(N(k)-1)/2` edges.
* `qunits_iff_admissible`: a `QUnits` is exactly an admissible set, that is,
  a set `U` of nonzero rationals with `-U = U` and `2U = U`.
* `supported_iff_smooth`, `sUnits_ok`: for a list `S` of primes,
  `Supported S` and `sUnits S h` are the group `U_S` of `S`-units of `ℚ`: the
  nonzero rationals whose reduced numerator and denominator are products of
  elements of `S`.
* `all_lengths_conventional`: `Bridge.all_lengths` restated with these
  conventional predicates unfolded.
* `main_transfer_conventional`: Theorem 1.2 of the manuscript for a set `U`
  given only by the four admissibility conditions, with realizations,
  heights of quotients and nondegeneracy written out.

The last part of the file prints the axioms of every declaration cited in
Table 1 of the manuscript.
-/

namespace Bridge

/-! ### Heights of quotients -/

theorem qnear_iff {N : Nat} {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) :
    QNear N x y ↔ (x / y).num.natAbs ≤ N ∧ (x / y).den ≤ N := by
  constructor
  · rintro ⟨a, b, ha, hb, ea, eb, e⟩
    have ha' : (a : Rat) ≠ 0 := cast_nz ha
    have q : x / y = (b : Rat) / (a : Rat) := by grind
    rw [q, ← Rat.divInt_eq_div, Rat.num_divInt, Rat.den_divInt, if_neg ha]
    constructor
    · refine Nat.le_trans (Int.natAbs_ediv_le_natAbs _ _) ?_
      rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero ha, Nat.one_mul]
      exact eb
    · exact Nat.le_trans (Nat.div_le_self _ _) ea
  · rintro ⟨hn, hd⟩
    let q := x / y
    have nz : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
    have eq : (q.den : Rat) * q = (q.num : Rat) := by
      have he := Rat.num_divInt_den q
      rw [Rat.divInt_eq_div] at he
      have m := Rat.div_mul_cancel (a := (q.num : Rat)) (cast_nz nz)
      rw [he, Rat.intCast_natCast] at m
      exact (Rat.mul_comm _ _).trans m
    have e : ((q.den : Int) : Rat) * x = (q.num : Rat) * y := by
      rw [Rat.intCast_natCast, ← eq, Rat.mul_assoc]
      unfold q
      rw [Rat.div_mul_cancel hy]
    have nb : q.num ≠ 0 := by
      intro z
      rw [z, Rat.intCast_zero, Rat.zero_mul, Rat.mul_comm] at e
      have r := Rat.mul_div_cancel (a := x) (cast_nz nz)
      rw [e, Rat.div_def, Rat.zero_mul] at r
      exact hx r.symm
    exact ⟨_, _, nz, nb, by simpa using hd, hn, e⟩

/-! ### Nondegenerate zero sums -/

theorem sublist_split {xs ys : List Rat} (h : ys.Sublist xs) :
    ∃ zs : List Rat, zs.Sublist xs ∧ ys.sum + zs.sum = xs.sum ∧
      ys.length + zs.length = xs.length := by
  induction h with
  | slnil => exact ⟨[], List.Sublist.slnil, Rat.add_zero 0, rfl⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨zs, sub, s, n⟩ := ih
    refine ⟨a :: zs, sub.cons₂ a, ?_, by simp; omega⟩
    simp only [List.sum_cons]
    rw [← s]
    grind
  | @cons₂ l₁ l₂ a _ ih =>
    obtain ⟨zs, sub, s, n⟩ := ih
    refine ⟨zs, sub.cons a, ?_, by simp; omega⟩
    simp only [List.sum_cons]
    rw [← s]
    grind

/-- `QMinimal` is the usual nondegeneracy: the total sum vanishes and no
    nonempty proper subfamily of positions has sum zero.  Sublists of `xs`
    are exactly the subfamilies of positions, so repeated values are kept. -/
theorem qminimal_iff (xs : List Rat) :
    QMinimal xs ↔ xs.sum = 0 ∧
      ∀ ys : List Rat, ys.Sublist xs → ys ≠ [] → ys.length < xs.length → ys.sum ≠ 0 := by
  constructor
  · rintro ⟨z, h⟩
    refine ⟨z, ?_⟩
    intro ys sub ne lt zero
    cases xs with
    | nil => exact ne (List.sublist_nil.mp sub)
    | cons x t =>
      cases sub with
      | cons _ s => exact ne (h ys s zero)
      | cons₂ _ s =>
        rename_i ys'
        obtain ⟨zs, zsub, zsum, zlen⟩ := sublist_split s
        have znil := h zs zsub (by
          simp only [List.sum_cons] at z zero
          grind)
        subst znil
        simp at zlen lt
        omega
  · rintro ⟨z, h⟩
    refine ⟨z, ?_⟩
    intro ys sub zero
    cases xs with
    | nil => exact List.sublist_nil.mp sub
    | cons x t =>
      apply Classical.byContradiction
      intro ne
      have hl := sub.length_le
      simp only [List.tail_cons] at hl
      exact h ys (sub.cons x) ne (by simp; omega) zero

/-! ### The vertex set of `G_k` -/

theorem nodup_map_inj {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b ne e => ne (inj a b e)) h

theorem masks_length (xs : List Int) : (masks xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [masks, ih, Nat.pow_succ]; omega

theorem masks_nodup (xs : List Int) : (masks xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons x xs ih =>
    rw [masks, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ e => congrArg (@Prod.snd Bool (Mask xs)) e) ih,
      nodup_map_inj (fun _ _ e => congrArg (@Prod.snd Bool (Mask xs)) e) ih, ?_⟩
    intro a ha b hb e
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    have := congrArg (@Prod.fst Bool (Mask xs)) e
    contradiction

def allFalse : (xs : List Int) → Mask xs → Bool
  | [], _ => true
  | _ :: xs, (b, t) => !b && allFalse xs t

theorem allFalse_iff (xs : List Int) (t : Mask xs) : allFalse xs t = true ↔ t = empty xs := by
  induction xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨b, t⟩ := t
    cases b
    · show allFalse xs t = true ↔ ((false, t) : Bool × Mask xs) = (false, empty xs)
      rw [ih]
      exact ⟨fun h => by rw [h], fun h => congrArg (@Prod.snd Bool (Mask xs)) h⟩
    · show false = true ↔ ((true, t) : Bool × Mask xs) = (false, empty xs)
      constructor
      · intro h
        cases h
      · intro h
        have := congrArg (@Prod.fst Bool (Mask xs)) h
        cases this

theorem filter_length (xs : List Int) :
    ((masks xs).filter (fun j => !allFalse xs j)).length = 2 ^ xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [masks, List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    have h1 : (List.filter ((fun j => !allFalse (x :: xs) j) ∘ fun i => ((false, i) : Mask (x :: xs)))
        (masks xs)) = (masks xs).filter (fun j => !allFalse xs j) := by
      congr 1
    have h2 : (List.filter ((fun j => !allFalse (x :: xs) j) ∘ fun i => ((true, i) : Mask (x :: xs)))
        (masks xs)) = masks xs := by
      apply List.filter_eq_self.mpr
      intro a _
      simp [allFalse]
    rw [h1, h2, ih, masks_length]
    have : 0 < 2 ^ xs.length := Nat.pow_pos (by decide)
    simp only [List.length_cons, Nat.pow_succ]
    omega

/-- A duplicate-free list of all vertices of `G_k`: block `A`, then block `B`
    without its origin, which is the origin of block `A`. -/
def vertexList (k : Nat) : List (Nodes k) :=
  (masks (A k)).map (armA (A k) (B k)) ++
    ((masks (B k)).filter (fun j => !allFalse (B k) j)).map (armB (A k) (B k))

theorem vertexList_all {k : Nat} (p : Nodes k) : p ∈ vertexList k := by
  rw [vertexList, List.mem_append]
  by_cases h : p.val.2 = empty (B k)
  · exact Or.inl (List.mem_map.mpr ⟨_, masks_all _ p.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩)
  · have e : p.val.1 = empty (A k) := p.property.resolve_right h
    refine Or.inr (List.mem_map.mpr ⟨p.val.2, List.mem_filter.mpr ⟨masks_all _ _, ?_⟩,
      Subtype.ext (Prod.ext e.symm rfl)⟩)
    cases hf : allFalse (B k) p.val.2
    · rfl
    · exact absurd ((allFalse_iff _ _).mp hf) h

theorem vertexList_nodup (k : Nat) : (vertexList k).Nodup := by
  rw [vertexList, List.nodup_append]
  refine ⟨nodup_map_inj (fun i j e => congrArg (fun v : Nodes k => v.val.1) e) (masks_nodup _),
    nodup_map_inj (fun i j e => congrArg (fun v : Nodes k => v.val.2) e)
      (List.Pairwise.filter _ (masks_nodup _)), ?_⟩
  intro p hp q hq e
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' := (List.mem_filter.mp hj).2
  have ej : empty (B k) = j := congrArg (fun v : Nodes k => v.val.2) e
  subst ej
  have : allFalse (B k) (empty (B k)) = true := (allFalse_iff _ _).mpr rfl
  simp [this] at hj'

/-- `G_k` has `N(k) = 2^⌊k/2⌋ + 2^⌊(k-1)/2⌋ - 1` vertices. -/
theorem vertex_count (k : Nat) :
    (vertexList k).length = 2 ^ (k / 2) + 2 ^ ((k - 1) / 2) - 1 := by
  rw [vertexList, List.length_append, List.length_map, List.length_map, masks_length,
    filter_length]
  have la : (A k).length = k / 2 := by simp [A]
  have lb : (B k).length = (k - 1) / 2 := by simp [B]
  rw [la, lb]
  exact (Nat.add_sub_assoc Nat.one_le_two_pow _).symm

/-- `M(k) = 3 (N(k) - 1) / 2` for `k ≥ 3`. -/
theorem edge_formula (k : Nat) (hk : 3 ≤ k) :
    2 * edgeCount k = 3 * (2 ^ (k / 2) + 2 ^ ((k - 1) / 2) - 1 - 1) := by
  unfold edgeCount
  have ea : k / 2 = (k / 2 - 1) + 1 := by omega
  have eb : (k - 1) / 2 = ((k - 1) / 2 - 1) + 1 := by omega
  generalize hx : 2 ^ (k / 2 - 1) = x
  generalize hy : 2 ^ ((k - 1) / 2 - 1) = y
  have px : 2 ^ (k / 2) = 2 * x := by rw [ea, Nat.pow_succ, ← hx]; omega
  have py : 2 ^ ((k - 1) / 2) = 2 * y := by rw [eb, Nat.pow_succ, ← hy]; omega
  have : 0 < x := by rw [← hx]; exact Nat.pow_pos (by decide)
  have : 0 < y := by rw [← hy]; exact Nat.pow_pos (by decide)
  rw [px, py]
  omega

/-! ### The edge list of `G_k` -/

theorem top_ne_empty {x : Int} {xs : List Int} : top (x :: xs) ≠ empty (x :: xs) := by
  intro e
  have := congrArg (@Prod.fst Bool (Mask xs)) e
  simp [top, flip, empty] at this


theorem left_ne_right {a b : List Int} (ha : a ≠ []) : left a b ≠ right a b := by
  intro e
  have e1 := congrArg (fun v : Vertex a b => v.val.1) e
  cases a with
  | nil => exact ha rfl
  | cons x xs => exact top_ne_empty e1

theorem sparse_irrefl {a b : List Int} (ha : a ≠ []) (p : Vertex a b) : ¬ Sparse p p := by
  rintro (⟨_, s⟩ | ⟨_, s⟩ | ⟨h1, h2⟩)
  · exact no_loop _ _ _ s rfl
  · exact no_loop _ _ _ s rfl
  · exact left_ne_right ha (h1.symm.trans h2)

theorem corner_up {xs : List Int} {i j : Mask xs} (h : CornerStep xs i j) :
    ¬ CornerStep xs j i := by
  induction xs with
  | nil => exact fun _ => h
  | cons x xs ih =>
    obtain ⟨b, i⟩ := i
    obtain ⟨c, j⟩ := j
    rintro (⟨hc, hb, _⟩ | ⟨e, s⟩)
    · rcases h with ⟨hb', hc', _⟩ | ⟨e', _⟩
      · subst hb; cases hb'
      · subst hb; subst hc; cases e'
    · rcases h with ⟨hb', hc', _⟩ | ⟨_, s'⟩
      · subst hb'; subst hc'; cases e
      · exact ih s' s

/-- Each edge of `G_k` occurs with exactly one orientation. -/
theorem sparse_asymm {a b : List Int} (ha : a ≠ []) (hb : b ≠ []) {p q : Vertex a b}
    (h : Sparse p q) : ¬ Sparse q p := by
  intro g
  rcases classify h with ⟨i, j, s, rfl, rfl⟩ | ⟨i, j, s, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases classify g with ⟨i', j', s', e1, e2⟩ | ⟨i', j', s', e1, e2⟩ | ⟨e1, e2⟩
    · have x1 := congrArg (fun v : Vertex a b => v.val.1) e1
      have x2 := congrArg (fun v : Vertex a b => v.val.1) e2
      simp only [armA] at x1 x2
      subst x1 x2
      exact corner_up s s'
    · have x1 := congrArg (fun v : Vertex a b => v.val.1) e1
      have x2 := congrArg (fun v : Vertex a b => v.val.1) e2
      simp only [armA, armB] at x1 x2
      subst x1 x2
      exact no_loop _ _ _ s rfl
    · have x2 := congrArg (fun v : Vertex a b => v.val.2) e2
      simp only [armA, right] at x2
      cases b with
      | nil => exact hb rfl
      | cons y ys => exact top_ne_empty x2.symm
  · rcases classify g with ⟨i', j', s', e1, e2⟩ | ⟨i', j', s', e1, e2⟩ | ⟨e1, e2⟩
    · have x1 := congrArg (fun v : Vertex a b => v.val.2) e1
      have x2 := congrArg (fun v : Vertex a b => v.val.2) e2
      simp only [armA, armB] at x1 x2
      subst x1 x2
      exact no_loop _ _ _ s rfl
    · have x1 := congrArg (fun v : Vertex a b => v.val.2) e1
      have x2 := congrArg (fun v : Vertex a b => v.val.2) e2
      simp only [armB] at x1 x2
      subst x1 x2
      exact corner_up s s'
    · have x1 := congrArg (fun v : Vertex a b => v.val.1) e1
      simp only [armB, left] at x1
      cases a with
      | nil => exact ha rfl
      | cons y ys => exact top_ne_empty x1.symm
  · rcases classify g with ⟨i', j', s', e1, e2⟩ | ⟨i', j', s', e1, e2⟩ | ⟨e1, e2⟩
    · have x1 := congrArg (fun v : Vertex a b => v.val.2) e1
      simp only [armA, right] at x1
      cases b with
      | nil => exact hb rfl
      | cons y ys => exact top_ne_empty x1
    · have x1 := congrArg (fun v : Vertex a b => v.val.1) e2
      simp only [armB, left] at x1
      cases a with
      | nil => exact ha rfl
      | cons y ys => exact top_ne_empty x1
    · exact left_ne_right ha e2

theorem switches_nodup (xs : List Int) : (switches xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [switches, List.nodup_append, List.nodup_append]
    have lift (b : Bool) : ((switches xs).map (liftPair (x := x) (xs := xs) b)).Nodup :=
      nodup_map_inj (fun p q e => by
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        simp only [liftPair, Prod.mk.injEq] at e
        have h1 := congrArg (@Prod.snd Bool (Mask xs)) e.1
        have h2 := congrArg (@Prod.snd Bool (Mask xs)) e.2
        simp only at h1 h2
        rw [h1, h2]) ih
    have sw (p : Mask (x :: xs) × Mask (x :: xs)) (hp : p ∈ ends (α := Mask (x :: xs) × Mask (x :: xs)) xs
        ((false, empty xs), (true, empty xs)) ((false, top xs), (true, top xs))) :
        p.1.1 = false ∧ p.2.1 = true := by
      rw [ends_mem (by intro e; subst xs; rfl)] at hp
      rcases hp with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have same (b : Bool) (p) (hp : p ∈ (switches xs).map (liftPair (x := x) (xs := xs) b)) :
        p.1.1 = b ∧ p.2.1 = b := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl, rfl⟩
    refine ⟨?_, ⟨lift false, lift true, ?_⟩, ?_⟩
    · unfold ends
      split
      · exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      · rename_i hne
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        intro m
        have e := List.mem_singleton.mp m
        have e1 := congrArg (fun p : Mask (x :: xs) × Mask (x :: xs) => p.1.2) e
        simp only at e1
        cases xs with
        | nil => exact hne rfl
        | cons y ys => exact top_ne_empty e1.symm
    · intro p hp q hq e
      subst e
      have h1 := (same false p hp).1
      have h2 := (same true p hq).1
      rw [h1] at h2
      cases h2
    · intro p hp q hq e
      subst e
      have h1 := (sw p hp).1
      have h2 := (sw p hp).2
      rcases List.mem_append.mp hq with h | h
      · have h3 := (same false p h).2
        rw [h2] at h3
        cases h3
      · have h3 := (same true p h).1
        rw [h1] at h3
        cases h3

/-- `arcs k` lists every edge of `G_k` exactly once (`arcs_complete` gives
    membership, `arcs_count` the length `M(k)`). -/
theorem arcs_nodup (k : Nat) (hk : 3 ≤ k) : (arcs k).Nodup := by
  have ha : A k ≠ [] := by intro e; have := congrArg List.length e; simp [A] at this; omega
  have hb : B k ≠ [] := by intro e; have := congrArg List.length e; simp [B] at this; omega
  have pairInjA : ∀ p q : Mask (A k) × Mask (A k),
      (armA (A k) (B k) p.1, armA (A k) (B k) p.2) = (armA (A k) (B k) q.1, armA (A k) (B k) q.2) →
      p = q := by
    intro p q e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrArg (fun v : Nodes k => v.val.1) e.1)
      (congrArg (fun v : Nodes k => v.val.1) e.2)
  have pairInjB : ∀ p q : Mask (B k) × Mask (B k),
      (armB (A k) (B k) p.1, armB (A k) (B k) p.2) = (armB (A k) (B k) q.1, armB (A k) (B k) q.2) →
      p = q := by
    intro p q e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrArg (fun v : Nodes k => v.val.2) e.1)
      (congrArg (fun v : Nodes k => v.val.2) e.2)
  rw [arcs, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ⟨nodup_map_inj (fun p q e => pairInjA p q e) (switches_nodup _),
    nodup_map_inj (fun p q e => pairInjB p q e) (switches_nodup _), ?_⟩⟩
  · intro m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨⟨i, j⟩, hij, e⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at e
      have x2 := congrArg (fun v : Nodes k => v.val.2) e.2
      simp only [armA, right] at x2
      cases hB : B k with
      | nil => exact hb hB
      | cons y ys =>
        rw [hB] at x2
        exact top_ne_empty x2.symm
    · obtain ⟨⟨i, j⟩, hij, e⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at e
      have x1 := congrArg (fun v : Nodes k => v.val.1) e.1
      simp only [armB, left] at x1
      cases hA : A k with
      | nil => exact ha hA
      | cons y ys =>
        rw [hA] at x1
        exact top_ne_empty x1.symm
  · intro p hp q hq e
    subst e
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨i', j'⟩, hij', e⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at e
    have x1 := congrArg (fun v : Nodes k => v.val.1) e.1
    have x2 := congrArg (fun v : Nodes k => v.val.1) e.2
    simp only [armA, armB] at x1 x2
    rw [← x1, ← x2] at hij
    exact no_loop _ _ _ ((switches_ok _ _ _).mp hij) rfl

/-! ### The main theorem with conventional predicates -/

/-- `Bridge.all_lengths` with `EqRow`, `GraphRow`, the input conditions and
    `normalized` unfolded, and `QMinimal` replaced by the conventional
    nondegeneracy over positions (`qminimal_iff`). -/
theorem all_lengths_conventional (S : List Nat) (ps : Primes S) (h : 2 ∈ S)
    (k : Nat) (hk : 3 ≤ k) (L : List (List Rat)) :
    ((∀ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) →
        (∀ p q, Sparse p q → Supported S (f q - f p)) →
        ∃ row ∈ L, ∃ y ∈ differences (arcs k) f, row = (differences (arcs k) f).map (· / y)) →
      ∀ j, 2 ≤ j → j ≤ k → ∀ row, row ∈ solveTerms (unitTest S) j L ↔
        ∃ xs : List Rat, xs.length = j ∧ (∀ x ∈ xs, Supported S x) ∧ xs.sum = 0 ∧
          (∀ ys : List Rat, ys.Sublist xs → ys ≠ [] → ys.length < xs.length → ys.sum ≠ 0) ∧
          ∃ y ∈ xs, row = xs.map (· / y)) ∧
    ((∀ xs : List Rat, xs.length = k → (∀ x ∈ xs, Supported S x) → xs.sum = 0 →
        (∀ ys : List Rat, ys.Sublist xs → ys ≠ [] → ys.length < xs.length → ys.sum ≠ 0) →
        ∃ row ∈ L, ∃ y ∈ xs, row = xs.map (· / y)) →
      ∀ row, row ∈ solveGraph (unitTest S) k L ↔
        ∃ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) ∧
          (∀ p q, Sparse p q → Supported S (f q - f p)) ∧
          ∃ y ∈ differences (arcs k) f, row = (differences (arcs k) f).map (· / y)) := by
  obtain ⟨one, two⟩ := all_lengths S ps h k hk L
  constructor
  · intro input j lo hi row
    rw [one input j lo hi row]
    constructor
    · rintro ⟨xs, len, ok, hm, y, hy, rfl⟩
      exact ⟨xs, len, ok, ((qminimal_iff xs).mp hm).1, ((qminimal_iff xs).mp hm).2, y, hy, rfl⟩
    · rintro ⟨xs, len, ok, z, nd, y, hy, rfl⟩
      exact ⟨xs, len, ok, (qminimal_iff xs).mpr ⟨z, nd⟩, y, hy, rfl⟩
  · intro input row
    refine two (fun xs len ok hm => ?_) row
    obtain ⟨z, nd⟩ := (qminimal_iff xs).mp hm
    exact input xs len ok z nd

/-- Theorem 1.2 of the manuscript for an arbitrary admissible set `S`
    (a `QUnits`: closed under negation and under doubling and halving).
    Part (a) is `height_through`, part (b) is `rational_equation_to_graph`
    read through `fixed_iff`. -/
theorem main_transfer (S : QUnits) (k : Nat) (hk : 3 ≤ k) :
    (∀ B : Nat, 0 < B → FixedBound S k B →
      ∀ j, 2 ≤ j → j ≤ k → QEqBound S j ((4^j * (4*B))^j)) ∧
    (∀ α : Nat, 0 < α → QEqBound S k α → FixedBound S k ((4*α)^edgeCount k)) :=
  ⟨fun _ pos gb _ lo hi => height_through lo hi pos gb,
    fun _ pos e => fixed_iff.mpr (rational_equation_to_graph hk pos e)⟩

/-! ### Admissible sets and `S`-units -/

/-- A `QUnits` is exactly an admissible set: `U ⊆ ℚ^×`, `-U = U` and `2U = U`. -/
theorem qunits_iff_admissible (U : Rat → Prop) :
    (∃ S : QUnits, S.ok = U) ↔
      ((∀ q, U q → q ≠ 0) ∧ (∀ q, U q → U (-q)) ∧ (∀ q, U q → U (2*q)) ∧
        (∀ q, U q → U (q/2))) := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.nz, S.neg, fun q h => (S.two q).mpr h, fun q h => ?_⟩
    apply (S.two (q/2)).mp
    have : (2:Rat) * (q/2) = q := by
      rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
    rw [this]; exact h
  · rintro ⟨nz, neg, dbl, hlf⟩
    refine ⟨⟨U, nz, neg, fun q => ⟨fun h => ?_, dbl q⟩⟩, rfl⟩
    have e := hlf _ h
    have : (2:Rat) * q / 2 = q := by
      rw [Rat.mul_comm]; exact Rat.mul_div_cancel (by decide)
    rwa [this] at e

/-- For a list `S` of primes, `Supported S q` says exactly that `q` is a nonzero
    rational whose reduced numerator and denominator are products of elements
    of `S`, that is, `q ∈ U_S`. -/
theorem supported_iff_smooth {S : List Nat} (ps : Primes S) (q : Rat) :
    Supported S q ↔ q ≠ 0 ∧ Smooth S q.num.natAbs ∧ Smooth S q.den := by
  constructor
  · intro h
    exact ⟨supported_nz h, (reduced_fraction ps h).1, (reduced_fraction ps h).2⟩
  · rintro ⟨_, a, b⟩
    apply (unit_correct ps q).mp
    rw [unitTest, Bool.and_eq_true]
    exact ⟨smooth_complete ps a _ (Nat.le_refl _), smooth_complete ps b _ (Nat.le_refl _)⟩

/-- The admissible set `sUnits S h` is the predicate `Supported S`. -/
theorem sUnits_ok (S : List Nat) (h : 2 ∈ S) : (sUnits S h).ok = Supported S := rfl

/-! ### Theorem 1.2 with conventional predicates -/

/-- Theorem 1.2 of the manuscript for a set `U` of rationals given by the four
    admissibility conditions.  A realization of `G_k` is an injective
    `f : Nodes k → ℚ` with `f q - f p ∈ U` for every edge `p → q`; the height
    condition `H(x/y) ≤ N` is written out as a bound on the numerator and the
    denominator of the reduced fraction `x / y`; nondegeneracy says that no
    nonempty proper subfamily of positions has sum zero.  Part (a) bounds all
    lengths `2 ≤ j ≤ k` by `(4^(j+1) β)^j`, part (b) bounds the graph by
    `(4α)^M` with `M = edgeCount k` edges. -/
theorem main_transfer_conventional (U : Rat → Prop)
    (nz : ∀ q, U q → q ≠ 0) (neg : ∀ q, U q → U (-q))
    (dbl : ∀ q, U q → U (2*q)) (hlf : ∀ q, U q → U (q/2))
    (k : Nat) (hk : 3 ≤ k) :
    (∀ β : Nat, 0 < β →
      (∀ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) →
        (∀ p q, Sparse p q → U (f q - f p)) →
        ∀ p q r s, Sparse p q → Sparse r s →
          ((f q - f p) / (f s - f r)).num.natAbs ≤ β ∧
          ((f q - f p) / (f s - f r)).den ≤ β) →
      ∀ j, 2 ≤ j → j ≤ k →
        ∀ xs : List Rat, xs.length = j → (∀ x ∈ xs, U x) → xs.sum = 0 →
          (∀ ys : List Rat, ys.Sublist xs → ys ≠ [] → ys.length < xs.length →
            ys.sum ≠ 0) →
          ∀ x ∈ xs, ∀ y ∈ xs,
            (x / y).num.natAbs ≤ (4^j * (4*β))^j ∧ (x / y).den ≤ (4^j * (4*β))^j) ∧
    (∀ α : Nat, 0 < α →
      (∀ xs : List Rat, xs.length = k → (∀ x ∈ xs, U x) → xs.sum = 0 →
        (∀ ys : List Rat, ys.Sublist xs → ys ≠ [] → ys.length < xs.length →
          ys.sum ≠ 0) →
        ∀ x ∈ xs, ∀ y ∈ xs, (x / y).num.natAbs ≤ α ∧ (x / y).den ≤ α) →
      ∀ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) →
        (∀ p q, Sparse p q → U (f q - f p)) →
        ∀ p q r s, Sparse p q → Sparse r s →
          ((f q - f p) / (f s - f r)).num.natAbs ≤ (4*α)^edgeCount k ∧
          ((f q - f p) / (f s - f r)).den ≤ (4*α)^edgeCount k) := by
  obtain ⟨S, rfl⟩ := (qunits_iff_admissible U).mpr ⟨nz, neg, dbl, hlf⟩
  obtain ⟨ta, tb⟩ := main_transfer S k hk
  constructor
  · intro β pos hyp j lo hi xs len ok z nd x hx y hy
    have gb : FixedBound S k β := by
      intro f inj okf p q r s e g
      exact (qnear_iff (S.nz _ (okf p q e)) (S.nz _ (okf r s g))).mpr
        (hyp f inj okf p q r s e g)
    exact (qnear_iff (S.nz x (ok x hx)) (S.nz y (ok y hy))).mp
      (ta β pos gb j lo hi xs len ok ((qminimal_iff xs).mpr ⟨z, nd⟩) x hx y hy)
  · intro α pos hyp f inj okf p q r s e g
    have eb : QEqBound S k α := by
      intro xs len ok hm x hx y hy
      obtain ⟨z, nd⟩ := (qminimal_iff xs).mp hm
      exact (qnear_iff (S.nz x (ok x hx)) (S.nz y (ok y hy))).mpr
        (hyp xs len ok z nd x hx y hy)
    exact (qnear_iff (S.nz _ (okf p q e)) (S.nz _ (okf r s g))).mp
      (tb α pos eb f inj okf p q r s e g)

/-- Rigidity of `G_k` (Theorem 4.2 of the manuscript), specialised from
    `sparse_prime`: an injective map to `X × Y` under which every edge keeps
    one coordinate is constant in one coordinate. -/
theorem rigid (k : Nat) {X Y : Type} (f : Nodes k → X) (g : Nodes k → Y)
    (inj : ∀ p q, f p = f q → g p = g q → p = q)
    (grid : ∀ p q, Sparse p q → f p = f q ∨ g p = g q) :
    (∀ p q, f p = f q) ∨ (∀ p q, g p = g q) :=
  sparse_prime (A k) (B k) f g inj grid

#print axioms qnear_iff
#print axioms qminimal_iff
#print axioms vertex_count
#print axioms vertexList_nodup
#print axioms edge_formula
#print axioms sparse_asymm
#print axioms arcs_nodup
#print axioms all_lengths_conventional
#print axioms main_transfer
#print axioms rigid
-- the checkpoint theorems quoted in Table 1 of the manuscript
#print axioms all_lengths
#print axioms height_through
#print axioms rational_equation_to_graph
#print axioms rational_graph_to_equation
#print axioms rational_equivalence
#print axioms fixed_iff
#print axioms fixed_transfers
#print axioms arcs_count
#print axioms arcs_complete
#print axioms corner_lemma
#print axioms sparse_prime
#print axioms padding
#print axioms placement
#print axioms sparse_recovery
#print axioms gap_balance
#print axioms equation_balance
#print axioms route_spec
#print axioms integrate
#print axioms route_balance
#print axioms unit_correct
-- further declarations cited in Table 1
#print axioms qunits_iff_admissible
#print axioms supported_iff_smooth
#print axioms sUnits_ok
#print axioms main_transfer_conventional
#print axioms vertexList_all
#print axioms sparse_irrefl
#print axioms switches_nodup
#print axioms switch_count
#print axioms switches_ok
#print axioms corner_read
#print axioms pad_closed
#print axioms read_all
#print axioms sparse_edge
#print axioms monochrome

end Bridge
