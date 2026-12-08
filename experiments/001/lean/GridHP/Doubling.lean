import GridHP.ClassPath

/-!
# Doubling

`negExc j` negates every coordinate except the `j`-th.  If `T` is a path through some orthant
classes, `dbl j T = T ++ (T.reverse).map (negExc j)` runs through `T`, jumps from its last vertex
`t` to `negExc j t` (losing only `2 |t_j|` of doubled length), and runs through the mirror image
of `T` backwards.
-/

namespace GridHP.LM

/-- negate every coordinate except the one at position `j` -/
def negExc : ℕ → V → V
  | _, [] => []
  | 0, x :: v => x :: neg v
  | j + 1, x :: v => (-x) :: negExc j v

@[simp] theorem negExc_nil (j : ℕ) : negExc j [] = [] := by cases j <;> rfl
@[simp] theorem negExc_zero_cons (x : ℤ) (v : V) : negExc 0 (x :: v) = x :: neg v := rfl
@[simp] theorem negExc_succ_cons (j : ℕ) (x : ℤ) (v : V) :
    negExc (j + 1) (x :: v) = (-x) :: negExc j v := rfl

theorem negExc_negExc : ∀ (j : ℕ) (v : V), negExc j (negExc j v) = v
  | _, [] => by simp
  | 0, x :: v => by simp
  | j + 1, x :: v => by simp [negExc_negExc j v]

theorem negExc_injective (j : ℕ) : Function.Injective (negExc j) := fun a b h => by
  have := congrArg (negExc j) h
  simpa [negExc_negExc] using this

theorem wt_negExc : ∀ (j : ℕ) (v : V), wt (negExc j v) = wt v
  | _, [] => by simp
  | 0, x :: v => by simp
  | j + 1, x :: v => by simp [wt_negExc j v]

theorem dd_negExc : ∀ (j : ℕ) (u v : V), dd (negExc j u) (negExc j v) = dd u v
  | j, [], [] => by simp
  | j, [], y :: v => by cases j <;> rfl
  | j, x :: u, [] => by cases j <;> rfl
  | 0, x :: u, y :: v => by simp [dd_neg_neg]
  | j + 1, x :: u, y :: v => by
      simp only [negExc_succ_cons, dd_cons, dd_negExc j u v]
      have h : -x - -y = -(x - y) := by ring
      rw [h, abs_neg]

theorem cj_negExc_self : ∀ (j : ℕ) (v : V), cj j (negExc j v) = cj j v
  | _, [] => by simp
  | 0, x :: v => by simp
  | j + 1, x :: v => by simp [cj_negExc_self j v]

theorem cj_negExc_ne : ∀ (i j : ℕ) (v : V), i ≠ j → cj i (negExc j v) = - cj i v
  | _, _, [], _ => by simp
  | 0, 0, x :: v, h => absurd rfl h
  | i + 1, 0, x :: v, _ => by simp [cj_neg]
  | 0, j + 1, x :: v, _ => by simp
  | i + 1, j + 1, x :: v, h => by
      simpa using cj_negExc_ne i j v (by omega)

theorem negExc_mem_verts : ∀ (j : ℕ) {ns : List ℕ} {w : V}, w ∈ verts ns →
    negExc j w ∈ verts ns
  | j, [], w, h => by simp at h; simp [h]
  | 0, n :: ns, w, h => by
      obtain ⟨x, hx, v, hv, rfl⟩ := mem_verts_cons.mp h
      exact mem_verts_cons.mpr ⟨x, hx, neg v, neg_mem_verts hv, rfl⟩
  | j + 1, n :: ns, w, h => by
      obtain ⟨x, hx, v, hv, rfl⟩ := mem_verts_cons.mp h
      exact mem_verts_cons.mpr ⟨-x, neg_mem_coords hx, negExc j v, negExc_mem_verts j hv, rfl⟩

theorem dd_neg_self : ∀ v : V, dd v (neg v) = 2 * wt v
  | [] => by simp
  | x :: v => by
      simp only [neg_cons, dd_cons, wt_cons, dd_neg_self v]
      have h : x - -x = 2 * x := by ring
      rw [h, abs_mul, abs_two]
      ring

/-- the jump from `v` to its mirror image loses only the `j`-th coordinate -/
theorem dd_negExc_self : ∀ (j : ℕ) (v : V), dd v (negExc j v) = 2 * wt v - 2 * |cj j v|
  | _, [] => by simp
  | 0, x :: v => by
      simp only [negExc_zero_cons, dd_cons, wt_cons, cj_zero_cons, dd_neg_self v, sub_self,
        abs_zero]
      ring
  | j + 1, x :: v => by
      simp only [negExc_succ_cons, dd_cons, wt_cons, cj_succ_cons, dd_negExc_self j v]
      have h : x - -x = 2 * x := by ring
      rw [h, abs_mul, abs_two]
      ring

/-- `T`, then the mirror image of `T` backwards -/
def dbl (j : ℕ) (T : List V) : List V := T ++ T.reverse.map (negExc j)

theorem sum_wt_dbl (j : ℕ) (T : List V) : ((dbl j T).map wt).sum = 2 * (T.map wt).sum := by
  unfold dbl
  have h : (wt ∘ negExc j) = wt := funext (fun v => wt_negExc j v)
  rw [List.map_append, List.sum_append, List.map_map, h, List.map_reverse, List.sum_reverse]
  ring

theorem plen_dbl (j : ℕ) {T : List V} {t : V} (ht : T.getLast? = some t) :
    plen (dbl j T) = 2 * plen T + dd t (negExc j t) := by
  unfold dbl
  rw [plen_append, plen_map _ (dd_negExc j), plen_reverse, ht, List.head?_map,
    List.head?_reverse, ht]
  simp only [Option.map_some, jn]
  ring

/-- invariant of the doubling process after `j` steps -/
structure Stage (es os : List ℕ) (j : ℕ) (T : List V) : Prop where
  nodup : T.Nodup
  mem : ∀ v ∈ T, v ∈ verts (es ++ os)
  sign : ∀ v ∈ T, ∀ i, j ≤ i → i < es.length → 0 < cj i v * cj (es.length - 1) v
  head : T.head? = some (ones es ++ zeros os)
  last : ∃ t, T.getLast? = some t ∧ (∀ i < es.length, |cj i t| = 1) ∧
      (0 < j → wt t = es.length) ∧
      2 * (T.map wt).sum - plen T = es.length + wt t + 2 * (2 ^ j - 1)
  len : T.length = 2 ^ j * (2 * (halfProd es * (verts os).length))

theorem Stage.zero {es os : List ℕ} {L1 L2 Rc : List V} (h : GPData es os L1 L2 Rc) {t : V}
    (ht : (GP es (zeros os) L1 L2 Rc).getLast? = some t)
    (habs : ∀ i < es.length, |cj i t| = 1) :
    Stage es os 0 (GP es (zeros os) L1 L2 Rc) := by
  refine ⟨h.nodup_GP, h.mem_GP, fun v hv i _ hi => h.sign_GP v hv i hi, head?_GP ..,
    ⟨t, ht, habs, fun h0 => absurd h0 (lt_irrefl 0), ?_⟩, ?_⟩
  · rw [h.plen_GP ht]
    ring
  · rw [h.length_GP]
    ring

theorem Stage.step {es os : List ℕ} {j : ℕ} {T : List V} (h : Stage es os j T)
    (hj : j + 1 < es.length) : Stage es os (j + 1) (dbl j T) := by
  obtain ⟨t, ht, habs, _, hcost⟩ := h.last
  have hk : es.length - 1 ≠ j := by omega
  have hT : T ≠ [] := by
    intro h0
    rw [h0] at ht
    simp at ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dbl
    rw [List.nodup_append]
    refine ⟨h.nodup, (List.nodup_reverse.mpr h.nodup).map (negExc_injective j), ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have h1 := h.sign _ ha j le_rfl (by omega)
    have h2 := h.sign v (List.mem_reverse.mp hv) j le_rfl (by omega)
    rw [cj_negExc_self, cj_negExc_ne _ _ _ hk, mul_neg] at h1
    linarith
  · intro v hv
    unfold dbl at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.mem v hv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact negExc_mem_verts j (h.mem u (List.mem_reverse.mp hu))
  · intro v hv i hi hik
    unfold dbl at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h.sign v hv i (by omega) hik
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have h1 := h.sign u (List.mem_reverse.mp hu) i (by omega) hik
      rw [cj_negExc_ne i j u (by omega), cj_negExc_ne _ j u hk, neg_mul_neg]
      exact h1
  · unfold dbl
    rw [List.head?_append_of_ne_nil _ hT, h.head]
  · refine ⟨negExc j (ones es ++ zeros os), ?_, ?_, ?_, ?_⟩
    · unfold dbl
      have hne : T.reverse.map (negExc j) ≠ [] := by simpa using hT
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_map, List.getLast?_reverse, h.head]
      rfl
    · intro i hi
      by_cases hij : i = j
      · subst hij
        rw [cj_negExc_self, cj_ones_append es _ i hi]
        simp
      · rw [cj_negExc_ne i j _ hij, cj_ones_append es _ i hi]
        simp
    · intro _
      rw [wt_negExc, wt_ones_append, wt_zeros, add_zero]
    · rw [sum_wt_dbl, plen_dbl j ht, dd_negExc_self, habs j (by omega), wt_negExc, wt_ones_append,
        wt_zeros, pow_succ]
      linarith
  · unfold dbl
    rw [List.length_append, List.length_map, List.length_reverse, h.len, pow_succ]
    ring

theorem Stage.iterate {es os : List ℕ} {T : List V} (h : Stage es os 0 T) :
    ∀ j, j < es.length → ∃ T', Stage es os j T'
  | 0, _ => ⟨T, h⟩
  | j + 1, hj => by
      obtain ⟨T', h'⟩ := Stage.iterate h j (by omega)
      exact ⟨dbl j T', h'.step hj⟩

/-- after `k - 1` doublings the path is Hamiltonian and has cost `k + 2^(k-1) - 1` -/
theorem Stage.final {es os : List ℕ} {T : List V} {j : ℕ} (hes : ∀ n ∈ es, Even n)
    (hj : 0 < j) (hjk : es.length = j + 1) (h : Stage es os j T) :
    T.Nodup ∧ (∀ v ∈ T, v ∈ verts (es ++ os)) ∧ T.length = (verts (es ++ os)).length ∧
      plen T = 2 * (T.map wt).sum - 2 * ((es.length : ℤ) + 2 ^ j - 1) := by
  obtain ⟨t, _, _, hw, hcost⟩ := h.last
  refine ⟨h.nodup, h.mem, ?_, ?_⟩
  · rw [h.len, length_verts, length_verts, List.prod_append, prod_even hes, hjk, pow_succ]
    ring
  · rw [hw hj] at hcost
    linarith

end GridHP.LM
