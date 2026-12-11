import GridHP.ListModel

/-!
# Fibres and chains of representatives in an all-odd box

`reps os` lists one vertex of every antipodal pair `{v, -v}`, `v ≠ 0`, of the box with odd sides
`os`, in an order in which consecutive vertices weakly agree (`wa`).
-/

namespace GridHP.LM

/-! ### The positive half of a side -/

/-- innermost positive coordinate: `1` for an even side, `2` for an odd side -/
def lo (n : ℕ) : ℤ := (n : ℤ) + 1 - 2 * ((n / 2 : ℕ) : ℤ)

/-- the positive coordinates above `lo n`, decreasing -/
def hi (n : ℕ) : List ℤ := (List.range (n / 2 - 1)).map (fun j : ℕ => (n : ℤ) - 1 - 2 * (j : ℤ))

/-- the positive coordinates of a side, decreasing, innermost last -/
def pos (n : ℕ) : List ℤ := hi n ++ [lo n]

theorem mem_hi {n : ℕ} {x : ℤ} :
    x ∈ hi n ↔ ∃ j : ℕ, j < n / 2 - 1 ∧ x = (n : ℤ) - 1 - 2 * (j : ℤ) := by
  simp [hi, eq_comm]

theorem mem_pos {n : ℕ} {x : ℤ} : x ∈ pos n ↔ x ∈ hi n ∨ x = lo n := by simp [pos]

theorem pos_ne_nil (n : ℕ) : pos n ≠ [] := by simp [pos]

theorem pos_pos {n : ℕ} (_hn : 2 ≤ n) {x : ℤ} (h : x ∈ pos n) : 0 < x := by
  rcases mem_pos.mp h with h | rfl
  · obtain ⟨j, hj, rfl⟩ := mem_hi.mp h; omega
  · unfold lo; omega

theorem pos_mem_coords {n : ℕ} (hn : 2 ≤ n) {x : ℤ} (h : x ∈ pos n) : x ∈ coords n := by
  rcases mem_pos.mp h with h | rfl
  · obtain ⟨j, hj, rfl⟩ := mem_hi.mp h
    exact mem_coords.mpr ⟨n - 1 - j, by omega, by omega⟩
  · exact mem_coords.mpr ⟨n - n / 2, by omega, by unfold lo; omega⟩

theorem nodup_pos (n : ℕ) : (pos n).Nodup := by
  unfold pos
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · unfold hi
    refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have h' : (n : ℤ) - 1 - 2 * (a : ℤ) = (n : ℤ) - 1 - 2 * (b : ℤ) := h
    omega
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨j, hj, rfl⟩ := mem_hi.mp ha
    unfold lo; omega

theorem length_pos {n : ℕ} (hn : 2 ≤ n) : (pos n).length = n / 2 := by
  simp [pos, hi]; omega

theorem pos_all_nonneg {n : ℕ} (hn : 2 ≤ n) : ∀ x ∈ pos n, ∀ y ∈ pos n, 0 ≤ x * y :=
  fun _ hx _ hy => (mul_pos (pos_pos hn hx) (pos_pos hn hy)).le

theorem getLast?_pos (n : ℕ) : (pos n).getLast? = some (lo n) := by simp [pos]

theorem lo_even {n : ℕ} (h : Even n) : lo n = 1 := by
  obtain ⟨m, rfl⟩ := h; unfold lo; omega

theorem lo_odd {n : ℕ} (h : Odd n) : lo n = 2 := by
  obtain ⟨m, rfl⟩ := h; unfold lo; omega

theorem zero_mem_coords {n : ℕ} (h : Odd n) : (0 : ℤ) ∈ coords n := by
  obtain ⟨g, rfl⟩ := h
  exact mem_coords.mpr ⟨g, by omega, by push_cast; ring⟩

/-! ### Fibres -/

/-- every vertex of `zs` is replaced by its fibre: the new first coordinate runs through `xs` -/
def fib (xs : List ℤ) (zs : List V) : List V := zs.flatMap (fun z => xs.map (fun x => x :: z))

@[simp] theorem fib_nil (xs : List ℤ) : fib xs [] = [] := rfl

theorem fib_cons (xs : List ℤ) (z : V) (zs : List V) :
    fib xs (z :: zs) = xs.map (fun x => x :: z) ++ fib xs zs := by simp [fib]

theorem fib_singleton (xs : List ℤ) (z : V) : fib xs [z] = xs.map (fun x => x :: z) := by
  simp [fib]

theorem fib_append (xs : List ℤ) (z₁ z₂ : List V) :
    fib xs (z₁ ++ z₂) = fib xs z₁ ++ fib xs z₂ := by simp [fib]

theorem mem_fib {xs : List ℤ} {zs : List V} {w : V} :
    w ∈ fib xs zs ↔ ∃ z ∈ zs, ∃ x ∈ xs, w = x :: z := by
  simp [fib, eq_comm]

theorem length_fib (xs : List ℤ) : ∀ zs : List V, (fib xs zs).length = zs.length * xs.length
  | [] => by simp
  | z :: zs => by simp [fib_cons, length_fib xs zs]; ring

theorem nodup_fib {xs : List ℤ} (hx : xs.Nodup) : ∀ {zs : List V}, zs.Nodup → (fib xs zs).Nodup
  | [], _ => by simp
  | z :: zs, h => by
      rw [List.nodup_cons] at h
      rw [fib_cons, List.nodup_append]
      refine ⟨hx.map (fun a b hab => by simpa using hab), nodup_fib hx h.2, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z', hz', x', _, h'⟩ := mem_fib.mp hb
      injection h' with _ h2
      exact h.1 (by rw [h2]; exact hz')

theorem isChain_block {xs : List ℤ} (hx : ∀ x ∈ xs, ∀ y ∈ xs, 0 ≤ x * y) (z : V) :
    (xs.map (fun x => x :: z)).IsChain wa := by
  rw [List.isChain_map]
  exact (List.pairwise_of_forall_mem_list fun a ha b hb =>
    (wa_cons a b z z).mpr ⟨hx a ha b hb, wa_refl z⟩).isChain

theorem isChain_fib {xs : List ℤ} (hx : ∀ x ∈ xs, ∀ y ∈ xs, 0 ≤ x * y) :
    ∀ {zs : List V}, zs.IsChain wa → (fib xs zs).IsChain wa
  | [], _ => by simp
  | [z], _ => by rw [fib_singleton]; exact isChain_block hx z
  | z :: z' :: zs, h => by
      rw [List.isChain_cons_cons] at h
      rw [fib_cons]
      refine List.IsChain.append (isChain_block hx z) (isChain_fib hx h.2) ?_
      intro a ha b hb
      obtain ⟨x, hx1, rfl⟩ := List.mem_map.mp (List.mem_of_mem_getLast? ha)
      rw [fib_cons] at hb
      cases xs with
      | nil => simp at hx1
      | cons x0 xs' =>
          simp at hb
          subst hb
          exact (wa_cons _ _ _ _).mpr ⟨hx x hx1 x0 (by simp), h.1⟩

theorem getLast?_fib_concat {xs : List ℤ} (hx : xs ≠ []) (zs : List V) (z : V) :
    (fib xs (zs ++ [z])).getLast? = xs.getLast?.map (fun x => x :: z) := by
  rw [fib_append, fib_singleton, List.getLast?_append_of_ne_nil _ (by simpa using hx),
    List.getLast?_map]

/-! ### The centre and positivity -/

/-- the centre of an all-odd box -/
def zeros (ns : List ℕ) : V := ns.map (fun _ => 0)

@[simp] theorem zeros_nil : zeros [] = [] := rfl
@[simp] theorem zeros_cons (n : ℕ) (ns : List ℕ) : zeros (n :: ns) = 0 :: zeros ns := rfl
@[simp] theorem length_zeros (ns : List ℕ) : (zeros ns).length = ns.length := by simp [zeros]

@[simp] theorem wt_zeros : ∀ ns : List ℕ, wt (zeros ns) = 0
  | [] => rfl
  | n :: ns => by simp [wt_zeros ns]

@[simp] theorem neg_zeros : ∀ ns : List ℕ, neg (zeros ns) = zeros ns
  | [] => rfl
  | n :: ns => by simp [neg_zeros ns]

theorem zeros_mem_verts : ∀ {ns : List ℕ}, (∀ n ∈ ns, Odd n) → zeros ns ∈ verts ns
  | [], _ => by simp
  | n :: ns, h =>
      mem_verts_cons.mpr ⟨0, zero_mem_coords (h n (by simp)), zeros ns,
        zeros_mem_verts (fun m hm => h m (by simp [hm])), rfl⟩

theorem wa_zeros_left : ∀ {ns : List ℕ} {v : V}, v.length = ns.length → wa (zeros ns) v
  | [], [], _ => trivial
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | n :: ns, x :: v, h =>
      (wa_cons _ _ _ _).mpr ⟨by simp, wa_zeros_left (by simpa using h)⟩

theorem wa_zeros_right {ns : List ℕ} {v : V} (h : v.length = ns.length) : wa v (zeros ns) :=
  wa_symm (wa_zeros_left h)

/-- the first non-zero coordinate is positive -/
def posv : V → Prop
  | [] => False
  | x :: v => 0 < x ∨ (x = 0 ∧ posv v)

@[simp] theorem posv_nil : ¬ posv [] := id
@[simp] theorem posv_cons (x : ℤ) (v : V) : posv (x :: v) ↔ 0 < x ∨ (x = 0 ∧ posv v) := Iff.rfl

theorem posv_neg : ∀ {v : V}, posv v → ¬ posv (neg v)
  | [], h => by simp at h
  | x :: v, h => by
      rw [neg_cons, posv_cons]
      rcases (posv_cons x v).mp h with h | ⟨h1, h2⟩
      · rintro (h' | ⟨h', _⟩) <;> omega
      · rintro (h' | ⟨_, h'⟩)
        · omega
        · exact posv_neg h2 h'

theorem not_posv_zeros : ∀ ns : List ℕ, ¬ posv (zeros ns)
  | [] => by simp
  | n :: ns => by simp [not_posv_zeros ns]

end GridHP.LM
