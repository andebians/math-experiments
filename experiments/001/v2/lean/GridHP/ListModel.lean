import Mathlib

/-!
# List model of a box

A vertex `v` of the box `[n₁] × ⋯ × [n_r]` is stored as the list of its *doubled centred
coordinates* `X_i = 2 v_i - (n_i + 1)` (`v_i ∈ {1, …, n_i}`), an element of `V = List ℤ`.
In these coordinates twice the Manhattan distance is `dd`, the weight (twice the distance to the
centre of the box) is `wt`, and a path is a `List V` whose doubled length is `plen`.
-/

namespace GridHP.LM

abbrev V := List ℤ

/-- weight: `∑ |X_i|` -/
def wt : V → ℤ
  | [] => 0
  | x :: v => |x| + wt v

/-- doubled Manhattan distance: `∑ |X_i(u) - X_i(v)|` -/
def dd : V → V → ℤ
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | x :: u, y :: v => |x - y| + dd u v

/-- loss-free pair: in every coordinate the two vertices lie on opposite sides of the centre -/
def lf : V → V → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: u, y :: v => x * y ≤ 0 ∧ lf u v

/-- weak agreement: in every coordinate the two vertices lie on the same side of the centre -/
def wa : V → V → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: u, y :: v => 0 ≤ x * y ∧ wa u v

/-- the antipode -/
def neg (v : V) : V := v.map (fun x => -x)

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_cons (x : ℤ) (v : V) : wt (x :: v) = |x| + wt v := rfl
@[simp] theorem dd_nil : dd [] [] = 0 := rfl
@[simp] theorem dd_cons (x y : ℤ) (u v : V) : dd (x :: u) (y :: v) = |x - y| + dd u v := rfl
@[simp] theorem lf_nil : lf [] [] := trivial
@[simp] theorem lf_nil_cons (y : ℤ) (v : V) : ¬ lf [] (y :: v) := id
@[simp] theorem lf_cons_nil (x : ℤ) (u : V) : ¬ lf (x :: u) [] := id
@[simp] theorem lf_cons (x y : ℤ) (u v : V) : lf (x :: u) (y :: v) ↔ x * y ≤ 0 ∧ lf u v := Iff.rfl
@[simp] theorem wa_nil : wa [] [] := trivial
@[simp] theorem wa_nil_cons (y : ℤ) (v : V) : ¬ wa [] (y :: v) := id
@[simp] theorem wa_cons_nil (x : ℤ) (u : V) : ¬ wa (x :: u) [] := id
@[simp] theorem wa_cons (x y : ℤ) (u v : V) : wa (x :: u) (y :: v) ↔ 0 ≤ x * y ∧ wa u v := Iff.rfl
@[simp] theorem neg_nil : neg [] = [] := rfl
@[simp] theorem neg_cons (x : ℤ) (v : V) : neg (x :: v) = -x :: neg v := rfl

@[simp] theorem neg_neg : ∀ v : V, neg (neg v) = v
  | [] => rfl
  | x :: v => by simp [neg_neg v]

theorem neg_injective : Function.Injective neg := fun a b h => by
  have := congrArg neg h; simpa using this

@[simp] theorem length_neg (v : V) : (neg v).length = v.length := by simp [neg]

@[simp] theorem wt_neg : ∀ v : V, wt (neg v) = wt v
  | [] => rfl
  | x :: v => by simp [wt_neg v]

theorem abs_sub_of_mul_nonpos {x y : ℤ} (h : x * y ≤ 0) : |x - y| = |x| + |y| := by
  rcases mul_nonpos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg hx, abs_of_nonpos hy]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos hx, abs_of_nonneg hy]; ring

theorem dd_of_lf : ∀ {u v : V}, lf u v → dd u v = wt u + wt v
  | [], [], _ => by simp
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: u, y :: v, h => by
      obtain ⟨h1, h2⟩ := (lf_cons x y u v).mp h
      simp only [dd_cons, wt_cons, abs_sub_of_mul_nonpos h1, dd_of_lf h2]; ring

theorem wa_refl : ∀ v : V, wa v v
  | [] => trivial
  | x :: v => (wa_cons x x v v).mpr ⟨mul_self_nonneg x, wa_refl v⟩

theorem wa_symm : ∀ {u v : V}, wa u v → wa v u
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: u, y :: v, h => by
      obtain ⟨h1, h2⟩ := (wa_cons x y u v).mp h
      exact (wa_cons y x v u).mpr ⟨by rwa [mul_comm], wa_symm h2⟩

theorem lf_symm : ∀ {u v : V}, lf u v → lf v u
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: u, y :: v, h => by
      obtain ⟨h1, h2⟩ := (lf_cons x y u v).mp h
      exact (lf_cons y x v u).mpr ⟨by rwa [mul_comm], lf_symm h2⟩

theorem lf_neg_right : ∀ {u v : V}, lf u (neg v) ↔ wa u v
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: u, y :: v => by simp [lf_neg_right (u := u) (v := v)]

theorem lf_neg_left {u v : V} : lf (neg u) v ↔ wa u v :=
  ⟨fun h => wa_symm (lf_neg_right.mp (lf_symm h)), fun h => lf_symm (lf_neg_right.mpr (wa_symm h))⟩

theorem lf_neg_self (v : V) : lf v (neg v) := lf_neg_right.mpr (wa_refl v)

theorem lf_neg_self' (v : V) : lf (neg v) v := lf_symm (lf_neg_self v)

theorem wa_neg_neg : ∀ {u v : V}, wa (neg u) (neg v) ↔ wa u v
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: u, y :: v => by simp [wa_neg_neg (u := u) (v := v)]

theorem dd_comm : ∀ u v : V, dd u v = dd v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: u, y :: v => by simp [dd_comm u v, abs_sub_comm x y]

theorem dd_neg_neg : ∀ u v : V, dd (neg u) (neg v) = dd u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: u, y :: v => by
      simp only [neg_cons, dd_cons, dd_neg_neg u v]
      have h : -x - -y = -(x - y) := by ring
      rw [h, abs_neg]

/-! ### Paths -/

/-- junction term between the last vertex of one list and the first of the next -/
def jn : Option V → Option V → ℤ
  | some a, some b => dd a b
  | _, _ => 0

/-- doubled length of a path -/
def plen : List V → ℤ
  | [] => 0
  | [_] => 0
  | u :: v :: l => dd u v + plen (v :: l)

@[simp] theorem plen_nil : plen [] = 0 := rfl
@[simp] theorem plen_singleton (a : V) : plen [a] = 0 := rfl
@[simp] theorem plen_cons_cons (a b : V) (l : List V) :
    plen (a :: b :: l) = dd a b + plen (b :: l) := rfl

theorem plen_cons (a : V) (l : List V) : plen (a :: l) = jn (some a) l.head? + plen l := by
  cases l <;> simp [jn]

theorem plen_append : ∀ l₁ l₂ : List V,
    plen (l₁ ++ l₂) = plen l₁ + jn l₁.getLast? l₂.head? + plen l₂
  | [], l₂ => by simp [jn]
  | [a], l₂ => by simp [plen_cons, jn]
  | a :: b :: l₁, l₂ => by
      have := plen_append (b :: l₁) l₂
      simp only [List.cons_append, plen_cons_cons, List.getLast?_cons_cons] at this ⊢
      linarith

theorem jn_comm (a b : Option V) : jn a b = jn b a := by
  cases a <;> cases b <;> simp [jn, dd_comm]

theorem plen_reverse : ∀ l : List V, plen l.reverse = plen l
  | [] => rfl
  | a :: l => by
      rw [List.reverse_cons, plen_append, plen_reverse l, List.getLast?_reverse, jn_comm,
        plen_cons a l]
      simp only [List.head?_cons, plen_singleton]
      ring

theorem plen_map (f : V → V) (hf : ∀ u v, dd (f u) (f v) = dd u v) :
    ∀ l : List V, plen (l.map f) = plen l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
      have ih := plen_map f hf (b :: l)
      simp only [List.map_cons, plen_cons_cons, hf] at ih ⊢
      rw [ih]

/-- a loss-free path has length `2 ∑ wt - wt(first) - wt(last)` -/
theorem plen_of_chain : ∀ (l : List V), l.IsChain lf → ∀ a ∈ l.head?, ∀ b ∈ l.getLast?,
    plen l = 2 * (l.map wt).sum - wt a - wt b
  | [], _, a, ha, _, _ => by simp at ha
  | [x], _, a, ha, b, hb => by
      simp at ha hb; subst ha; subst hb; simp; ring
  | x :: y :: l, h, a, ha, b, hb => by
      rw [List.isChain_cons_cons] at h
      have ih := plen_of_chain (y :: l) h.2 y (by simp) b (by simpa using hb)
      simp at ha; subst ha
      simp only [plen_cons_cons, dd_of_lf h.1, ih, List.map_cons, List.sum_cons]
      ring

/-! ### The box -/

/-- doubled centred coordinates of a side of length `n` -/
def coords (n : ℕ) : List ℤ := (List.range n).map (fun j : ℕ => 2 * (j : ℤ) - ((n : ℤ) - 1))

/-- all vertices of the box with side lengths `ns` -/
def verts : List ℕ → List V
  | [] => [[]]
  | n :: ns => (coords n).flatMap (fun x => (verts ns).map (fun v => x :: v))

theorem mem_coords {n : ℕ} {x : ℤ} :
    x ∈ coords n ↔ ∃ j : ℕ, j < n ∧ x = 2 * (j : ℤ) - ((n : ℤ) - 1) := by
  simp [coords, eq_comm]

@[simp] theorem mem_verts_nil {w : V} : w ∈ verts [] ↔ w = [] := by simp [verts]

theorem mem_verts_cons {n : ℕ} {ns : List ℕ} {w : V} :
    w ∈ verts (n :: ns) ↔ ∃ x ∈ coords n, ∃ v ∈ verts ns, w = x :: v := by
  simp [verts, eq_comm]

theorem length_verts : ∀ ns : List ℕ, (verts ns).length = ns.prod
  | [] => rfl
  | n :: ns => by
      have h : ∀ l : List ℤ, (l.flatMap (fun x => (verts ns).map (fun v => x :: v))).length
          = l.length * (verts ns).length := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih => simp [List.flatMap_cons, ih]; ring
      simp [verts, h, coords, length_verts ns]

theorem length_of_mem_verts : ∀ {ns : List ℕ} {w : V}, w ∈ verts ns → w.length = ns.length
  | [], w, h => by simp at h; simp [h]
  | n :: ns, w, h => by
      obtain ⟨x, _, v, hv, rfl⟩ := mem_verts_cons.mp h
      simp [length_of_mem_verts hv]

theorem neg_mem_coords {n : ℕ} {x : ℤ} (h : x ∈ coords n) : -x ∈ coords n := by
  obtain ⟨j, hj, rfl⟩ := mem_coords.mp h
  exact mem_coords.mpr ⟨n - 1 - j, by omega, by omega⟩

theorem neg_mem_verts : ∀ {ns : List ℕ} {w : V}, w ∈ verts ns → neg w ∈ verts ns
  | [], w, h => by simp at h; simp [h]
  | n :: ns, w, h => by
      obtain ⟨x, hx, v, hv, rfl⟩ := mem_verts_cons.mp h
      exact mem_verts_cons.mpr ⟨-x, neg_mem_coords hx, neg v, neg_mem_verts hv, rfl⟩

/-- the excess cost `c` of the box with even sides `es` and odd sides `os` -/
def cost (es os : List ℕ) : ℤ :=
  if es = [] then 1
  else if es = [2] ∧ os.length = 1 then 2
  else (es.length : ℤ) + 2 ^ (es.length - 1) - 1

end GridHP.LM
