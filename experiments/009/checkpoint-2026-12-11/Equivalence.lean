import Rational

namespace Bridge
variable {S : QUnits} {k N : Nat}

def QEqBound (S : QUnits) (k N : Nat) : Prop :=
  ∀ xs : List Rat, xs.length = k → (∀ x ∈ xs, S.ok x) → QMinimal xs →
    ∀ x ∈ xs, ∀ y ∈ xs, QNear N x y

def QGraphBound (S : QUnits) (k N : Nat) : Prop :=
  ∀ (a b : List Int), a.length = k/2 → b.length = (k-1)/2 →
    ∀ f : Vertex a b → Rat, (∀ p q, f p = f q → p = q) →
    (∀ p q, Sparse p q → S.ok (f q - f p)) →
    ∀ p q r s, Sparse p q → Sparse r s → QNear N (f q - f p) (f s - f r)

theorem equation_lattices (hk : 1 ≤ k) :
    QEqBound S k N ↔ ∀ d, EqBound (lattice S d) k N := by
  constructor
  · intro h d xs len ok hm x hx y hy
    have ne : xs ≠ [] := by intro e; rw [e] at len; simp at len; omega
    apply (proj_near d N x y).mp
    apply h (xs.map (proj d)) (by simpa using len) _ ((proj_min d xs ne).mpr hm)
      _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact ok v hv
  · intro h xs len ok hm x hx y hy
    obtain ⟨d,ys,rfl⟩ := clear_list xs
    rw [List.length_map] at len
    have ne : ys ≠ [] := by intro e; rw [e] at len; simp at len; omega
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    exact (proj_near d N v w).mpr (h d ys len
      (fun z hz => ok _ (List.mem_map_of_mem hz)) ((proj_min d ys ne).mp hm) v hv w hw)

theorem cover_cube (xs : List Int) (f : Mask xs → Rat) :
    ∃ l : List Rat, ∀ i, f i ∈ l := by
  induction xs with
  | nil => exact ⟨[f ()],fun i => List.mem_cons_self ..⟩
  | cons x xs ih =>
    obtain ⟨l,hl⟩ := ih (fun i => f (false,i))
    obtain ⟨r,hr⟩ := ih (fun i => f (true,i))
    refine ⟨l++r,?_⟩
    rintro ⟨c,i⟩
    cases c
    · exact List.mem_append_left _ (hl i)
    exact List.mem_append_right _ (hr i)

theorem clear_graph {a b : List Int} (f : Vertex a b → Rat) :
    ∃ d : Den, ∃ g : Vertex a b → Int, ∀ p, proj d (g p) = f p := by
  obtain ⟨l,hl⟩ := cover_cube a (f ∘ armA a b)
  obtain ⟨r,hr⟩ := cover_cube b (f ∘ armB a b)
  obtain ⟨d,z,hz⟩ := clear_list (l++r)
  have lift (p : Vertex a b) : ∃ x : Int, proj d x = f p := by
    have mem : f p ∈ z.map (proj d) := by
      rw [hz]
      rcases p.property with e|e
      · have eq : p = armB a b p.val.2 := Subtype.ext (Prod.ext e rfl)
        rw [eq]
        exact List.mem_append_right _ (hr _)
      have eq : p = armA a b p.val.1 := Subtype.ext (Prod.ext rfl e)
      rw [eq]
      exact List.mem_append_left _ (hl _)
    obtain ⟨x,_,he⟩ := List.mem_map.mp mem
    exact ⟨x,he⟩
  exact ⟨d,fun p => Classical.choose (lift p),fun p => Classical.choose_spec (lift p)⟩

theorem graph_lattices :
    QGraphBound S k N ↔ ∀ d, GraphBound (lattice S d) k N := by
  constructor
  · intro h d a b la lb g inj good p q r s ep er
    have hq := h a b la lb (fun i => proj d (g i))
      (fun i j e => inj i j (proj_inj d e))
      (fun i j e => by rw [← proj_sub]; exact good i j e) p q r s ep er
    rw [← proj_sub,← proj_sub] at hq
    exact (proj_near d _ _ _).mp hq
  · intro h a b la lb f inj good p q r s ep er
    obtain ⟨d,g,e⟩ := clear_graph f
    have gi : ∀ i j, g i = g j → i = j := by
      intro i j eq
      exact inj i j (by rw [← e i,← e j,eq])
    have gg : ∀ i j, Sparse i j → (lattice S d).ok (g j - g i) := by
      intro i j he
      change S.ok (proj d (g j - g i))
      rw [proj_sub,e,e]
      exact good _ _ he
    have near := (proj_near d _ _ _).mpr (h d a b la lb g gi gg p q r s ep er)
    rw [proj_sub,proj_sub,e,e,e,e] at near
    exact near

theorem rational_graph_to_equation (hk : 3 ≤ k) (pos : N > 0)
    (g : QGraphBound S k N) : QEqBound S k ((4^k * (4*N))^k) :=
  (equation_lattices (k := k) (by omega)).mpr (fun d => graph_to_equation pos (graph_lattices.mp g d))

theorem rational_equation_to_graph (hk : 3 ≤ k) (pos : N > 0)
    (e : QEqBound S k N) : QGraphBound S k ((4*N)^edgeCount k) :=
  graph_lattices.mpr (fun d => equation_to_graph hk pos ((equation_lattices (k := k) (by omega)).mp e d))

theorem rational_equivalence (S : QUnits) (k : Nat) (hk : 3 ≤ k) :
    (∃ N > 0, QEqBound S k N) ↔ (∃ M > 0, QGraphBound S k M) := by
  constructor
  · rintro ⟨N,h,e⟩
    exact ⟨_,Nat.pow_pos (by omega),rational_equation_to_graph hk h e⟩
  · rintro ⟨M,h,g⟩
    exact ⟨_,Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)),
      rational_graph_to_equation hk h g⟩

#print axioms rational_graph_to_equation
#print axioms rational_equation_to_graph
#print axioms rational_equivalence
end Bridge
