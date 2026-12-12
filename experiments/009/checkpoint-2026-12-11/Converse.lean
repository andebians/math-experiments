import Routes
namespace Bridge
variable {a b : List Int} {U : Units} {k N : Nat}

def delta (f : Vertex a b → Int) := f (right a b) - f (left a b)
def allEdges (f : Vertex a b → Int) :=
  delta f :: (pool a (f ∘ armA a b) ++ pool b (f ∘ armB a b))

theorem no_loop (xs : List Int) (i j : Mask xs) (h : CornerStep xs i j) : i ≠ j := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    obtain ⟨c,i⟩ := i
    obtain ⟨d,j⟩ := j
    intro eq
    rcases h with ⟨rfl,rfl,_⟩|⟨_,st⟩
    · have bad : false = true := congrArg (@Prod.fst Bool (Mask xs)) eq
      contradiction
    exact ih i j st (congrArg (@Prod.snd Bool (Mask xs)) eq)

theorem classify {p q : Vertex a b} (h : Sparse p q) :
    (∃ i j, CornerStep a i j ∧ p = armA a b i ∧ q = armA a b j) ∨
    (∃ i j, CornerStep b i j ∧ p = armB a b i ∧ q = armB a b j) ∨
    (p = left a b ∧ q = right a b) := by
  rcases h with ⟨e,st⟩|⟨e,st⟩|h
  · have ne := no_loop _ _ _ st
    have hp := p.property
    have hq := q.property
    have emp : p.val.2 = empty b := by grind
    exact Or.inl ⟨_,_,st,Subtype.ext (Prod.ext rfl emp),Subtype.ext (Prod.ext rfl (e.symm.trans emp))⟩
  · have ne := no_loop _ _ _ st
    have hp := p.property
    have hq := q.property
    have emp : p.val.1 = empty a := by grind
    exact Or.inr (Or.inl ⟨_,_,st,Subtype.ext (Prod.ext emp rfl),Subtype.ext (Prod.ext (e.symm.trans emp) rfl)⟩)
  exact Or.inr (Or.inr h)

theorem all_iff (f : Vertex a b → Int) (v : Int) :
    v ∈ allEdges f ↔ ∃ p q, Sparse p q ∧ v = f q - f p := by
  simp only [allEdges,List.mem_cons,List.mem_append,pool_iff]
  constructor
  · rintro (e|⟨i,j,h,e⟩|⟨i,j,h,e⟩)
    · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),e⟩
    · exact ⟨armA a b i,armA a b j,Or.inl ⟨rfl,h⟩,e⟩
    exact ⟨armB a b i,armB a b j,Or.inr (Or.inl ⟨rfl,h⟩),e⟩
  · rintro ⟨p,q,st,e⟩
    rcases classify st with ⟨i,j,h,rfl,rfl⟩|⟨i,j,h,rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨i,j,h,e⟩)
    · exact Or.inr (Or.inr ⟨i,j,h,e⟩)
    exact Or.inl e

def part (c : Int → Bool) (x : Int) := red (mark c x)

theorem route_balance (eb : EqBound U k N) (len : a.length + b.length + 1 = k)
    (f : Vertex a b → Int) (h : ∀ x ∈ allEdges f, U.ok x)
    (c : Int → Bool)
    (agree : ∀ x ∈ allEdges f, ∀ y ∈ allEdges f, Near (4*N) x y → c x = c y)
    (l r : List Int) (hl : Route a (f ∘ armA a b) l) (hr : Route b (f ∘ armB a b) r) :
    part c (delta f) + (l.map (part c)).sum - (r.map (part c)).sum = 0 := by
  obtain ⟨la,ls,lp⟩ := route_spec _ _ _ hl
  obtain ⟨rb,rs,rp⟩ := route_spec _ _ _ hr
  let t := (delta f :: l).map (mark c) ++ (r.map (mark c)).map negM
  have mem (v : Mark) (hv : v ∈ t) :
      ∃ x ∈ allEdges f, (v.1 = x ∨ v.1 = -x) ∧ v.2 = c x := by
    rcases List.mem_append.mp hv with ha|hb
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      refine ⟨x,?_,Or.inl rfl,rfl⟩
      simp only [List.mem_cons,List.mem_append,allEdges] at hx ⊢
      exact hx.imp_right (fun m => Or.inl (lp m))
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,List.mem_cons_of_mem _ (List.mem_append_right _ (rp hx)),Or.inr rfl,rfl⟩
  have g : Gap U (4*N) t := by
    constructor
    · intro v hv
      obtain ⟨x,hx,e,_⟩ := mem _ hv
      rcases e with e|e
      · rw [e]; exact h x hx
      rw [e]; exact U.neg _ (h x hx)
    intro v hv w hw n
    obtain ⟨x,hx,e,xe⟩ := mem _ hv
    obtain ⟨y,hy,d,ye⟩ := mem _ hw
    rw [xe,ye]
    apply agree x hx y hy
    simpa using (((near_sign e).symm.trans n).trans (near_sign d))
  have z : mass val t = 0 := by
    unfold t
    rw [m_append,(m_neg _).1]
    unfold mass
    rw [mark_val,mark_val,List.sum_cons]
    change l.sum = f (left a b) - f (armA a b (empty a)) at ls
    change r.sum = f (right a b) - f (armA a b (empty a)) at rs
    unfold delta
    omega
  have res := equation_balance eb t (by simp [t]; omega) g z
  unfold t at res
  rw [m_append,(m_neg _).2] at res
  unfold mass at res
  rw [List.map_map,List.map_map,List.map_cons,List.sum_cons] at res
  rw [Int.sub_eq_add_neg]
  exact res

end Bridge

namespace Bridge
variable {a b : List Int} {U : Units} {k N : Nat}

theorem monochrome (eb : EqBound U k N) (len : a.length + b.length + 1 = k)
    (f : Vertex a b → Int) (inj : ∀ p q, f p = f q → p = q)
    (h : ∀ x ∈ allEdges f, U.ok x)
    (c : Int → Bool)
    (agree : ∀ x ∈ allEdges f, ∀ y ∈ allEdges f, Near (4*N) x y → c x = c y) :
    ∀ x ∈ allEdges f, ∀ y ∈ allEdges f, c x = c y := by
  obtain ⟨l,hl⟩ := route_exists a (f ∘ armA a b)
  obtain ⟨r,hr⟩ := route_exists b (f ∘ armB a b)
  have bal := route_balance eb len f h c agree
  have base := bal l r hl hr
  obtain ⟨A,az,atop,ae⟩ := integrate a (f ∘ armA a b) (part c) (l.map (part c)).sum (by
    intro t ht; have e := bal t r ht hr; omega)
  obtain ⟨B,bz,btop,be⟩ := integrate b (f ∘ armB a b) (part c) (r.map (part c)).sum (by
    intro t ht; have e := bal l t hl ht; omega)
  let g := fun p : Vertex a b => A p.val.1 + B p.val.2
  have de (p q : Vertex a b) (e : Sparse p q) :
      g q - g p = part c (f q - f p) := by
    rcases classify e with ⟨i,j,st,rfl,rfl⟩|⟨i,j,st,rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [g,armA,bz] using ae i j st
    · simpa [g,armB,az] using be i j st
    change A (empty a) + B (top b) - (A (top a) + B (empty b)) = part c (delta f)
    omega
  let m := fun p => f p - g p
  have sep : Separate g m := by
    intro p q he hm
    unfold m at hm
    exact inj p q (by omega)
  have grid : ∀ p q, Sparse p q → g p = g q ∨ m p = m q := by
    intro p q e
    have d := de p q e
    unfold m
    cases hc : c (f q - f p) <;> simp [part,red,mark,hc] at d <;> omega
  have choice := sparse_prime a b g m sep grid
  rcases choice with all | all
  · have off (x : Int) (hx : x ∈ allEdges f) : c x = false := by
      have nz := U.nz x (h x hx)
      obtain ⟨p,q,e,rfl⟩ := (all_iff _ _).mp hx
      have d := de p q e
      have eq := all p q
      cases hc : c (f q - f p) with
      | false => rfl
      | true => simp [part,red,mark,hc] at d; omega
    exact fun x hx y hy => (off x hx).trans (off y hy).symm
  · have onE (x : Int) (hx : x ∈ allEdges f) : c x = true := by
      have nz := U.nz x (h x hx)
      obtain ⟨p,q,e,rfl⟩ := (all_iff _ _).mp hx
      have d := de p q e
      have eq := all p q
      unfold m at eq
      cases hc : c (f q - f p) with
      | true => rfl
      | false => simp [part,red,mark,hc] at d; omega
    exact fun x hx y hy => (onE x hx).trans (onE y hy).symm

def edgeCount (k : Nat) : Nat := 3*2^(k/2-1) + 3*2^((k-1)/2-1) - 3

theorem equation_to_graph (hk : 3 ≤ k) (pos : N > 0)
    (eb : EqBound U k N) : GraphBound U k ((4*N)^edgeCount k) := by
  intro a b la lb f inj ok p q r s ep er
  have h (x : Int) (hx : x ∈ allEdges f) : U.ok x := by
    obtain ⟨i,j,e,rfl⟩ := (all_iff f x).mp hx
    exact ok i j e
  have size : (allEdges f).length = edgeCount k := by
    have l := pool_length a (f ∘ armA a b) (by omega)
    have r' := pool_length b (f ∘ armB a b) (by omega)
    rw [la] at l
    rw [lb] at r'
    simp only [allEdges,List.length_cons,List.length_append,edgeCount]
    omega
  rw [← size]
  exact chain_bound (allEdges f) (4*N) (by omega) (monochrome eb (by omega) f inj h)
    _ ((all_iff _ _).mpr ⟨p,q,ep,rfl⟩) _ ((all_iff _ _).mpr ⟨r,s,er,rfl⟩)

theorem height_equivalence (U : Units) (k : Nat) (hk : 3 ≤ k) :
    (∃ N > 0, EqBound U k N) ↔ (∃ M > 0, GraphBound U k M) := by
  constructor
  · rintro ⟨N,h,e⟩
    exact ⟨_,Nat.pow_pos (by omega),equation_to_graph hk h e⟩
  · rintro ⟨M,h,g⟩
    exact ⟨_,Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)),graph_to_equation h g⟩

#print axioms equation_to_graph
#print axioms height_equivalence
end Bridge
