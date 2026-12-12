import Bridge

/- Edge recovery for the sparse corner construction. The extra coordinate
   comes first at each recursion. Only the two pole switches are kept. -/
namespace Bridge

def CornerStep : (xs : List Int) → Mask xs → Mask xs → Prop
  | [], _, _ => False
  | _ :: xs, (b,s), (c,t) =>
    (b = false ∧ c = true ∧ s = t ∧ (s = empty xs ∨ s = flip xs (empty xs))) ∨
    (b = c ∧ CornerStep xs s t)

theorem corner_step (xs : List Int) (s t : Mask xs) (h : CornerStep xs s t) :
    Step xs s t := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    rcases h with ⟨hb,hc,he,_⟩ | ⟨e,st⟩
    · exact Or.inl ⟨hb,hc,he⟩
    · exact Or.inr ⟨e,ih s t st⟩

theorem corner_read (xs : List Int) (v : Int) (hv : v ∈ xs) :
    ∃ s t : Mask xs, CornerStep xs s t ∧ weight xs t - weight xs s = v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · exact ⟨(false,empty xs),(true,empty xs),
        Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩, by simp [weight]⟩
    · obtain ⟨s,t,hst,he⟩ := ih h
      exact ⟨(false,s),(false,t),Or.inr ⟨rfl,hst⟩,by simpa [weight] using he⟩

def Sparse {a b : List Int} (p q : Vertex a b) : Prop :=
  (p.val.2 = q.val.2 ∧ CornerStep a p.val.1 q.val.1) ∨
  (p.val.1 = q.val.1 ∧ CornerStep b p.val.2 q.val.2) ∨
  (p = left a b ∧ q = right a b)

theorem sparse_edge {a b : List Int} {p q : Vertex a b} (h : Sparse p q) : Edge p q := by
  rcases h with ⟨e,s⟩ | ⟨e,s⟩ | h
  · exact Or.inl ⟨e,corner_step _ _ _ s⟩
  · exact Or.inr (Or.inl ⟨e,corner_step _ _ _ s⟩)
  · exact Or.inr (Or.inr h)

def Readable (a b : List Int) (v : Int) : Prop :=
  ∃ p q : Vertex a b, Sparse p q ∧ (pos q - pos p = v ∨ pos p - pos q = v)

theorem read_all {a b : List Int} {u : Int} (hm : Minimal (u :: (a ++ b)))
    (v : Int) (hv : v ∈ u :: (a ++ b)) : Readable a b v := by
  rcases List.mem_cons.mp hv with rfl | h
  · exact ⟨left a b,right a b,Or.inr (Or.inr ⟨rfl,rfl⟩),Or.inl (closing hm)⟩
  rcases List.mem_append.mp h with ha | hb
  · obtain ⟨s,t,st,e⟩ := corner_read a v ha
    refine ⟨⟨(s,empty b),Or.inr rfl⟩,⟨(t,empty b),Or.inr rfl⟩,
      Or.inl ⟨rfl,st⟩,Or.inl ?_⟩
    simpa [pos,empty_zero] using e
  · obtain ⟨s,t,st,e⟩ := corner_read b v hb
    refine ⟨⟨(empty a,s),Or.inl rfl⟩,⟨(empty a,t),Or.inl rfl⟩,
      Or.inr (Or.inl ⟨rfl,st⟩),Or.inr ?_⟩
    simp [pos, empty_zero]
    omega

theorem scale_mem {xs : List Int} {v : Int} (hv : v ∈ xs) (u : Int) (d : Nat) :
    2^d * v ∈ pad u xs d := by
  induction d with
  | zero => simpa [pad] using hv
  | succ d ih =>
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨_,ih,by rw [Int.pow_succ, Int.mul_comm (2^d) 2, Int.mul_assoc]⟩


theorem half_mem (u : Int) (xs : List Int) (d : Nat) :
    2^d * u ∈ pad u xs (d+1) := by
  induction d with
  | zero => simp [pad]
  | succ d ih =>
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨_,ih,by rw [Int.pow_succ, Int.mul_comm (2^d) 2, Int.mul_assoc]⟩

theorem pad_closed (U : Int → Prop) (dbl : ∀ x, U x → U (2*x))
    {u : Int} {xs : List Int} (ok : ∀ v ∈ u :: xs, U v) (d : Nat) :
    ∀ v ∈ u :: pad u xs d, U v := by
  induction d with
  | zero => exact ok
  | succ d ih =>
    intro v h
    simp only [pad,twice,List.mem_cons,List.mem_map] at h
    rcases h with rfl | rfl | ⟨x,hx,rfl⟩
    · exact ok _ (by simp)
    · exact ok _ (by simp)
    · exact dbl x (ih x (List.mem_cons_of_mem _ hx))

/-- For any allowed integer set closed under doubling and negation,
    the generic branch gives an injective sparse realization. Each
    original term at the common scale occurs up to sign and factor two. -/
theorem sparse_recovery (U : Int → Prop) (dbl : ∀ x, U x → U (2*x))
    (neg : ∀ x, U x → U (-x))
    {u : Int} {xs : List Int} (ok : ∀ v ∈ u :: xs, U v)
    (odd : u % 2 = 1) (hm : Minimal (u :: xs)) (hs : Sep xs)
    (d : Nat) (a b : List Int) (split : a ++ b = pad u xs d) :
    (∀ p q : Vertex a b, pos p = pos q → p = q) ∧
    (∀ p q : Vertex a b, Sparse p q → U (pos q - pos p)) ∧
    (∀ v ∈ u :: xs, ∃ w, Readable a b w ∧ (2^d*v = w ∨ 2^d*v = 2*w)) := by
  obtain ⟨inj,_,edges⟩ := placement odd hm hs d a b split
  have hp := (padding odd hm d).2.1
  have hc := pad_closed U dbl ok d
  rw [← split] at hp hc
  refine ⟨inj,?_,?_⟩
  · intro p q e
    rcases edges p q (sparse_edge e) with h | h
    · exact hc _ h
    · have hn := neg _ (hc _ h)
      rwa [show -(pos p - pos q) = pos q - pos p by omega] at hn
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · cases d with
      | zero => exact ⟨v,read_all hp v (by simp),Or.inl (by simp)⟩
      | succ d =>
        refine ⟨2^d*v,read_all hp _ (List.mem_cons_of_mem _ ?_),Or.inr ?_⟩
        · rw [split]
          exact half_mem _ _ _
        · rw [Int.pow_succ, Int.mul_comm (2^d) 2, Int.mul_assoc]
    · exact ⟨2^d*v,read_all hp _ (List.mem_cons_of_mem _ (by rw [split]; exact scale_mem h _ _)),Or.inl rfl⟩

#print axioms sparse_recovery

end Bridge
