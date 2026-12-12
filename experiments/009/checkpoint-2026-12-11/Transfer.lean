import Split
namespace Bridge
variable {U : Units} {k N : Nat}

theorem gap_balance (gb : GraphBound U k N) (l : List Mark)
    (len : l.length ≤ k) (h : Gap U (4^l.length * (4*N)) l)
    (zero : mass val l = 0) : mass red l = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,xs,odd,le,g,z,b⟩ := normalize_gap h zero bad
  have short (s : List Mark) (lt : s.length < (u::xs).length)
      (gs : Gap U (4^l.length * (4*N) / 4) s) (zs : mass val s = 0) :
      mass red s = 0 := by
    have step : 4^(s.length+1) ≤ (4:Nat)^l.length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have m := Nat.mul_le_mul_right (4*N) step
    rw [Nat.pow_succ,Nat.mul_right_comm] at m
    exact gap_balance gb s (by omega) (gs.mono (by omega)) zs
  by_cases hs : Sep (xs.map val)
  · have ok : ∀ v ∈ u.1 :: xs.map val, U.ok v := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show v ∈ (u::xs).map val from hv)
      exact g.ok _ ha
    have hm : Minimal (u.1 :: xs.map val) := by
      apply (minimal_iff _ _).mpr
      exact ⟨z,fun t ht => hs t _ (ht.trans (empty_zero _).symm)⟩
    have bound := generic_bound gb ok odd hm hs (by simp at le ⊢; omega)
    have eq (v : Mark) (hv : v ∈ u::xs) : u.2 = v.2 := by
      apply g.agree u (by simp) v hv
      apply (bound _ (List.mem_cons_self ..) _ (List.mem_map_of_mem (f := val) hv)).mono
      exact Nat.le_mul_of_pos_left _ (by exact Nat.pow_pos (by decide))
    have em : mass red (u::xs) = if u.2 then mass val (u::xs) else 0 := by
      generalize el : u::xs = t at eq ⊢
      clear el
      induction t with
      | nil => simp [mass]
      | cons a t ih =>
        have e := eq a (by simp)
        specialize ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))
        change red a + mass red t = if u.2 then val a + mass val t else 0
        rw [ih]
        unfold red val
        rw [← e]
        split <;> simp
    exact b (by rw [em,z]; simp)
  · unfold Sep at hs
    obtain ⟨s,hh⟩ := Classical.not_forall.mp hs
    obtain ⟨t,hst⟩ := Classical.not_forall.mp hh
    have e := Classical.byContradiction (fun hn => hst (fun he => False.elim (hn he)))
    have ne : s ≠ t := fun he => hst (fun _ => he)
    obtain ⟨p,q,r,m,diff,pos⟩ := split_masks xs s t
    specialize pos ne
    have eq : mass val p = mass val q := by omega
    have dm : Divide (u::xs) p q (u::r) := by
      obtain ⟨mem,ll,tot⟩ := m
      refine ⟨?_,by simp; omega,?_⟩
      · simp only [List.mem_append,List.mem_cons] at mem ⊢; grind
      · intro f
        change f u + mass f xs = _ + (f u + mass f r)
        rw [tot]; omega
    by_cases hq : 0 < q.length
    · exact b (reduce_gap g dm eq hq (by simp) z short)
    · have rev : Divide (u::xs) q p (u::r) := by
        obtain ⟨mem,ll,tot⟩ := dm
        refine ⟨?_,by omega,?_⟩
        · simp only [List.mem_append] at mem ⊢; grind
        · intro f; rw [tot]; omega
      exact b (reduce_gap g rev eq.symm (by omega) (by simp) z short)
termination_by l.length
decreasing_by omega

#print axioms gap_balance
end Bridge

namespace Bridge

theorem chain_bound (l : List Int) (B : Nat) (bp : B > 0)
    (constant : ∀ f : Int → Bool,
      (∀ x ∈ l, ∀ y ∈ l, Near B x y → f x = f y) →
      ∀ x ∈ l, ∀ y ∈ l, f x = f y) :
    ∀ x ∈ l, ∀ y ∈ l, Near (B^l.length) x y := by
  classical
  intro x hx y hy
  let F := fun (i : Nat) (z : Int) => decide (Near (B^i) x z)
  let S := fun i => l.filter (F i)
  have inside (i) : x ∈ S i :=
    List.mem_filter.mpr ⟨hx,decide_eq_true ((near_sign (Or.inl rfl)).mono (Nat.pow_pos bp))⟩
  have inc (i : Nat) : (S i).Sublist (S (i+1)) := by
    have eq : (S (i+1)).filter (F i) = S i := by
      unfold S
      rw [List.filter_filter]
      have he : (fun a => F i a && F (i+1) a) = F i := by
        funext a
        by_cases h : F i a = true
        · have hh : Near (B^i) x a := of_decide_eq_true h
          have ha : F (i+1) a = true :=
            decide_eq_true (hh.mono (Nat.pow_le_pow_right bp (by omega)))
          simp [h,ha]
        · simp [h]
      rw [he]
    exact eq ▸ (List.filter_sublist (l := S (i+1)) (p := F i))
  have stop : ∃ i < l.length, S i = S (i+1) := by
    apply Classical.byContradiction
    intro hn
    have grow (i : Nat) (hi : i ≤ l.length) : i < (S i).length := by
      induction i with
      | zero => exact List.length_pos_of_mem (inside 0)
      | succ i ih =>
        have lt := ih (by omega)
        have le := (inc i).length_le
        have ne : (S i).length ≠ (S (i+1)).length :=
          fun e => hn ⟨i,hi,(inc i).eq_of_length e⟩
        omega
    exact Nat.not_lt_of_ge (List.length_filter_le _ l) (grow l.length (by omega))
  obtain ⟨i,hi,eq⟩ := stop
  have advance (a b : Int) (hb : b ∈ l) (d : Near B a b) (ha : F i a = true) :
      F i b = true := by
    have na : Near (B^i) x a := of_decide_eq_true ha
    have nb : Near (B^(i+1)) x b := by rw [Nat.pow_succ]; exact na.trans d
    have m : b ∈ S (i+1) := List.mem_filter.mpr ⟨hb,decide_eq_true nb⟩
    rw [← eq] at m
    exact (List.mem_filter.mp m).2
  have h := constant (F i) (by
    intro a ha b hb e
    have f := advance a b hb e
    have g := advance b a ha e.symm
    cases h1 : F i a <;> cases h2 : F i b <;> simp_all only [Bool.false_eq_true,forall_const]) x hx y hy
  have ff : F i y = true := h.symm.trans (List.mem_filter.mp (inside i)).2
  have ny : Near (B^i) x y := of_decide_eq_true ff
  exact ny.mono (Nat.pow_le_pow_right bp (by omega))

def mark (f : Int → Bool) (x : Int) : Mark := (x,f x)

theorem mark_val (f : Int → Bool) (l : List Int) : (l.map (mark f)).map val = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

theorem mark_mask (f : Int → Bool) (l : List Int) :
    ∃ t : Mask l, weight l t = mass red (l.map (mark f)) ∧
      (t = empty l → ∀ x ∈ l, f x = false) ∧
      (t = flip l (empty l) → ∀ x ∈ l, f x = true) := by
  induction l with
  | nil => exact ⟨(),rfl,by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨t,e,h,g⟩ := ih
    refine ⟨(f x,t),?_,?_,?_⟩
    · change (if f x then x else 0) + weight l t = red (mark f x) + mass red (l.map (mark f))
      rw [e]; rfl
    · intro he y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact congrArg (@Prod.fst Bool (Mask l)) he
      exact h (congrArg (@Prod.snd Bool (Mask l)) he) y hy
    · intro he y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact congrArg (@Prod.fst Bool (Mask l)) he
      exact g (congrArg (@Prod.snd Bool (Mask l)) he) y hy

theorem graph_to_short {U : Units} {k j N : Nat} (le : j ≤ k) (pos : N > 0)
    (gb : GraphBound U k N) : EqBound U j ((4^j * (4*N))^j) := by
  intro xs len ok hm
  rw [← len]
  apply chain_bound
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  intro f agree
  have h : Gap U (4^(xs.map (mark f)).length * (4*N)) (xs.map (mark f)) := by
    constructor
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact ok _ hx
    · intro a ha b hb e
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      rw [List.length_map] at e
      exact agree x hx y hy e
  have z := gap_balance gb _ (by simpa [len] using le) h (by unfold mass; rw [mark_val]; exact hm.1)
  obtain ⟨t,e,ha,hb⟩ := mark_mask f xs
  intro x hx y hy
  rcases hm.2 t (e.trans z) with a|b
  · exact (ha a x hx).trans (ha a y hy).symm
  exact (hb b x hx).trans (hb b y hy).symm

theorem graph_to_equation {U : Units} {k N : Nat} (pos : N > 0)
    (gb : GraphBound U k N) : EqBound U k ((4^k * (4*N))^k) :=
  graph_to_short (Nat.le_refl k) pos gb

#print axioms graph_to_equation
end Bridge
