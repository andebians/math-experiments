import Transfer
namespace Bridge

variable {U : Units} {k N : Nat}

theorem short_bound (eb : EqBound U k N)
    {u : Int} {xs : List Int} (ok : ∀ v ∈ u :: xs, U.ok v)
    (odd : u % 2 = 1) (hm : Minimal (u :: xs)) (len : xs.length + 1 ≤ k) :
    ∀ x ∈ u :: xs, ∀ y ∈ u :: xs, Near (4*N) x y := by
  let d := k - (xs.length+1)
  obtain ⟨lh,hp,_⟩ := padding odd hm d
  have bound := eb (u :: pad u xs d) (by simp only [List.length_cons,lh]; unfold d; omega)
    (pad_closed U.ok U.dbl ok d) hp
  have link (v : Int) (hv : v ∈ u :: xs) :
      ∃ w ∈ u :: pad u xs d, Near 2 (2^d*v) w := by
    rcases List.mem_cons.mp hv with e|h
    · subst v
      generalize d = n
      cases n with
      | zero => exact ⟨u,by simp,near_factor (Or.inl (by simp))⟩
      | succ n =>
        refine ⟨_,List.mem_cons_of_mem _ (half_mem u xs n),near_factor (Or.inr ?_)⟩
        rw [Int.pow_succ,Int.mul_comm (2^n) 2,Int.mul_assoc]
    · exact ⟨_,List.mem_cons_of_mem _ (scale_mem h u d),near_factor (Or.inl rfl)⟩
  intro x hx y hy
  obtain ⟨a,ha,ax⟩ := link x hx
  obtain ⟨b,hb,by'⟩ := link y hy
  have e := (ax.trans (bound a ha b hb)).trans by'.symm
  exact (e.shrink (Int.pow_ne_zero (by decide))).mono (by omega)

theorem split_one (xs : List Mark) (t : Mask (xs.map val)) :
    ∃ p q, (∀ x ∈ p ++ q, x ∈ xs) ∧
      xs.length = p.length + q.length ∧
      (∀ f, mass f xs = mass f p + mass f q) ∧
      weight (xs.map val) t = mass val p ∧
      (t ≠ empty (xs.map val) → p.length > 0) := by
  induction xs with
  | nil => exact ⟨[],[],by simp,rfl,by simp [mass],rfl,fun h => False.elim (h rfl)⟩
  | cons x xs ih =>
    obtain ⟨b,t⟩ := t
    obtain ⟨p,q,mem,len,total,eq,ne⟩ := ih t
    have add (f : Mark → Int) (a : List Mark) : mass f (x::a) = f x + mass f a := by simp [mass]
    simp only [List.mem_append] at mem
    cases b
    · refine ⟨p,x::q,?_,by simp; omega,?_,by simp [weight,eq],?_⟩
      · simp only [List.mem_append,List.mem_cons]; grind
      · intro f; rw [add,add,total]; omega
      · intro h
        exact ne (fun e => h (by rw [e]; rfl))
    · refine ⟨x::p,q,?_,by simp; omega,?_,?_,by simp⟩
      · simp only [List.mem_append,List.mem_cons]; grind
      · intro f; rw [add,add,total]; omega
      · rw [add]; simp [weight,eq]

theorem equation_balance (eb : EqBound U k N) (l : List Mark)
    (len : l.length ≤ k) (h : Gap U (4*N) l)
    (zero : mass val l = 0) : mass red l = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,xs,odd,le,g,z,b⟩ := normalize_gap h zero bad
  by_cases hf : Free (xs.map val)
  · have ok : ∀ v ∈ u.1 :: xs.map val, U.ok v := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show v ∈ (u::xs).map val from hv)
      exact g.ok _ ha
    have hm := (minimal_iff u.1 (xs.map val)).mpr ⟨z,hf⟩
    have bound := short_bound eb ok odd hm (by simp at le ⊢; omega)
    have eq (v : Mark) (hv : v ∈ u::xs) : u.2 = v.2 :=
      g.agree u (by simp) v hv (bound _ (List.mem_cons_self ..) _ (List.mem_map_of_mem (f := val) hv))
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
  · unfold Free at hf
    obtain ⟨t,hn⟩ := Classical.not_forall.mp hf
    have hz := Classical.byContradiction (fun h' => hn (fun e => False.elim (h' e)))
    obtain ⟨p,q,mem,ll,tot,e,hp⟩ := split_one xs t
    specialize hp (fun e => hn (fun _ => e))
    have lp : p.length < l.length := by simp at le; omega
    have lq : (u::q).length < l.length := by simp at le ⊢; omega
    have gp := g.sub (s := p) (fun x hx => List.mem_cons_of_mem _ (mem x (List.mem_append_left _ hx)))
    have gq : Gap U (4*N) (u::q) := by
      apply g.sub
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h'
      · simp
      exact List.mem_cons_of_mem _ (mem x (List.mem_append_right _ h'))
    change val u + mass val xs = 0 at z
    rw [tot] at z
    have zp := equation_balance eb p (by omega) gp (by omega)
    have zq := equation_balance eb (u::q) (by omega) gq (by
      change val u + mass val q = 0
      omega)
    change red u + mass red q = 0 at zq
    change red u + mass red xs ≠ 0 at b
    rw [tot] at b
    omega
termination_by l.length
decreasing_by all_goals omega

#print axioms equation_balance
end Bridge
