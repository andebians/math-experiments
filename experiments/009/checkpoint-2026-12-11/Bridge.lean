import Std

/- Integer core of experiment 009. A mask chooses positions, so repeated
   entries remain distinct. One split of the closing term, followed by
   global scaling by two, adds the old closing term to the doubled list. -/
namespace Bridge

def Mask : List Int → Type
  | [] => Unit
  | _ :: xs => Bool × Mask xs

def weight : (xs : List Int) → Mask xs → Int
  | [], _ => 0
  | x :: xs, (b, t) => (if b then x else 0) + weight xs t

def empty : (xs : List Int) → Mask xs
  | [] => ()
  | _ :: xs => (false, empty xs)

def flip : (xs : List Int) → Mask xs → Mask xs
  | [], _ => ()
  | _ :: xs, (b,t) => (!b, flip xs t)

def Free (xs : List Int) : Prop := ∀ t, weight xs t = 0 → t = empty xs

def Sep (xs : List Int) : Prop :=
  ∀ s t, weight xs s = weight xs t → s = t

def Minimal (xs : List Int) : Prop :=
  xs.sum = 0 ∧ ∀ t, weight xs t = 0 → t = empty xs ∨ t = flip xs (empty xs)

theorem empty_zero (xs : List Int) : weight xs (empty xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weight, empty, ih]

theorem complement (xs : List Int) (t : Mask xs) :
    weight xs t + weight xs (flip xs t) = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,t⟩ := t
    specialize ih t
    cases b <;> simp [weight, flip] <;> omega

theorem involution (xs : List Int) (t : Mask xs) : flip xs (flip xs t) = t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,t⟩ := t
    simp [flip, ih]

theorem minimal_iff (u : Int) (xs : List Int) :
    Minimal (u :: xs) ↔ u + xs.sum = 0 ∧ Free xs := by
  constructor
  · rintro ⟨h,hz⟩
    refine ⟨by simpa using h, ?_⟩
    intro t ht
    have e := hz (false,t) (by simp [weight, ht])
    rcases e with e | e
    · exact congrArg (@Prod.snd Bool (Mask xs)) e
    · have bad : false = true := congrArg (@Prod.fst Bool (Mask xs)) e
      contradiction
  · rintro ⟨h,hz⟩
    refine ⟨by simpa using h, ?_⟩
    rintro ⟨b,t⟩ ht
    cases b
    · left
      have e := hz t (by simpa [weight] using ht)
      rw [e]
      rfl
    · right
      have hc := complement xs t
      simp [weight] at ht
      have e := hz (flip xs t) (by omega)
      rw [← involution xs t, e]
      rfl

def twice (xs : List Int) := xs.map (fun x => 2*x)

def liftMask : (xs : List Int) → Mask xs → Mask (twice xs)
  | [], _ => ()
  | _ :: xs, (b,t) => (b, liftMask xs t)

theorem lift_onto (xs : List Int) (s : Mask (twice xs)) :
    ∃ t, s = liftMask xs t := by
  induction xs with
  | nil => exact ⟨(), rfl⟩
  | cons x xs ih =>
    obtain ⟨b,t⟩ := s
    obtain ⟨v,rfl⟩ := ih t
    exact ⟨(b,v),rfl⟩

theorem lift_empty (xs : List Int) :
    liftMask xs (empty xs) = empty (twice xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (false,liftMask xs (empty xs)) = (false,empty (twice xs))
    rw [ih]

theorem lift_weight (xs : List Int) (t : Mask xs) :
    weight (twice xs) (liftMask xs t) = 2 * weight xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,t⟩ := t
    change weight (2*x :: twice xs) (b,liftMask xs t) = _
    cases b <;> simp [weight, ih] <;> omega


theorem step_sep {u : Int} (odd : u % 2 = 1) {xs : List Int} (h : Sep xs) :
    Sep (u :: twice xs) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ he
  obtain ⟨x,rfl⟩ := lift_onto xs s
  obtain ⟨y,rfl⟩ := lift_onto xs t
  simp only [weight, lift_weight] at he
  have hbc : b = c := by
    cases b <;> cases c <;> simp_all only [if_true, Bool.false_eq_true, if_false] <;> omega
  subst c
  have e := h x y (by omega)
  rw [e]

theorem step_free {u : Int} (odd : u % 2 = 1) {xs : List Int} (h : Free xs) :
    Free (u :: twice xs) := by
  rintro ⟨b,s⟩ he
  obtain ⟨x,rfl⟩ := lift_onto xs s
  cases b <;> simp [weight, lift_weight] at he
  · have e := h x (by omega)
    rw [e, lift_empty]
    rfl
  · omega

def pad (u : Int) (xs : List Int) : Nat → List Int
  | 0 => xs
  | n+1 => u :: twice (pad u xs n)

theorem twice_sum (xs : List Int) : (twice xs).sum = 2 * xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (2*x :: twice xs).sum = _
    simp [ih]
    omega

theorem padding {u : Int} {xs : List Int} (odd : u % 2 = 1)
    (hm : Minimal (u :: xs)) (d : Nat) :
    (pad u xs d).length = xs.length + d ∧ Minimal (u :: pad u xs d) ∧
    (Sep xs → Sep (pad u xs d)) := by
  induction d with
  | zero => exact ⟨rfl,hm,id⟩
  | succ d ih =>
    obtain ⟨hl,hmin,hs⟩ := ih
    obtain ⟨sum,free⟩ := (minimal_iff _ _).mp hmin
    refine ⟨by simp [pad, twice, hl, Nat.add_assoc], (minimal_iff _ _).mpr ⟨?_,step_free odd free⟩,
      fun h => step_sep odd (hs h)⟩
    simp [pad, twice_sum]
    omega


def join : (xs ys : List Int) → Mask xs → Mask ys → Mask (xs ++ ys)
  | [], _, _, r => r
  | _ :: xs, ys, (b,t), r => (b,join xs ys t r)

theorem join_weight (xs ys : List Int) (l : Mask xs) (r : Mask ys) :
    weight (xs ++ ys) (join xs ys l r) = weight xs l + weight ys r := by
  induction xs with
  | nil => simp [join, weight]
  | cons x xs ih =>
    obtain ⟨b,t⟩ := l
    simp [join, weight, ih, Int.add_assoc]

theorem join_inj (xs ys : List Int) (l l' : Mask xs) (r r' : Mask ys)
    (e : join xs ys l r = join xs ys l' r') : l = l' ∧ r = r' := by
  induction xs with
  | nil => exact ⟨rfl,e⟩
  | cons x xs ih =>
    obtain ⟨b,t⟩ := l
    obtain ⟨c,v⟩ := l'
    have bc : b = c := congrArg (@Prod.fst Bool (Mask (xs ++ ys))) e
    have tv := ih t v (congrArg (@Prod.snd Bool (Mask (xs ++ ys))) e)
    rw [bc,tv.1]
    exact ⟨rfl,tv.2⟩

/-- The two cubes share just the pair of empty masks. -/
def Vertex (xs ys : List Int) :=
  {p : Mask xs × Mask ys // p.1 = empty xs ∨ p.2 = empty ys}

def pos {xs ys : List Int} (p : Vertex xs ys) : Int :=
  weight xs p.val.1 - weight ys p.val.2

theorem injective_pos {xs ys : List Int} (hs : Sep (xs ++ ys))
    (p q : Vertex xs ys) (e : pos p = pos q) : p = q := by
  unfold pos at e
  have eq := hs (join xs ys p.val.1 q.val.2) (join xs ys q.val.1 p.val.2)
    (by rw [join_weight, join_weight]; omega)
  have h := join_inj _ _ _ _ _ _ eq
  exact Subtype.ext (Prod.ext h.1 h.2.symm)

def left (xs ys : List Int) : Vertex xs ys :=
  ⟨(flip xs (empty xs),empty ys), Or.inr rfl⟩

def right (xs ys : List Int) : Vertex xs ys :=
  ⟨(empty xs,flip ys (empty ys)), Or.inl rfl⟩

theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

theorem closing {xs ys : List Int} {u : Int} (h : Minimal (u :: (xs ++ ys))) :
    pos (right xs ys) - pos (left xs ys) = u := by
  have hz := ((minimal_iff _ _).mp h).1
  have hx := complement xs (empty xs)
  have hy := complement ys (empty ys)
  simp [pos, right, left, empty_zero] at hx hy ⊢
  rw [sum_append] at hz
  omega


/-- Exactly one bit changes, in the increasing direction. -/
def Step : (xs : List Int) → Mask xs → Mask xs → Prop
  | [], _, _ => False
  | _ :: xs, (b,s), (c,t) =>
    (b = false ∧ c = true ∧ s = t) ∨ (b = c ∧ Step xs s t)

theorem step_diff (xs : List Int) (s t : Mask xs) (h : Step xs s t) :
    weight xs t - weight xs s ∈ xs := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,h⟩
    · simp [weight]
    · have e : weight (x::xs) (b,t) - weight (x::xs) (b,s) =
          weight xs t - weight xs s := by simp [weight]; omega
      rw [e]
      exact List.mem_cons_of_mem x (ih _ _ h)

def Edge {xs ys : List Int} (p q : Vertex xs ys) : Prop :=
  (p.val.2 = q.val.2 ∧ Step xs p.val.1 q.val.1) ∨
  (p.val.1 = q.val.1 ∧ Step ys p.val.2 q.val.2) ∨
  (p = left xs ys ∧ q = right xs ys)

theorem edge_diff {xs ys : List Int} {u : Int} (h : Minimal (u :: (xs ++ ys)))
    (p q : Vertex xs ys) (he : Edge p q) :
    pos q - pos p ∈ u :: (xs ++ ys) ∨ pos p - pos q ∈ u :: (xs ++ ys) := by
  rcases he with ⟨e,st⟩ | ⟨e,st⟩ | ⟨rfl,rfl⟩
  · left
    have eq : pos q - pos p = weight xs q.val.1 - weight xs p.val.1 := by
      unfold pos
      rw [e]
      omega
    rw [eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (step_diff _ _ _ st))
  · right
    have eq : pos p - pos q = weight ys q.val.2 - weight ys p.val.2 := by
      unfold pos
      rw [e]
      omega
    rw [eq]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (step_diff _ _ _ st))
  · left
    rw [closing h]
    simp

theorem placement {u : Int} {xs : List Int} (odd : u % 2 = 1)
    (hm : Minimal (u :: xs)) (hs : Sep xs) (d : Nat)
    (a b : List Int) (split : a ++ b = pad u xs d) :
    (∀ p q : Vertex a b, pos p = pos q → p = q) ∧
    pos (right a b) - pos (left a b) = u ∧
    ∀ p q : Vertex a b, Edge p q →
      pos q - pos p ∈ u :: (a ++ b) ∨ pos p - pos q ∈ u :: (a ++ b) := by
  obtain ⟨_,hm',hsep⟩ := padding odd hm d
  rw [← split] at hm' hsep
  exact ⟨injective_pos (hsep hs),closing hm',edge_diff hm'⟩


/-- Drop the selected entries, retaining their complement in order. -/
def dropMask : (xs : List Int) → Mask xs → List Int
  | [], _ => []
  | x :: xs, (b,t) => if b then dropMask xs t else x :: dropMask xs t

theorem drop_spec (xs : List Int) (t : Mask xs) :
    (dropMask xs t).Sublist xs ∧
    (dropMask xs t).sum + weight xs t = xs.sum ∧
    (t ≠ empty xs → (dropMask xs t).length < xs.length) := by
  induction xs with
  | nil => exact ⟨List.Sublist.refl _,rfl,fun h => False.elim (h rfl)⟩
  | cons x xs ih =>
    obtain ⟨b,t⟩ := t
    obtain ⟨hs,hz,hl⟩ := ih t
    cases b
    · refine ⟨hs.cons₂ x,?_,?_⟩
      · simp [dropMask, weight]
        omega
      · intro h
        have ht : t ≠ empty xs := by
          intro e
          subst t
          exact h rfl
        simpa [dropMask] using hl ht
    · refine ⟨hs.cons x,?_,?_⟩
      · simp [dropMask, weight]
        omega
      · intro _
        simpa [dropMask] using Nat.lt_succ_of_le hs.length_le

theorem shrink (xs : List Int) :
    ∃ ys, ys.Sublist xs ∧ ys.sum = xs.sum ∧ Free ys := by
  by_cases hf : Free xs
  · exact ⟨xs,List.Sublist.refl _,rfl,hf⟩
  · unfold Free at hf
    obtain ⟨t,h⟩ := Classical.not_forall.mp hf
    have hz := Classical.byContradiction (fun hn => h (fun e => False.elim (hn e)))
    have hn : t ≠ empty xs := fun e => h (fun _ => e)
    obtain ⟨hs,he,hl⟩ := drop_spec xs t
    have lt := hl hn
    obtain ⟨ys,sub,eq,free⟩ := shrink (dropMask xs t)
    exact ⟨ys,sub.trans hs,by omega,free⟩
termination_by xs.length

theorem sub_weight {ys xs : List Int} (h : ys.Sublist xs) :
    ∃ t, weight xs t = ys.sum := by
  induction h with
  | slnil => exact ⟨(),rfl⟩
  | cons x _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨(false,t),by simp [weight, ht]⟩
  | cons₂ x _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨(true,t),by simp [weight, ht]⟩

theorem avoid_prefix (ps rs ys : List Int) (sub : ys.Sublist (ps ++ rs))
    (avoid : ∀ z ∈ ps, z ∉ ys) : ys.Sublist rs := by
  induction ps generalizing ys with
  | nil => exact sub
  | cons x ps ih =>
    rw [List.cons_append] at sub
    cases sub with
    | cons _ h => exact ih _ h (fun z hz => avoid z (List.mem_cons_of_mem _ hz))
    | cons₂ _ _ => exact False.elim (avoid x (by simp) (by simp))


theorem join_empty_full (ps rs : List Int) (t : Mask rs)
    (h : join ps rs (empty ps) t = flip (ps ++ rs) (empty (ps ++ rs))) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have bad : false = true := congrArg (@Prod.fst Bool (Mask (ps ++ rs))) h
    contradiction

/-- For any distinguished residual term r there is a shorter minimal
    equation containing r and a doubled term from the positive side. -/
theorem collision {r : Int} {ps qs rs : List Int}
    (hm : Minimal (r :: ((ps ++ qs) ++ rs)))
    (eq : ps.sum = qs.sum) (nonempty : qs ≠ []) :
    ∃ ys, ys.Sublist (twice ps ++ rs) ∧ Minimal (r :: ys) ∧
      (r :: ys).length < (r :: ((ps ++ qs) ++ rs)).length ∧
      ∃ p ∈ ps, 2*p ∈ ys := by
  obtain ⟨ys,sub,sy,hf⟩ := shrink (twice ps ++ rs)
  have sum := ((minimal_iff _ _).mp hm).1
  rw [sum_append,sum_append] at sum
  rw [sum_append,twice_sum] at sy
  refine ⟨ys,sub,(minimal_iff _ _).mpr ⟨by omega,hf⟩,?_,?_⟩
  · have hl := sub.length_le
    have hq : qs.length ≠ 0 := fun h => nonempty (List.length_eq_zero_iff.mp h)
    simp [twice] at hl ⊢
    omega
  · apply Classical.byContradiction
    intro hn
    have avoid : ∀ z ∈ twice ps, z ∉ ys := by
      intro z hz he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact hn ⟨p,hp,he⟩
    obtain ⟨t,ht⟩ := sub_weight (avoid_prefix _ _ _ sub avoid)
    let v := join (ps ++ qs) rs (empty (ps ++ qs)) t
    have hv : weight (r :: ((ps ++ qs) ++ rs)) (true,v) = 0 := by
      simp [weight, v, join_weight, empty_zero, ht]
      omega
    rcases hm.2 (true,v) hv with he | he
    · have bad : true = false := congrArg (@Prod.fst Bool (Mask ((ps ++ qs) ++ rs))) he
      contradiction
    · have h := join_empty_full (ps ++ qs) rs t
        (congrArg (@Prod.snd Bool (Mask ((ps ++ qs) ++ rs))) he)
      exact nonempty (List.append_eq_nil_iff.mp h).2

#print axioms padding
#print axioms placement
#print axioms collision

end Bridge
