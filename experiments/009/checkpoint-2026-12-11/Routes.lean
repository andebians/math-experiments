import Corners
import Balance

namespace Bridge
def layer {x : Int} {xs : List Int} (f : Mask (x::xs) → Int) (b : Bool) : Mask xs → Int :=
  fun i => f (b,i)

def sw {x : Int} {xs : List Int} (f : Mask (x::xs) → Int) (i : Mask xs) :=
  f (true,i) - f (false,i)

def ends {α : Type} (xs : List Int) (a b : α) : List α :=
  if xs = [] then [a] else [a,b]

theorem ends_mem {α : Type} {xs : List Int} {a b : α} (h : xs = [] → a = b) (v : α) :
    v ∈ ends xs a b ↔ v = a ∨ v = b := by
  by_cases e : xs = []
  · simp [ends,e,h e]
  simp [ends,e]

def pool : (xs : List Int) → (Mask xs → Int) → List Int
  | [], _ => []
  | _ :: xs, f => ends xs (sw f (empty xs)) (sw f (top xs)) ++
    (pool xs (layer f false) ++ pool xs (layer f true))

def Route : (xs : List Int) → (Mask xs → Int) → List Int → Prop
  | [], _, l => l = []
  | _ :: xs, f, l =>
    (∃ t, Route xs (layer f false) t ∧ l = sw f (top xs) :: t) ∨
    (∃ t, Route xs (layer f true) t ∧ l = sw f (empty xs) :: t)

theorem pool_length (xs : List Int) (f : Mask xs → Int) (ne : xs.length > 0) :
    (pool xs f).length + 2 = 3 * 2^(xs.length-1) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h := ih (layer f false) (by simp)
      have g := ih (layer f true) (by simp)
      rw [pool,List.length_append,List.length_append]
      rw [show (ends (y::ys) (sw f (empty (y::ys))) (sw f (top (y::ys)))).length = 2 by rfl]
      simp only [List.length_cons,Nat.add_sub_cancel] at h g ⊢
      rw [Nat.pow_succ]
      omega

theorem pool_parts {x : Int} {xs : List Int} (f : Mask (x::xs) → Int) (v : Int) :
    v ∈ pool (x::xs) f ↔ v = sw f (empty xs) ∨ v = sw f (top xs) ∨
    v ∈ pool xs (layer f false) ∨ v ∈ pool xs (layer f true) := by
  rw [pool,List.mem_append,List.mem_append,ends_mem (by intro e; subst xs; rfl),or_assoc]

theorem pool_iff (xs : List Int) (f : Mask xs → Int) (v : Int) :
    v ∈ pool xs f ↔ ∃ i j, CornerStep xs i j ∧ v = f j - f i := by
  induction xs with
  | nil => simp [pool,CornerStep]
  | cons x xs ih =>
    simp only [pool_parts,ih]
    constructor
    · rintro (e|e|⟨i,j,h,e⟩|⟨i,j,h,e⟩)
      · exact ⟨(false,empty xs),(true,empty xs),Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩,e⟩
      · exact ⟨(false,top xs),(true,top xs),Or.inl ⟨rfl,rfl,rfl,Or.inr rfl⟩,e⟩
      · exact ⟨(false,i),(false,j),Or.inr ⟨rfl,h⟩,e⟩
      · exact ⟨(true,i),(true,j),Or.inr ⟨rfl,h⟩,e⟩
    · rintro ⟨⟨b,i⟩,⟨c,j⟩,h,e⟩
      rcases h with ⟨rfl,rfl,rfl,h'⟩ | ⟨rfl,h'⟩
      · rcases h' with rfl|rfl
        · exact Or.inl e
        exact Or.inr (Or.inl e)
      · right; right
        cases b
        · exact Or.inl ⟨i,j,h',e⟩
        exact Or.inr ⟨i,j,h',e⟩

theorem route_exists (xs : List Int) (f : Mask xs → Int) : ∃ l, Route xs f l := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨t,ht⟩ := ih (layer f false)
    exact ⟨_,Or.inl ⟨t,ht,rfl⟩⟩

theorem route_spec (xs : List Int) (f : Mask xs → Int) (l : List Int) (h : Route xs f l) :
    l.length = xs.length ∧ l.sum = f (top xs) - f (empty xs) ∧ l ⊆ pool xs f := by
  induction xs generalizing l with
  | nil => change l = [] at h; subst l; exact ⟨rfl,by simp [top,empty,flip],List.Subset.refl _⟩
  | cons x xs ih =>
    rcases h with ⟨t,h,rfl⟩|⟨t,h,rfl⟩
    · obtain ⟨le,e,sub⟩ := ih _ _ h
      refine ⟨by simp [le],?_,?_⟩
      · rw [List.sum_cons,e]
        change sw f (top xs) + _ = f (true,top xs) - f (false,empty xs)
        unfold sw layer; omega
      · intro v hv
        simp only [pool_parts,List.mem_cons] at hv ⊢
        grind
    · obtain ⟨le,e,sub⟩ := ih _ _ h
      refine ⟨by simp [le],?_,?_⟩
      · rw [List.sum_cons,e]
        change sw f (empty xs) + _ = f (true,top xs) - f (false,empty xs)
        unfold sw layer; omega
      · intro v hv
        simp only [pool_parts,List.mem_cons] at hv ⊢
        grind

theorem integrate (xs : List Int) (f : Mask xs → Int) (w : Int → Int) (z : Int)
    (h : ∀ l, Route xs f l → (l.map w).sum = z) :
    ∃ g : Mask xs → Int, g (empty xs) = 0 ∧ g (top xs) = z ∧
      ∀ i j, CornerStep xs i j → g j - g i = w (f j - f i) := by
  induction xs generalizing z with
  | nil => exact ⟨fun _ => 0,rfl,h [] rfl,fun _ _ e => False.elim e⟩
  | cons x xs ih =>
    obtain ⟨a,az,aEnd,ae⟩ := ih (layer f false) (z-w (sw f (top xs))) (by
      intro l hl
      have e := h _ (Or.inl ⟨l,hl,rfl⟩)
      rw [List.map_cons,List.sum_cons] at e
      omega)
    obtain ⟨b,bz,bt,be⟩ := ih (layer f true) (z-w (sw f (empty xs))) (by
      intro l hl
      have e := h _ (Or.inr ⟨l,hl,rfl⟩)
      rw [List.map_cons,List.sum_cons] at e
      omega)
    let g : Mask (x::xs) → Int := fun p => if p.1 then b p.2 + w (sw f (empty xs)) else a p.2
    refine ⟨g,az,?_,?_⟩
    · change b (top xs) + w (sw f (empty xs)) = z
      omega
    rintro ⟨c,i⟩ ⟨d,j⟩ st
    rcases st with ⟨rfl,rfl,rfl,hi⟩|⟨rfl,hi⟩
    · change b i + w (sw f (empty xs)) - a i = w (sw f i)
      rcases hi with rfl|e
      · omega
      · change i = top xs at e
        rw [e]; omega
    · cases c
      · exact ae _ _ hi
      · change b j + w (sw f (empty xs)) - (b i + w (sw f (empty xs))) =
          w (layer f true j - layer f true i)
        have e := be _ _ hi
        omega

end Bridge
