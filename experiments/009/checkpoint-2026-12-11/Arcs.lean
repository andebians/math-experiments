import Rows
namespace Bridge

def liftPair {x : Int} {xs : List Int} (b : Bool) (p : Mask xs × Mask xs) :
    Mask (x::xs) × Mask (x::xs) := ((b,p.1),(b,p.2))

def switches : (xs : List Int) → List (Mask xs × Mask xs)
  | [] => []
  | x::xs =>
    ends (α := Mask (x::xs) × Mask (x::xs)) xs ((false,empty xs),(true,empty xs)) ((false,top xs),(true,top xs)) ++
    ((switches xs).map (liftPair (x := x) (xs := xs) false) ++
     (switches xs).map (liftPair (x := x) (xs := xs) true))

theorem switches_ok (xs : List Int) (i j : Mask xs) :
    (i,j) ∈ switches xs ↔ CornerStep xs i j := by
  induction xs with
  | nil => simp [switches,CornerStep]
  | cons x xs ih =>
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    constructor
    · intro h
      rw [switches,List.mem_append,List.mem_append,ends_mem (by intro e; subst xs; rfl),or_assoc] at h
      rcases h with e|e|h|h
      · cases e; exact Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩
      · cases e; exact Or.inl ⟨rfl,rfl,rfl,Or.inr rfl⟩
      · obtain ⟨⟨s,t⟩,hs,e⟩ := List.mem_map.mp h
        cases e
        exact Or.inr ⟨rfl,(ih _ _).mp hs⟩
      · obtain ⟨⟨s,t⟩,hs,e⟩ := List.mem_map.mp h
        cases e
        exact Or.inr ⟨rfl,(ih _ _).mp hs⟩
    · intro h
      rw [switches,List.mem_append,List.mem_append,ends_mem (by intro e; subst xs; rfl),or_assoc]
      rcases h with ⟨rfl,rfl,rfl,h⟩|⟨rfl,h⟩
      · rcases h with rfl|rfl
        · exact Or.inl rfl
        exact Or.inr (Or.inl rfl)
      · right; right
        cases a
        · exact Or.inl (List.mem_map.mpr ⟨(i,j),(ih _ _).mpr h,rfl⟩)
        exact Or.inr (List.mem_map.mpr ⟨(i,j),(ih _ _).mpr h,rfl⟩)

def arcs (k : Nat) : Arcs k :=
  (left (A k) (B k),right (A k) (B k)) ::
  ((switches (A k)).map (fun e => (armA (A k) (B k) e.1,armA (A k) (B k) e.2)) ++
   (switches (B k)).map (fun e => (armB (A k) (B k) e.1,armB (A k) (B k) e.2)))

theorem switch_count (xs : List Int) (ne : xs.length > 0) :
    (switches xs).length + 2 = 3 * 2^(xs.length-1) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      specialize ih (by simp)
      rw [switches,List.length_append,List.length_append,List.length_map,List.length_map]
      simp only [ends,List.cons_ne_nil,if_false,List.length_cons,List.length_nil,Nat.add_sub_cancel] at ih ⊢
      rw [Nat.pow_succ]
      omega

theorem arcs_count (k : Nat) (hk : k ≥ 3) : (arcs k).length = edgeCount k := by
  have la : (A k).length = k/2 := by simp [A]
  have lb : (B k).length = (k-1)/2 := by simp [B]
  have ea := switch_count (A k) (by omega)
  have eb := switch_count (B k) (by omega)
  rw [la] at ea
  rw [lb] at eb
  simp only [arcs,List.length_cons,List.length_append,List.length_map,edgeCount]
  omega

theorem arcs_complete (k : Nat) : CompleteArcs (arcs k) := by
  intro p q
  simp only [arcs,List.mem_cons,List.mem_append]
  constructor
  · rintro (e|h|h)
    · cases e; exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨⟨i,j⟩,hs,e⟩ := List.mem_map.mp h
      cases e
      exact Or.inl ⟨rfl,(switches_ok _ _ _).mp hs⟩
    obtain ⟨⟨i,j⟩,hs,e⟩ := List.mem_map.mp h
    cases e
    exact Or.inr (Or.inl ⟨rfl,(switches_ok _ _ _).mp hs⟩)
  · intro h
    rcases classify h with ⟨i,j,e,rfl,rfl⟩|⟨i,j,e,rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨(i,j),(switches_ok _ _ _).mpr e,rfl⟩))
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨(i,j),(switches_ok _ _ _).mpr e,rfl⟩))
    exact Or.inl rfl

theorem finite_transfers (S : List Nat) (h : 2 ∈ S) (k : Nat) (hk : 3 ≤ k) (L : Rows) :
    (GraphInput (sUnits S h) (arcs k) L →
      ∀ row, EqRow (sUnits S h) k row → row ∈ toTerms k L) ∧
    (EqInput (sUnits S h) k L →
      ∀ row, GraphRow (sUnits S h) (arcs k) row → row ∈ toGraph (arcs k) L) :=
  candidates _ hk (arcs_complete k) L

#print axioms finite_transfers
end Bridge
