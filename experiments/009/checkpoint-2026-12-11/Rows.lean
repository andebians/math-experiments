import Palette
namespace Bridge

abbrev Rows := List (List Rat)
abbrev Arcs (k : Nat) := List (Nodes k × Nodes k)

def CompleteArcs {k : Nat} (E : Arcs k) : Prop :=
  ∀ p q, (p,q) ∈ E ↔ Sparse p q

def differences {k : Nat} (E : Arcs k) (f : Nodes k → Rat) :=
  E.map (fun e => f e.2 - f e.1)

def normalized (xs row : List Rat) : Prop :=
  ∃ y ∈ xs, row = xs.map (fun x => x/y)

def EqRow (S : QUnits) (k : Nat) (row : List Rat) : Prop :=
  ∃ xs : List Rat, xs.length = k ∧ (∀ x ∈ xs, S.ok x) ∧ QMinimal xs ∧ normalized xs row

def GraphRow (S : QUnits) {k : Nat} (E : Arcs k) (row : List Rat) : Prop :=
  ∃ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) ∧
    (∀ p q, Sparse p q → S.ok (f q - f p)) ∧ normalized (differences E f) row

/-- At least one normalization of each original object must be supplied. -/
def EqInput (S : QUnits) (k : Nat) (L : Rows) : Prop :=
  ∀ xs : List Rat, xs.length = k → (∀ x ∈ xs, S.ok x) → QMinimal xs →
    ∃ row ∈ L, normalized xs row

def GraphInput (S : QUnits) {k : Nat} (E : Arcs k) (L : Rows) : Prop :=
  ∀ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) →
    (∀ p q, Sparse p q → S.ok (f q - f p)) →
    ∃ row ∈ L, normalized (differences E f) row

def ratios (L : Rows) : List Rat :=
  L.flatMap fun l => l.flatMap fun x => l.map (fun y => x/y)

theorem ratio_cancel (x y z : Rat) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x/z)/(y/z) = x/y := by
  have nz : y/z ≠ 0 := by
    intro e
    have h := Rat.div_mul_cancel (a := y) hz
    rw [e,Rat.zero_mul] at h
    exact hy h.symm
  have eq : x/y * (y/z) = x/z := by
    rw [Rat.div_def y z,← Rat.mul_assoc,Rat.div_mul_cancel hy,Rat.div_def x z]
  exact (congrArg (fun t => t/(y/z)) eq.symm).trans (Rat.mul_div_cancel nz)

theorem ratios_cover {xs : List Rat} {L : Rows} (h : ∃ row ∈ L, normalized xs row)
    (nz : ∀ x ∈ xs, x ≠ 0) (x : Rat) (hx : x ∈ xs) (y : Rat) (hy : y ∈ xs) :
    x/y ∈ ratios L := by
  obtain ⟨_,hl,z,hz,rfl⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨_,hl,List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hx,List.mem_map.mpr
    ⟨_,List.mem_map_of_mem hy,?_⟩⟩⟩
  exact ratio_cancel x y z (nz _ hy) (nz _ hz)

def words (l : List Rat) : Nat → Rows
  | 0 => [[]]
  | n+1 => l.flatMap (fun x => (words l n).map (List.cons x))

theorem words_cover {row l : List Rat} {n : Nat}
    (size : row.length = n) (sub : row ⊆ l) : row ∈ words l n := by
  subst n
  induction row with
  | nil => exact List.mem_cons_self ..
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨x,sub (by simp),List.mem_map.mpr
      ⟨xs,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),rfl⟩⟩

theorem diff_mem {k : Nat} {E : Arcs k} (he : CompleteArcs E) (f : Nodes k → Rat) (x : Rat) :
    x ∈ differences E f ↔ ∃ p q, Sparse p q ∧ x = f q - f p := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,m,rfl⟩ := List.mem_map.mp h
    exact ⟨p,q,(he p q).mp m,rfl⟩
  · rintro ⟨p,q,e,rfl⟩
    exact List.mem_map.mpr ⟨(p,q),(he p q).mpr e,rfl⟩

def toTerms (k : Nat) (L : Rows) := words (graphListToTerms k (ratios L)) k
def toGraph {k : Nat} (E : Arcs k) (L : Rows) := words (termListToGraph k (ratios L)) E.length

theorem candidates (S : QUnits) {k : Nat} (hk : 3 ≤ k) {E : Arcs k}
    (he : CompleteArcs E) (L : Rows) :
    (GraphInput S E L → ∀ row, EqRow S k row → row ∈ toTerms k L) ∧
    (EqInput S k L → ∀ row, GraphRow S E row → row ∈ toGraph E L) := by
  obtain ⟨ge,eg⟩ := list_transfers S k hk (ratios L)
  constructor
  · intro g
    have gc : GraphCover S k (ratios L) := by
      intro f inj ok p q r s e h
      apply ratios_cover (g f inj ok) _
      · exact (diff_mem he f _).mpr ⟨p,q,e,rfl⟩
      · exact (diff_mem he f _).mpr ⟨r,s,h,rfl⟩
      intro x hx
      obtain ⟨i,j,st,rfl⟩ := (diff_mem he f _).mp hx
      exact S.nz _ (ok _ _ st)
    rintro _ ⟨xs,len,ok,hm,y,hy,rfl⟩
    apply words_cover (by simpa using len)
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ge gc xs len ok hm x hx y hy
  · intro e
    have ec : EqCover S k (ratios L) := by
      intro xs len ok hm
      exact ratios_cover (e xs len ok hm) (fun x hx => S.nz _ (ok x hx))
    rintro _ ⟨f,inj,ok,y,hy,rfl⟩
    apply words_cover (by simp [differences])
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨p,q,st,rfl⟩ := (diff_mem he f _).mp hx
    obtain ⟨r,s,sr,rfl⟩ := (diff_mem he f _).mp hy
    exact eg ec f inj ok p q r s st sr

#print axioms candidates
end Bridge
