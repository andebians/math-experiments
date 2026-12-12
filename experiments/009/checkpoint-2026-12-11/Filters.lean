import Decode
namespace Bridge

def graphTest (unit : Rat → Bool) (k : Nat) (l : List Rat) : Bool :=
  let f := readGraph k l
  decide (1 ∈ l ∧ (∀ x ∈ l, unit x = true) ∧ differences (arcs k) f = l ∧
    ∀ p ∈ nodes k, ∀ q ∈ nodes k, f p = f q → p = q)

theorem shift (x y z : Rat) : (x-z) - (y-z) = x-y := by
  apply Rat.add_right_cancel (y-z)
  rw [glue,Rat.sub_eq_add_neg (x-z) (y-z),Rat.add_assoc,Rat.neg_add_cancel,Rat.add_zero]

theorem sub_div (x y z : Rat) : x/z - y/z = (x-y)/z := by
  simp only [Rat.sub_eq_add_neg,Rat.div_def,Rat.add_mul,Rat.neg_mul]

theorem graph_correct {S : List Nat} (h : 2 ∈ S) (unit : Rat → Bool)
    (test : ∀ q, unit q = true ↔ Supported S q) (k : Nat) (l : List Rat) :
    graphTest unit k l = true ↔ GraphRow (sUnits S h) (arcs k) l := by
  unfold graphTest
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨one,ok,eq,inj⟩
    refine ⟨readGraph k l,fun p q => inj p (nodes_all _) q (nodes_all _),?_,?_⟩
    · intro p q e
      apply (test _).mp
      apply ok
      have m := (diff_mem (arcs_complete k) (readGraph k l) _).mpr ⟨p,q,e,rfl⟩
      rw [eq] at m
      exact m
    rw [eq]
    exact norm_one one
  · rintro ⟨f,inj,ok,y,hy,rfl⟩
    have allowed (x) (hx : x ∈ differences (arcs k) f) : Supported S x := by
      obtain ⟨p,q,e,rfl⟩ := (diff_mem (arcs_complete k) f _).mp hx
      exact ok p q e
    have uy := allowed y hy
    have nz := supported_nz uy
    let g := fun p => f p / y
    have eq : (differences (arcs k) f).map (fun x => x/y) = differences (arcs k) g := by
      unfold differences
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      exact (sub_div _ _ _).symm
    refine ⟨List.mem_map.mpr ⟨y,hy,self_div nz⟩,?_,?_,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact (test _).mpr (unit_div (allowed _ hx) uy)
    · rw [eq]
      unfold differences at *
      apply List.map_congr_left
      intro e _
      change readGraph k (differences (arcs k) g) e.2 - readGraph k (differences (arcs k) g) e.1 = _
      rw [read_graph,read_graph,shift]
    · intro p _ q _ same
      rw [eq,read_graph,read_graph,Rat.sub_eq_add_neg,Rat.sub_eq_add_neg] at same
      have eg := Rat.add_right_cancel _ same
      apply inj
      unfold g at eg
      rw [← Rat.div_mul_cancel (a := f p) nz,eg,Rat.div_mul_cancel nz]

def solveTerms (unit : Rat → Bool) (k : Nat) (L : Rows) :=
  (toTerms k L).filter (termTest unit k)

def solveGraph (unit : Rat → Bool) (k : Nat) (L : Rows) :=
  (toGraph (arcs k) L).filter (graphTest unit k)

/-- Exact output as membership equivalence. Duplicates are harmless.
    The only parameter external to the reduction is a unit membership test. -/
theorem exact_transfers (S : List Nat) (h : 2 ∈ S) (unit : Rat → Bool)
    (test : ∀ q, unit q = true ↔ Supported S q) (k : Nat) (hk : 3 ≤ k) (L : Rows) :
    (GraphInput (sUnits S h) (arcs k) L →
      ∀ row, row ∈ solveTerms unit k L ↔ EqRow (sUnits S h) k row) ∧
    (EqInput (sUnits S h) k L →
      ∀ row, row ∈ solveGraph unit k L ↔ GraphRow (sUnits S h) (arcs k) row) := by
  obtain ⟨a,b⟩ := finite_transfers S h k hk L
  constructor
  · intro input row
    rw [solveTerms,List.mem_filter,term_correct h unit test]
    exact ⟨And.right,fun e => ⟨a input row e,e⟩⟩
  · intro input row
    rw [solveGraph,List.mem_filter,graph_correct h unit test]
    exact ⟨And.right,fun e => ⟨b input row e,e⟩⟩

#print axioms exact_transfers
end Bridge
