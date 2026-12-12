import Fixed
namespace Bridge

def integers (N : Nat) : List Int :=
  (List.range (2*N+1)).map (fun i : Nat => (i : Int) - N)

def palette (N : Nat) : List Rat :=
  ((integers N).filter (· != 0)).flatMap fun a : Int => (integers N).map fun b : Int => (b : Rat) / (a : Rat)

theorem in_box {N : Nat} {a : Int} (h : a.natAbs ≤ N) : a ∈ integers N := by
  apply List.mem_map.mpr
  exact ⟨(a+N).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem cast_nz {a : Int} (h : a ≠ 0) : (a : Rat) ≠ 0 :=
  fun e => h (Rat.intCast_inj.mp (e.trans Rat.intCast_zero.symm))

theorem in_palette {x y : Rat} {N : Nat} (h : QNear N x y) (hy : y ≠ 0) :
    x / y ∈ palette N := by
  obtain ⟨a,b,ha,_,ea,eb,e⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_filter.mpr ⟨in_box ea,by simp [ha]⟩,List.mem_map.mpr ⟨b,in_box eb,?_⟩⟩
  have eq : (a : Rat)*(x/y) = (b : Rat) := by
    rw [Rat.div_def,← Rat.mul_assoc,e,Rat.mul_assoc,Rat.mul_inv_cancel _ hy,Rat.mul_one]
  rw [← eq,Rat.mul_comm (a : Rat),Rat.mul_div_cancel (cast_nz ha)]

def cost (q : Rat) := q.num.natAbs + q.den
def limit (l : List Rat) := 1 + (l.map cost).sum

theorem cost_le {q : Rat} {l : List Rat} (h : q ∈ l) : cost q ≤ limit l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [limit]; omega
    · specialize ih h
      simp [limit] at ih ⊢
      omega

theorem from_palette {x y : Rat} {l : List Rat} (h : x/y ∈ l) (hx : x ≠ 0) (hy : y ≠ 0) :
    QNear (limit l) x y := by
  let q := x/y
  have nz : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  have eq : (q.den : Rat)*q = (q.num : Rat) := by
    have he := Rat.num_divInt_den q
    rw [Rat.divInt_eq_div] at he
    have m := Rat.div_mul_cancel (a := (q.num : Rat)) (cast_nz nz)
    rw [he,Rat.intCast_natCast] at m
    exact (Rat.mul_comm _ _).trans m
  have e : ((q.den : Int) : Rat)*x = (q.num : Rat)*y := by
    rw [Rat.intCast_natCast,← eq,Rat.mul_assoc]
    unfold q
    rw [Rat.div_mul_cancel hy]
  have nb : q.num ≠ 0 := by
    intro z
    rw [z,Rat.intCast_zero,Rat.zero_mul,Rat.mul_comm] at e
    have r := Rat.mul_div_cancel (a := x) (cast_nz nz)
    rw [e,Rat.div_def,Rat.zero_mul] at r
    exact hx r.symm
  have le : q.num.natAbs + q.den ≤ limit l := cost_le h
  exact ⟨_,_,nz,nb,by omega,by omega,e⟩

def EqCover (S : QUnits) (k : Nat) (l : List Rat) : Prop :=
  ∀ xs : List Rat, xs.length = k → (∀ x ∈ xs, S.ok x) → QMinimal xs →
    ∀ x ∈ xs, ∀ y ∈ xs, x/y ∈ l

def GraphCover (S : QUnits) (k : Nat) (l : List Rat) : Prop :=
  ∀ f : Nodes k → Rat, (∀ p q, f p = f q → p = q) →
    (∀ p q, Sparse p q → S.ok (f q - f p)) →
    ∀ p q r s, Sparse p q → Sparse r s → (f q - f p)/(f s - f r) ∈ l

def graphListToTerms (k : Nat) (l : List Rat) : List Rat :=
  palette ((4^k * (4*limit l))^k)

def termListToGraph (k : Nat) (l : List Rat) : List Rat :=
  palette ((4*limit l)^edgeCount k)

theorem list_transfers (S : QUnits) (k : Nat) (hk : 3 ≤ k) (l : List Rat) :
    (GraphCover S k l → EqCover S k (graphListToTerms k l)) ∧
    (EqCover S k l → GraphCover S k (termListToGraph k l)) := by
  have pos : limit l > 0 := by unfold limit; omega
  constructor
  · intro gc
    have gb : FixedBound S k (limit l) := by
      intro f inj ok p q r s e g
      exact from_palette (gc f inj ok p q r s e g) (S.nz _ (ok _ _ e)) (S.nz _ (ok _ _ g))
    have eb := rational_graph_to_equation hk pos (fixed_iff.mp gb)
    intro xs len ok hm x hx y hy
    exact in_palette (eb xs len ok hm x hx y hy) (S.nz _ (ok _ hy))
  · intro ec
    have eb : QEqBound S k (limit l) := by
      intro xs len ok hm x hx y hy
      exact from_palette (ec xs len ok hm x hx y hy) (S.nz _ (ok _ hx)) (S.nz _ (ok _ hy))
    have gb := fixed_iff.mpr (rational_equation_to_graph hk pos eb)
    intro f inj ok p q r s e g
    exact in_palette (gb f inj ok p q r s e g) (S.nz _ (ok _ _ g))

#print axioms list_transfers
end Bridge
