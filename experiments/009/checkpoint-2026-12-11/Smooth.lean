import Filters
namespace Bridge

/-- Elementary divisor definition of primality for a finite list. -/
def Primes (S : List Nat) : Prop :=
  ∀ p ∈ S, 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

inductive Smooth (S : List Nat) : Nat → Prop
  | one : Smooth S 1
  | mul {n p} : Smooth S n → p ∈ S → Smooth S (n*p)

variable {S : List Nat} {n m : Nat}

theorem Smooth.pos (h : Smooth S n) (ps : Primes S) : 0 < n := by
  induction h with
  | one => decide
  | mul _ hp ih => exact Nat.mul_pos ih (Nat.lt_trans (by decide) (ps _ hp).1)

theorem Smooth.factor (h : Smooth S n) (ps : Primes S) (d : m ∣ n) : Smooth S m := by
  induction h generalizing m with
  | one =>
    have := Nat.le_of_dvd (by decide) d
    have := Nat.pos_of_dvd_of_pos d (by decide)
    rw [show m = 1 by omega]
    exact .one
  | @mul n p _ hp ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp d
    rcases (ps p hp).2 b hb with e|e
    · rw [e,Nat.mul_one]; exact ih ha
    rw [e]; exact .mul (ih ha) hp

def smoothTest (S : List Nat) : Nat → Nat → Bool
  | 0, n => n == 1
  | fuel+1, n => (n == 1) || S.any (fun p =>
      decide (1 < p ∧ p ∣ n) && smoothTest S fuel (n/p))

theorem smooth_sound (S : List Nat) (fuel n : Nat) (h : smoothTest S fuel n = true) :
    Smooth S n := by
  induction fuel generalizing n with
  | zero => simp [smoothTest] at h; rw [h]; exact .one
  | succ fuel ih =>
    simp only [smoothTest,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|⟨p,hp,⟨_,d⟩,e⟩
    · exact .one
    have a := Smooth.mul (ih _ e) hp
    rwa [Nat.div_mul_cancel d] at a

theorem smooth_complete (ps : Primes S) (h : Smooth S n) (fuel : Nat)
    (le : n ≤ fuel) : smoothTest S fuel n = true := by
  induction h generalizing fuel with
  | one => cases fuel <;> simp [smoothTest]
  | @mul n p hn hp ih =>
    have pp := (ps p hp).1
    have pn := hn.pos ps
    have pl := Nat.div_lt_self (Nat.mul_pos pn (show 0 < p by omega)) pp
    have eq := Nat.mul_div_cancel n (show 0 < p by omega)
    rw [eq] at pl
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [smoothTest,Bool.or_eq_true,List.any_eq_true,
        Bool.and_eq_true,decide_eq_true_eq]
      exact Or.inr ⟨p,hp,⟨pp,Nat.dvd_mul_left _ _⟩,by rw [eq]; exact ih _ (by omega)⟩

theorem raw_fraction {q : Rat} (h : Supported S q) :
    ∃ a b : Int, Smooth S a.natAbs ∧ Smooth S b.natAbs ∧ q = Rat.divInt a b := by
  induction h with
  | one =>
    exact ⟨1,1,.one,.one,by rw [Rat.divInt_eq_div,Rat.intCast_one,div_one]⟩
  | neg _ ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := ih
    exact ⟨-a,b,by rwa [Int.natAbs_neg],hb,Rat.neg_divInt _ _⟩
  | times p hp _ _ ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := ih
    have eq : (p : Rat) = Rat.divInt (p : Int) 1 := by
      rw [Rat.divInt_eq_div,Rat.intCast_one,div_one,Rat.intCast_natCast]
    exact ⟨a*p,b,by rw [Int.natAbs_mul,Int.natAbs_natCast]; exact .mul ha hp,hb,
      by rw [eq,Rat.divInt_mul_divInt,Int.mul_one]⟩
  | @divide q p hp _ _ ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := ih
    have eq : (p : Rat)⁻¹ = Rat.divInt 1 (p : Int) := by
      rw [Rat.divInt_eq_div,Rat.intCast_one,Rat.intCast_natCast,Rat.div_def,Rat.one_mul]
    exact ⟨a,b*p,ha,by rw [Int.natAbs_mul,Int.natAbs_natCast]; exact .mul hb hp,
      by rw [Rat.div_def,eq,Rat.divInt_mul_divInt,Int.mul_one]⟩

theorem reduced_fraction (ps : Primes S) {q : Rat} (h : Supported S q) :
    Smooth S q.num.natAbs ∧ Smooth S q.den := by
  obtain ⟨a,b,ha,hb,e⟩ := raw_fraction h
  have nz : (q.den : Int) ≠ 0 := by have := q.den_pos; omega
  have bn : b ≠ 0 := Int.natAbs_ne_zero.mp (Nat.ne_of_gt (hb.pos ps))
  have eq := (Rat.divInt_eq_divInt_iff nz bn).mp ((Rat.num_divInt_den q).trans e)
  have m := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at m
  constructor
  · apply ha.factor ps
    apply q.reduced.dvd_of_dvd_mul_right
    rw [← m]
    exact Nat.dvd_mul_right _ _
  · apply hb.factor ps
    apply q.reduced.symm.dvd_of_dvd_mul_left
    rw [m]
    exact Nat.dvd_mul_left _ _

theorem int_supported (ps : Primes S) (x : Int) (h : Smooth S x.natAbs) :
    Supported S (x : Rat) := by
  have nat (m : Nat) (hm : Smooth S m) : Supported S (m : Rat) := by
    induction hm with
    | one => exact .one
    | mul _ hp ih =>
      rw [Rat.natCast_mul]
      exact .times _ hp (by have := (ps _ hp).1; omega) ih
  have hx : Supported S ((x.natAbs : Int) : Rat) := by
    rw [Rat.intCast_natCast]; exact nat _ h
  rcases Int.natAbs_eq_natAbs_iff.mp (show x.natAbs = (x.natAbs : Int).natAbs by omega) with e|e
  · exact (congrArg (fun i : Int => Supported S (i : Rat)) e).mpr hx
  · have hn := Supported.neg hx
    rw [← Rat.intCast_neg,← e] at hn
    exact hn

def unitTest (S : List Nat) (q : Rat) : Bool :=
  smoothTest S q.num.natAbs q.num.natAbs && smoothTest S q.den q.den

theorem unit_correct (ps : Primes S) (q : Rat) : unitTest S q = true ↔ Supported S q := by
  rw [unitTest,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    have u := int_supported ps q.num (smooth_sound _ _ _ a)
    have v := int_supported ps (q.den : Int) (by rw [Int.natAbs_natCast]; exact smooth_sound _ _ _ b)
    have r := unit_div u v
    rwa [← Rat.divInt_eq_div,Rat.num_divInt_den] at r
  · intro h
    obtain ⟨a,b⟩ := reduced_fraction ps h
    exact ⟨smooth_complete ps a _ (by omega),smooth_complete ps b _ (by omega)⟩

theorem exact_S_unit_transfers (S : List Nat) (ps : Primes S) (h : 2 ∈ S)
    (k : Nat) (hk : 3 ≤ k) (L : Rows) :
    (GraphInput (sUnits S h) (arcs k) L →
      ∀ row, row ∈ solveTerms (unitTest S) k L ↔ EqRow (sUnits S h) k row) ∧
    (EqInput (sUnits S h) k L →
      ∀ row, row ∈ solveGraph (unitTest S) k L ↔ GraphRow (sUnits S h) (arcs k) row) :=
  exact_transfers S h _ (unit_correct ps) k hk L

#print axioms unit_correct
#print axioms exact_S_unit_transfers
end Bridge
