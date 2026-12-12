import Arcs
namespace Bridge
variable {S : List Nat} {x y : Rat}

theorem unit_mul (hx : Supported S x) (hy : Supported S y) : Supported S (x*y) := by
  induction hy with
  | one => rwa [Rat.mul_one]
  | neg _ ih => rw [Rat.mul_neg]; exact Supported.neg ih
  | times p h hp _ ih => rw [← Rat.mul_assoc]; exact Supported.times p h hp ih
  | divide p h hp _ ih =>
    rw [Rat.div_def,← Rat.mul_assoc,← Rat.div_def]
    exact Supported.divide p h hp ih

theorem unit_inv (hx : Supported S x) : Supported S x⁻¹ := by
  have unique (a b : Rat) (nz : a ≠ 0) (e : b*a = 1) : a⁻¹ = b := by
    have h := congrArg (fun t => t*a⁻¹) e
    dsimp only at h
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ nz,Rat.mul_one,Rat.one_mul] at h
    exact h.symm
  induction hx with
  | one => rw [unique 1 1 (by decide) (Rat.mul_one _)]; exact Supported.one
  | @neg q h ih =>
    rw [unique _ (-q⁻¹) (supported_nz (.neg h)) (by
      rw [Rat.neg_mul,Rat.mul_neg,Rat.inv_mul_cancel _ (supported_nz h)]; decide)]
    exact .neg ih
  | @times q p h hp e ih =>
    have nz : (p : Rat) ≠ 0 := fun v => hp (Rat.natCast_inj.mp v)
    rw [unique _ (q⁻¹ / p) (supported_nz (.times p h hp e)) (by
      rw [Rat.mul_comm q (p : Rat),← Rat.mul_assoc,Rat.div_mul_cancel nz,
        Rat.inv_mul_cancel _ (supported_nz e)])]
    exact .divide p h hp ih
  | @divide q p h hp e ih =>
    have nz : (p : Rat) ≠ 0 := fun v => hp (Rat.natCast_inj.mp v)
    rw [unique _ (q⁻¹ * p) (supported_nz (.divide p h hp e)) (by
      rw [Rat.mul_assoc,Rat.mul_comm (p : Rat),Rat.div_mul_cancel nz,
        Rat.inv_mul_cancel _ (supported_nz e)])]
    exact .times p h hp ih

theorem unit_div (hx : Supported S x) (hy : Supported S y) : Supported S (x/y) := by
  rw [Rat.div_def]; exact unit_mul hx (unit_inv hy)

theorem self_div (nz : y ≠ 0) : y/y = 1 := by
  rw [Rat.div_def,Rat.mul_inv_cancel y nz]

theorem div_one (x : Rat) : x/1 = x := by
  simpa only [Rat.mul_one] using Rat.mul_div_cancel (a := x) (by decide : (1:Rat) ≠ 0)

theorem norm_one {l : List Rat} (h : (1:Rat) ∈ l) : normalized l l := by
  refine ⟨1,h,?_⟩
  have e : (fun z : Rat => z/1) = id := funext div_one
  rw [e,List.map_id]

def subs (α : Type) : List α → List (List α)
  | [] => [[]]
  | a::xs => subs α xs ++ (subs α xs).map (List.cons a)

theorem subs_ok {α : Type} (xs ys : List α) : ys ∈ subs α xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subs]
  | cons a xs ih =>
    rw [subs,List.mem_append]
    constructor
    · rintro (h|h)
      · exact ((ih _).mp h).cons a
      obtain ⟨l,m,rfl⟩ := List.mem_map.mp h
      exact ((ih _).mp m).cons₂ a
    · intro h
      cases h with
      | cons _ s => exact Or.inl ((ih _).mpr s)
      | cons₂ _ s => exact Or.inr (List.mem_map.mpr ⟨_,(ih _).mpr s,rfl⟩)

theorem sum_div (l : List Rat) (d : Rat) :
    (l.map (fun x => x/d)).sum = l.sum / d := by
  induction l with
  | nil => simp [Rat.div_def,Rat.zero_mul]
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons]; simp only [Rat.div_def,Rat.add_mul]

theorem minimal_div {l : List Rat} (h : QMinimal l) (nz : y ≠ 0) :
    QMinimal (l.map (fun x => x/y)) := by
  refine ⟨by rw [sum_div,h.1,Rat.div_def,Rat.zero_mul],?_⟩
  intro s sub z
  rw [show (l.map (fun x => x/y)).tail = l.tail.map (fun x => x/y) by cases l <;> rfl] at sub
  obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp sub
  rw [sum_div] at z
  have e := Rat.div_mul_cancel (a := t.sum) nz
  rw [z,Rat.zero_mul] at e
  rw [h.2 t ht e.symm]
  rfl

def termTest (unit : Rat → Bool) (k : Nat) (l : List Rat) : Bool :=
  decide (l.length = k ∧ 1 ∈ l ∧ (∀ x ∈ l, unit x = true) ∧
    l.sum = 0 ∧ ∀ t ∈ subs Rat l.tail, t.sum = 0 → t = [])

theorem term_correct (h : 2 ∈ S) (unit : Rat → Bool)
    (test : ∀ q, unit q = true ↔ Supported S q) (k : Nat) (l : List Rat) :
    termTest unit k l = true ↔ EqRow (sUnits S h) k l := by
  unfold termTest
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨len,one,ok,z,free⟩
    exact ⟨l,len,fun x hx => (test x).mp (ok x hx),
      ⟨z,fun t sub => free t ((subs_ok _ _).mpr sub)⟩,norm_one one⟩
  · rintro ⟨xs,len,ok,hm,y,hy,rfl⟩
    have uy : Supported S y := ok y hy
    have nz := supported_nz uy
    have m := minimal_div hm nz
    refine ⟨by simpa using len,List.mem_map.mpr ⟨y,hy,self_div nz⟩,?_,m.1,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (test _).mpr (unit_div (ok a ha) uy)
    · intro t sub
      exact m.2 t ((subs_ok _ _).mp sub)

#print axioms term_correct
end Bridge
