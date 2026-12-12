import Converse

namespace Bridge

structure QUnits where
  ok : Rat → Prop
  nz : ∀ q, ok q → q ≠ 0
  neg : ∀ q, ok q → ok (-q)
  two : ∀ q, ok (2*q) ↔ ok q

def QNear (N : Nat) (x y : Rat) : Prop :=
  ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ N ∧ b.natAbs ≤ N ∧
    (a : Rat)*x = (b : Rat)*y

def Den := {d : Int // d ≠ 0}
def proj (d : Den) (x : Int) : Rat := (x : Rat) / (d.val : Rat)

theorem den_nz (d : Den) : (d.val : Rat) ≠ 0 := by
  intro e
  exact d.property (Rat.intCast_inj.mp (e.trans Rat.intCast_zero.symm))

theorem proj_zero (d : Den) : proj d 0 = 0 := by
  unfold proj
  rw [Rat.intCast_zero,Rat.div_def,Rat.zero_mul]

theorem proj_inj (d : Den) {x y : Int} (h : proj d x = proj d y) : x = y := by
  have e := congrArg (fun a : Rat => a * (d.val : Rat)) h
  change (x : Rat) / (d.val : Rat) * (d.val : Rat) =
    (y : Rat) / (d.val : Rat) * (d.val : Rat) at e
  rw [Rat.div_mul_cancel (den_nz d),Rat.div_mul_cancel (den_nz d)] at e
  exact Rat.intCast_inj.mp e

theorem proj_add (d : Den) (x y : Int) : proj d (x+y) = proj d x + proj d y := by
  simp only [proj,Rat.div_def,Rat.intCast_add,Rat.add_mul]

theorem proj_neg (d : Den) (x : Int) : proj d (-x) = -proj d x := by
  simp only [proj,Rat.div_def,Rat.intCast_neg,Rat.neg_mul]

theorem proj_sub (d : Den) (x y : Int) : proj d (x-y) = proj d x - proj d y := by
  rw [Int.sub_eq_add_neg,proj_add,proj_neg,Rat.sub_eq_add_neg]

theorem proj_mul (d : Den) (a x : Int) : proj d (a*x) = (a : Rat)*proj d x := by
  simp only [proj,Rat.div_def,Rat.intCast_mul,Rat.mul_assoc]

theorem proj_near (d : Den) (N : Nat) (x y : Int) :
    QNear N (proj d x) (proj d y) ↔ Near N x y := by
  constructor
  · rintro ⟨a,b,ha,hb,ea,eb,h⟩
    rw [← proj_mul,← proj_mul] at h
    exact ⟨a,b,ha,hb,ea,eb,proj_inj d h⟩
  · rintro ⟨a,b,ha,hb,ea,eb,h⟩
    exact ⟨a,b,ha,hb,ea,eb,by rw [← proj_mul,← proj_mul,h]⟩

def lattice (S : QUnits) (d : Den) : Units where
  ok x := S.ok (proj d x)
  nz x h e := S.nz _ h (by rw [e,proj_zero])
  neg x h := by rw [proj_neg]; exact S.neg _ h
  dbl x h := by rw [proj_mul,Rat.intCast_ofNat]; exact (S.two _).mpr h
  half x h := by rw [proj_mul,Rat.intCast_ofNat] at h; exact (S.two _).mp h

theorem expand_den (x a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    proj ⟨a*b,Int.mul_ne_zero ha hb⟩ (x*b) = proj ⟨a,ha⟩ x := by
  have na := den_nz ⟨a,ha⟩
  change (a : Rat) ≠ 0 at na
  have nz := den_nz ⟨a*b,Int.mul_ne_zero ha hb⟩
  change ((a*b : Int) : Rat) ≠ 0 at nz
  unfold proj
  change ((x*b : Int) : Rat) / ((a*b : Int) : Rat) = (x : Rat) / (a : Rat)
  conv => rhs; rw [← Rat.mul_div_cancel (a := (x : Rat) / (a : Rat)) nz]
  rw [Rat.intCast_mul a b,← Rat.mul_assoc,Rat.div_mul_cancel na,Rat.intCast_mul]

theorem clear_list (xs : List Rat) : ∃ d : Den, ∃ ys : List Int, ys.map (proj d) = xs := by
  induction xs with
  | nil => exact ⟨⟨1,by decide⟩,[],rfl⟩
  | cons x xs ih =>
    obtain ⟨d,ys,hy⟩ := ih
    have h : (x.den : Int) ≠ 0 := by have := x.den_pos; omega
    let D : Den := ⟨(x.den : Int)*d.val,Int.mul_ne_zero h d.property⟩
    refine ⟨D,x.num*d.val :: ys.map (fun y => y*(x.den : Int)),?_⟩
    rw [List.map_cons,List.map_map]
    have he : proj D (x.num*d.val) = x := by
      rw [show proj D (x.num*d.val) = _ from expand_den _ _ _ h d.property]
      exact (Rat.divInt_eq_div _ _).symm.trans (Rat.num_divInt_den x)
    have eq : D = (⟨d.val*(x.den : Int),Int.mul_ne_zero d.property h⟩ : Den) :=
      Subtype.ext (Int.mul_comm _ _)
    rw [he,← hy]
    congr 1
    apply List.map_congr_left
    intro y _
    rw [eq]
    exact expand_den _ _ _ d.property h

theorem proj_sum (d : Den) (xs : List Int) : (xs.map (proj d)).sum = proj d xs.sum := by
  induction xs with
  | nil => exact (proj_zero d).symm
  | cons x xs ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,proj_add]

/-- With a distinguished first term, exclude all nonempty zero subsums
    of the tail. A proper zero subsum containing the head has a nonempty
    complementary zero subsum in the tail. -/
def QMinimal (xs : List Rat) : Prop :=
  xs.sum = 0 ∧ ∀ ys : List Rat, ys.Sublist xs.tail → ys.sum = 0 → ys = []

theorem free_iff (xs : List Int) :
    Free xs ↔ ∀ ys : List Int, ys.Sublist xs → ys.sum = 0 → ys = [] := by
  constructor
  · intro h ys sub z
    induction sub with
    | slnil => rfl
    | cons a sub ih =>
      apply ih _ z
      intro t ht
      have e := h (false,t) (by simp [weight,ht])
      exact congrArg (@Prod.snd Bool _) e
    | cons₂ a sub ih =>
      obtain ⟨t,ht⟩ := sub_weight sub
      have e := h (true,t) (by simp [weight,ht]; exact z)
      have bad : true = false := congrArg (@Prod.fst Bool _) e
      contradiction
  · intro h t ht
    have spec := drop_spec xs (flip xs t)
    have cc := complement xs t
    have e := h _ spec.1 (by omega)
    have len : (dropMask xs (flip xs t)).length = 0 := by rw [e]; rfl
    clear h spec cc e ht
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨b,t⟩ := t
      cases b
      · exact congrArg (fun v : Mask xs => ((false,v) : Bool × Mask xs)) (ih t len)
      · simp [flip,dropMask] at len

theorem proj_min (d : Den) (xs : List Int) (ne : xs ≠ []) :
    QMinimal (xs.map (proj d)) ↔ Minimal xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [minimal_iff,free_iff]
    constructor
    · rintro ⟨hz,h⟩
      rw [proj_sum] at hz
      refine ⟨proj_inj d (hz.trans (proj_zero d).symm),?_⟩
      intro ys sub z
      have e := h _ (sub.map (proj d)) (by rw [proj_sum,z,proj_zero])
      simpa using e
    · rintro ⟨hz,h⟩
      refine ⟨by rw [proj_sum,List.sum_cons,hz,proj_zero],?_⟩
      intro ys sub z
      change ys.Sublist (xs.map (proj d)) at sub
      obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp sub
      rw [proj_sum] at z
      rw [h _ ht (proj_inj d (z.trans (proj_zero d).symm))]
      rfl

end Bridge
