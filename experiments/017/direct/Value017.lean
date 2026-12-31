import PlaneChart017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

structure Value (p : Pt) (x : K) (c : ℂ) : Prop where
  reg : (valAt p).atLeast x 0
  modP : (valAt p).atLeast (x-constants C c) 1

lemma value_scalar (p : Pt) (c : ℂ) : Value p (constants C c) c :=
  ⟨(actual_mem (smooth_dvr C) p _).mp (scalar_stalk p c),by simp [LocalOrder.atLeast]⟩

lemma value_of_regular (p : Pt) {x : K} (h : (valAt p).atLeast x 0) : ∃ c, Value p x c := by
  obtain ⟨c,m⟩ := actual_residue (smooth_dvr C) p x ((actual_mem (smooth_dvr C) p _).mpr h)
  exact ⟨c,h,m⟩

variable {p : ClosedPt C} {x y : C.left.functionField} {a b : ℂ}
lemma value_zero (h : (valAt p).atLeast x 1) : Value p x 0 :=
  ⟨fun n => le_trans (by decide : (0:ℤ) ≤ 1) (h n),by simpa using h⟩

lemma Value.add (h : Value p x a) (k : Value p y b) : Value p (x+y) (a+b) := by
  refine ⟨(valAt p).add h.reg k.reg,?_⟩
  rw [map_add,add_sub_add_comm]
  exact (valAt p).add h.modP k.modP

lemma Value.sub (h : Value p x a) (k : Value p y b) : Value p (x-y) (a-b) := by
  refine ⟨?_,?_⟩
  · rw [sub_eq_add_neg]
    exact (valAt p).add h.reg (fun n => by rw [LocalOrder.neg];exact k.reg (neg_ne_zero.mp n))
  rw [map_sub,sub_sub_sub_comm]
  exact positive_sub p h.modP k.modP

lemma Value.mul (h : Value p x a) (k : Value p y b) : Value p (x*y) (a*b) := by
  refine ⟨(valAt p).mul h.reg k.reg,?_⟩
  rw [map_mul,show x*y-constants C a*constants C b =
    (x-constants C a)*y+constants C a*(y-constants C b) by ring]
  exact (valAt p).add ((valAt p).mul h.modP k.reg)
    ((valAt p).mul (value_scalar p a).reg k.modP)

lemma Value.pow (h : Value p x a) (n : ℕ) : Value p (x^n) (a^n) := by
  induction n with
  | zero => simpa using value_scalar p 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Value.unique (h : Value p x a) (k : Value p x b) : a = b := by
  apply sub_eq_zero.mp
  apply scalar_positive p
  rw [map_sub]
  have t := positive_sub p k.modP h.modP
  rwa [sub_sub_sub_cancel_left] at t

lemma Value.unit (h : Value p x a) (na : a ≠ 0) : x ≠ 0 ∧ (valAt p).o x = 0 := by
  have k : ¬ (valAt p).atLeast x 1 := fun m => na (h.unique (value_zero m))
  unfold LocalOrder.atLeast at k
  push Not at k
  have := h.reg k.1
  exact ⟨k.1,by omega⟩
end Geometry017.Direct
