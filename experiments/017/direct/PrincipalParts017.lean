import Alternative017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- A family of representatives which agrees with one rational function modulo
the regular germs. Only the principal parts are prescribed. -/
def solvable : Submodule ℂ (Pt → K) where
  carrier := {u | ∃ f : K, ∀ p : Pt, (valAt p).atLeast (u p - f) 0}
  zero_mem' := ⟨0,fun p => by simp [LocalOrder.atLeast]⟩
  add_mem' := by
    rintro u v ⟨f,h⟩ ⟨g,k⟩
    refine ⟨f+g,fun p => ?_⟩
    rw [Pi.add_apply,add_sub_add_comm]
    exact (valAt p).add (h p) (k p)
  smul_mem' := by
    rintro a u ⟨f,h⟩
    refine ⟨a • f,fun p => ?_⟩
    rw [Pi.smul_apply,← smul_sub]
    exact scale_order p a (h p)

open Classical in
def atOne (p : Pt) : K →ₗ[ℂ] (Pt → K) where
  toFun f q := if q = p then f else 0
  map_add' := by intro x y;ext q;simp;split <;> simp
  map_smul' := by intro a x;ext q;simp

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
@[simp] lemma atOne_here (p : Pt) (f : K) : atOne C p f p = f := by simp [atOne]
omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
@[simp] lemma atOne_away (p q : Pt) (h : q ≠ p) (f : K) : atOne C p f q = 0 := by
  simp [atOne,h]

lemma solvable_single (p : Pt) (u : K) (nu : u ≠ 0) (hu : (valAt p).o u = -1)
    (s : atOne C p u ∈ solvable C) : ∃ f : K, SimplePole f p := by
  obtain ⟨f,h⟩ := s
  have m := h p
  rw [atOne_here] at m
  have nf : f ≠ 0 := by
    intro e
    rw [e,sub_zero] at m
    have := m nu
    omega
  refine ⟨f,nf,?_,?_⟩
  · by_cases e : u-f = 0
    · rwa [← sub_eq_zero.mp e]
    have a := m e
    have b := (valAt p).triangle nu e (by rw [sub_sub_cancel];exact nf)
    rw [sub_sub_cancel] at b
    have c := (valAt p).triangle nf (neg_ne_zero.mpr e)
      (by rw [sub_neg_eq_add,add_sub_cancel];exact nu)
    rw [LocalOrder.neg,sub_neg_eq_add,add_sub_cancel] at c
    omega
  intro q nq
  have k := h q
  rw [atOne_away C p q nq,zero_sub] at k
  simpa only [LocalOrder.neg] using k (neg_ne_zero.mpr nf)

theorem simple_iff_solvable (p : Pt) (u : K) (nu : u ≠ 0) (hu : (valAt p).o u = -1) :
    (∃ f : K, SimplePole f p) ↔ atOne C p u ∈ solvable C := by
  refine ⟨?_,solvable_single C p u nu hu⟩
  rintro ⟨f,h⟩
  obtain ⟨a,ha⟩ := cancel_lead p h.nz (f := u) (fun _ => by rw [hu,h.ord])
  refine ⟨a • f,fun q => ?_⟩
  by_cases e : q = p
  · subst q
    rw [atOne_here]
    rwa [h.ord,neg_add_cancel] at ha
  rw [atOne_away C p q e,zero_sub,← neg_smul]
  exact scale_order q (-a) (fun _ => h.away q e)

def Obstruction (L : (Pt → K) →ₗ[ℂ] ℂ) : Prop :=
  ∀ u ∈ solvable C, L u = 0

theorem obstruction_iff (u : Pt → K) : u ∉ solvable C ↔
    ∃ L : (Pt → K) →ₗ[ℂ] ℂ, Obstruction C L ∧ L u ≠ 0 := by
  constructor
  · intro h
    obtain ⟨L,n,m⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    refine ⟨L,fun v hv => ?_,n⟩
    have k : L v ∈ Submodule.map L (solvable C) := ⟨v,hv,rfl⟩
    rwa [m,Submodule.mem_bot] at k
  rintro ⟨L,h,n⟩ m
  exact n (h u m)
end Geometry017.Direct
