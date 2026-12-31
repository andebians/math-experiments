import Sole017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def obstructionMap (p : Pt) : K →ₗ[ℂ] ((Pt → K) ⧸ solvable C) :=
  (solvable C).mkQ.comp (atOne C p)

def gapRank (p : Pt) : Cardinal := Module.rank ℂ (LinearMap.range (obstructionMap p))

lemma obstruction_kernel (p : Pt) (u : K) :
    obstructionMap p u = 0 ↔ atOne C p u ∈ solvable C :=
  Submodule.Quotient.mk_eq_zero (solvable C)

lemma rank_one_multiple {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (L : V →ₗ[ℂ] W) (g : Module.rank ℂ (LinearMap.range L) ≤ 1)
    {u : V} (n : L u ≠ 0) (v : V) : ∃ a : ℂ, L (v-a • u) = 0 := by
  let r : LinearMap.range L := ⟨L u,u,rfl⟩
  have nr : r ≠ 0 := fun e => n (congrArg Subtype.val e)
  have : Nontrivial (LinearMap.range L) := ⟨r,0,nr⟩
  have pos : 0 < Module.rank ℂ (LinearMap.range L) := rank_pos_iff_nontrivial.mpr this
  have one := g.eq_or_lt.resolve_right (fun h => pos.ne (Cardinal.lt_one_iff.mp h).symm)
  obtain ⟨w,_,hw⟩ := rank_eq_one_iff.mp one
  obtain ⟨a,ha⟩ := hw r
  obtain ⟨b,hb⟩ := hw ⟨L v,v,rfl⟩
  have na : a ≠ 0 := fun e => nr (by rw [← ha,e,zero_smul])
  have k : (b/a) • r = (⟨L v,v,rfl⟩ : LinearMap.range L) := by
    rw [← ha,smul_smul,div_mul_cancel₀ _ na,hb]
  refine ⟨b/a,?_⟩
  rw [map_sub,L.map_smul,sub_eq_zero]
  exact (congrArg Subtype.val k).symm

lemma pole_of_correction (p : Pt) (u : K) (nu : u ≠ 0) (ou : (valAt p).o u = -1)
    (n : ℕ) (hn : 2 ≤ n) (a : ℂ) (sol : atOne C p (u^n-a • u) ∈ solvable C) :
    ∃ f : K, Sole p n f := by
  obtain ⟨f,h⟩ := sol
  have k := h p
  rw [atOne_here] at k
  let L := valAt p
  have d : L.atLeast (u^n-f) (-1) := by
    have b : L.atLeast (u^n-a • u-f) (-1) := fun m => le_trans (by decide : (-1:ℤ) ≤ 0) (k m)
    have z := L.add b (scale_order p a (show L.atLeast u (-1) from fun _ => ou.ge))
    rwa [show u^n-a • u-f+a • u = u^n-f by abel] at z
  have ord : L.o (u^n) = -(n:ℤ) := by rw [ord_power nu,ou,mul_neg_one]
  have nn := pow_ne_zero n nu
  have nf : f ≠ 0 := by
    intro z
    rw [z,sub_zero] at d
    have := d nn
    omega
  refine ⟨f,nf,?_,?_⟩
  · change L.o f = _
    by_cases e : u^n-f = 0
    · rwa [← sub_eq_zero.mp e]
    have a := d e
    have b := L.triangle nn e (by rw [sub_sub_cancel];exact nf)
    rw [sub_sub_cancel] at b
    have c := L.triangle nf (neg_ne_zero.mpr e)
      (by rw [sub_neg_eq_add,add_sub_cancel];exact nn)
    rw [L.neg,sub_neg_eq_add,add_sub_cancel] at c
    omega
  intro q ne m
  have t := h q
  rw [atOne_away C p q ne,zero_sub] at t
  simpa only [LocalOrder.neg] using t (neg_ne_zero.mpr m)

theorem small_gap_poles (p : Pt) (g : gapRank p ≤ 1) (no : ¬ HasSimplePole C)
    (n : ℕ) (hn : 2 ≤ n) : ∃ f : K, Sole p n f := by
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  have o : (valAt p).o t⁻¹ = -1 := by rw [LocalOrder.invO _ nt,ot]
  have h : obstructionMap p t⁻¹ ≠ 0 := by
    intro z
    obtain ⟨x,m⟩ := solvable_single C p _ (inv_ne_zero nt) o ((obstruction_kernel p _).mp z)
    exact no ⟨x,p,m⟩
  obtain ⟨a,k⟩ := rank_one_multiple (obstructionMap p) g h ((t⁻¹)^n)
  exact pole_of_correction p _ (inv_ne_zero nt) o n hn a ((obstruction_kernel p _).mp k)
end Geometry017.Direct
