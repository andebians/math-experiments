import Independent017
import Heights017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma zeros_le_poles (f : K) (nf : f ≠ 0) :
    ∑ p ∈ (principalOnCurve C f).support, zeros f p ≤
    ∑ p ∈ (principalOnCurve C f).support, poles f p := by
  classical
  let T := (principalOnCurve C f).support
  let S := T.filter (fun p => 0 < (valAt p).o f)
  let w := zeros f
  have wf (p) (m : p ∈ S) : (valAt p).o f = (w p:ℤ) :=
    (Int.toNat_of_nonneg (Finset.mem_filter.mp m).2.le).symm
  choose b nb own other using fun i : Slots S w =>
    jet_basis S w i.1.val i.1.property i.2.val
  have h := count_powers f nf b nb (independent_powers S w f nf wf b nb own other)
  have e : Fintype.card (Slots S w) = ∑ p ∈ T, w p := by
    rw [show Fintype.card (Slots S w) = ∑ i : S, w i.val by
      simp only [Slots,Fintype.card_sigma,Fintype.card_fin]]
    have eq : ∑ i : S, w i.val = ∑ p ∈ S, w p := Finset.sum_attach S w
    rw [eq]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p m u
    have k : ¬ 0 < (valAt p).o f := fun hp => u (Finset.mem_filter.mpr ⟨m,hp⟩)
    unfold w zeros
    omega
  rw [e] at h
  exact h

theorem principal_degree (C : Model) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] : PrincipalDegree C := by
  classical
  intro f nf
  have h := zeros_le_poles (C := C) f nf
  have k := zeros_le_poles (C := C) f⁻¹ (inv_ne_zero nf)
  have inv (p : ClosedPt C) : (valAt p).o f⁻¹ = -(valAt p).o f := LocalOrder.invO _ nf
  have e : (principalOnCurve C f⁻¹).support = (principalOnCurve C f).support := by
    ext p
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    change (valAt p).o f⁻¹ ≠ 0 ↔ (valAt p).o f ≠ 0
    rw [inv,neg_ne_zero]
  rw [e] at k
  simp only [zeros,poles,inv,neg_neg] at k
  have eq := le_antisymm h k
  have decomp (p : ClosedPt C) : principalOnCurve C f p =
      (zeros f p:ℤ) - (poles f p:ℤ) := by
    change (valAt p).o f = _
    unfold zeros poles
    omega
  calc
    _ = ∑ p ∈ (principalOnCurve C f).support, ((zeros f p:ℤ) - (poles f p:ℤ)) :=
      Finset.sum_congr rfl (fun p _ => decomp p)
    _ = 0 := by rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,eq,sub_self]
end Geometry017.Direct
