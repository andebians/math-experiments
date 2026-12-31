import Unbounded017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma strict_count (v : Pt) (only : ∀ f : K, Away v f → ∃ c, constants C c = f)
    {ι : Type} [Fintype ι] (f : K) (nf : f ≠ 0) (ofv : (valAt v).o f = -1)
    (b : ι → K) (nb : ∀ i, b i ≠ 0)
    (li : ∀ N : ℕ, LinearIndependent ℂ (fun i : Fin N × ι => f^i.1.val * b i.2)) :
    Fintype.card ι < ∑ p ∈ (principalOnCurve C f).support, poles f p := by
  classical
  let S := (principalOnCurve C f).support
  let T := S ∪ Finset.univ.biUnion (fun i => (principalOnCurve C (b i)).support)
  let B := fun p : Pt => ∑ i, poles (b i) p
  let N := (∑ p ∈ T, B p) + 2
  let E := fun p : Pt => B p + N * poles f p
  have sub : S ⊆ T := Finset.subset_union_left
  have out (p) (h : p ∉ T) : E p = 0 := by
    have e (i) : poles (b i) p = 0 := by
      unfold poles
      rw [outside_order (f := b i) (p := p) (fun m => h
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)))]
      simp
    have k : poles f p = 0 := by
      unfold poles
      rw [outside_order (f := f) (p := p) (fun m => h (sub m))]
      simp
    simp [E,B,k,e]
  have ok (i : Fin N × ι) : boundedBy E (f^i.1.val*b i.2) := by
    intro p _
    rw [LocalOrder.product _ (pow_ne_zero _ nf) (nb _),ord_power nf]
    have k : poles (b i.2) p ≤ B p := Finset.single_le_sum
      (f := fun j => poles (b j) p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have l : -(poles f p:ℤ) ≤ (valAt p).o f := by unfold poles;omega
    have u := mul_le_mul_of_nonneg_left l (Int.natCast_nonneg i.1.val)
    have v := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr i.1.isLt.le)
      (Int.natCast_nonneg (poles f p))
    rw [mul_neg] at u
    unfold E
    push_cast
    unfold poles at k
    omega
  have mv : v ∈ T := sub (Finsupp.mem_support_iff.mpr
    (show (valAt v).o f ≠ 0 by rw [ofv];decide))
  let F := fun p => if p = v then 0 else E p
  have le := except_count v only _ (li N) (T.erase v) (Finset.notMem_erase _ _) F
    (fun p m => by
      by_cases e : p = v
      · simp [F,e]
      simp [F,e,out p (fun u => m (Finset.mem_erase.mpr ⟨e,u⟩))])
    (fun i p ne => by simpa [F,ne] using ok i p)
  have sm : ∑ p ∈ T.erase v, F p = ∑ p ∈ T.erase v, E p :=
    Finset.sum_congr rfl (fun p m => if_neg (Finset.mem_erase.mp m).1)
  rw [sm] at le
  have big : N ≤ E v := by simp [E,poles,ofv]
  have step := Finset.sum_erase_add _ E mv
  have le' : N * Fintype.card ι + N ≤ (∑ p ∈ T, E p)+1 := by
    rw [Fintype.card_prod,Fintype.card_fin] at le
    omega
  have total : ∑ p ∈ S, poles f p = ∑ p ∈ T, poles f p := by
    apply Finset.sum_subset sub
    intro p _ h
    simp [poles,outside_order (f := f) (p := p) h]
  simp only [E,Finset.sum_add_distrib,← Finset.mul_sum,← total] at le'
  change Fintype.card ι < ∑ p ∈ S, poles f p
  by_contra! h
  have t := Nat.mul_le_mul_left N h
  have en : N = (∑ p ∈ T,B p)+2 := rfl
  omega

theorem some_pole (v : Pt) : ∃ n : ℕ, 0 < n ∧ ∃ f : K, Sole v n f := by
  classical
  by_contra! fail
  have only (f : K) (h : Away v f) : ∃ c, constants C c = f := by
    apply constant_of_all_stalks
    intro p
    apply (actual_mem (smooth_dvr C) p _).mpr
    by_cases e : p = v
    · subst p
      intro nz
      change 0 ≤ (valAt v).o f
      by_contra! lt
      exact fail (poles f v) (by unfold poles;omega) f ⟨nz,by unfold poles;omega,h⟩
    exact h p e
  obtain ⟨t,nt,ot⟩ := (valAt v).param
  let f := t⁻¹
  have nf : f ≠ 0 := inv_ne_zero nt
  have ofv : (valAt v).o f = -1 := by unfold f;rw [LocalOrder.invO _ nt,ot]
  let T := (principalOnCurve C f).support
  let S := T.filter (fun p => 0 < (valAt p).o f)
  let w := zeros f
  have wf (p) (m : p ∈ S) : (valAt p).o f = (w p:ℤ) :=
    (Int.toNat_of_nonneg (Finset.mem_filter.mp m).2.le).symm
  choose b nb own other using fun i : Slots S w =>
    jet_basis S w i.1.val i.1.property i.2.val
  have h := strict_count v only f nf ofv b nb (independent_powers S w f nf wf b nb own other)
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
  have k := zeros_le_poles (C := C) f⁻¹ (inv_ne_zero nf)
  have inv (p : ClosedPt C) : (valAt p).o f⁻¹ = -(valAt p).o f := LocalOrder.invO _ nf
  have ef : (principalOnCurve C f⁻¹).support = (principalOnCurve C f).support := by
    ext p
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    change (valAt p).o f⁻¹ ≠ 0 ↔ (valAt p).o f ≠ 0
    rw [inv,neg_ne_zero]
  rw [ef] at k
  simp only [zeros,poles,inv,neg_neg] at k
  exact (not_lt_of_ge k) h
end Geometry017.Direct
