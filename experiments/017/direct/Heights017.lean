import Jets017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def poles (f : K) (p : Pt) := (-(valAt p).o f).toNat
def zeros (f : K) (p : Pt) := ((valAt p).o f).toNat

lemma outside_order {f : K} {p : Pt} (h : p ∉ (principalOnCurve C f).support) :
    (valAt p).o f = 0 := by
  change principalOnCurve C f p = 0
  simpa using h

lemma count_powers {ι : Type} [Fintype ι] (f : K) (nf : f ≠ 0)
    (b : ι → K) (nb : ∀ i, b i ≠ 0)
    (li : ∀ N : ℕ, LinearIndependent ℂ (fun i : Fin N × ι => f^i.1.val * b i.2)) :
    Fintype.card ι ≤ ∑ p ∈ (principalOnCurve C f).support, poles f p := by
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
  have le := count_bound _ (li N) T E out ok
  have total : ∑ p ∈ S, poles f p = ∑ p ∈ T, poles f p := by
    apply Finset.sum_subset sub
    intro p _ h
    simp [poles,outside_order (f := f) (p := p) h]
  simp only [Fintype.card_prod,Fintype.card_fin,E,Finset.sum_add_distrib,
    ← Finset.mul_sum,← total] at le
  change Fintype.card ι ≤ ∑ p ∈ S, poles f p
  by_contra! h
  have t := Nat.mul_le_mul_left N (show (∑ p ∈ S, poles f p)+1 ≤ Fintype.card ι from h)
  rw [Nat.mul_add,Nat.mul_one] at t
  have en : N = (∑ p ∈ T,B p)+2 := rfl
  omega
end Geometry017.Direct
