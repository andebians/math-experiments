import Jets017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma independent_by_order {ι : Type} [Fintype ι] (b : ι → K) (nb : ∀ i, b i ≠ 0)
    (unique : ∀ S : Finset ι, S.Nonempty → ∃ p : Pt, ∃ i ∈ S,
      ∀ j ∈ S, j ≠ i → (valAt p).o (b i) < (valAt p).o (b j)) :
    LinearIndependent ℂ b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a eq l
  by_contra ne
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  obtain ⟨p,i,m,h⟩ := unique S ⟨l,by simp [S,ne]⟩
  let L := valAt p
  let u := fun j => a j • b j
  have ai := (Finset.mem_filter.mp m).2
  have ni := (map_ne_zero_iff _ (constants C).injective).mpr ai
  have hu : u i ≠ 0 := mul_ne_zero ni (nb i)
  have oi : L.o (u i) = L.o (b i) := by
    change L.o (constants C (a i)*b i) = _
    rw [L.product ni (nb i),show L.o (constants C (a i)) = 0 from scalar_value p _ ai,zero_add]
  have hs (T : Finset ι) (ht : ∀ j ∈ T, j ≠ i) :
      L.atLeast (∑ j ∈ T, u j) (L.o (b i)+1) := by
    induction T using Finset.induction_on with
    | empty => simp [LocalOrder.atLeast]
    | @insert j T hj ih =>
      rw [Finset.sum_insert hj]
      apply L.add _ (ih (fun k mk => ht k (Finset.mem_insert_of_mem mk)))
      by_cases z : a j = 0
      · simp [u,z,LocalOrder.atLeast]
      apply scale_order p (a j)
      intro _
      exact h j (by simp [S,z]) (ht j (Finset.mem_insert_self _ _))
  have t := hs (Finset.univ.erase i) (fun j mj => (Finset.mem_erase.mp mj).1)
  have e : (∑ j ∈ Finset.univ.erase i, u j) = -u i :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ u (Finset.mem_univ i)).trans eq)
  rw [e] at t
  have bad := t (neg_ne_zero.mpr hu)
  rw [L.neg,oi] at bad
  omega

abbrev Slots (s : Finset Pt) (w : Pt → ℕ) := Σ p : s, Fin (w p.val)

private lemma slot_eq {a b : ℕ} (hab : a = b) (i : Fin a) (j : Fin b) (h : i.val = j.val) : HEq i j := by
  subst b
  exact heq_of_eq (Fin.ext h)

lemma independent_powers (s : Finset Pt) (w : Pt → ℕ) (f : K) (nf : f ≠ 0)
    (wf : ∀ p ∈ s, (valAt p).o f = (w p:ℤ))
    (b : Slots s w → K) (nb : ∀ i, b i ≠ 0)
    (own : ∀ i, (valAt i.1.val).o (b i) = (i.2.val:ℤ))
    (other : ∀ i q, q ∈ s → q ≠ i.1.val → (w q:ℤ) ≤ (valAt q).o (b i))
    (N : ℕ) : LinearIndependent ℂ (fun i : Fin N × Slots s w => f^i.1.val * b i.2) := by
  classical
  apply independent_by_order _ (fun i => mul_ne_zero (pow_ne_zero _ nf) (nb _))
  intro S hS
  obtain ⟨k,mk,low⟩ := Finset.exists_min_image S (fun i => i.1.val) hS
  let T := S.filter (fun i => i.1.val = k.1.val)
  obtain ⟨i,mi,mn⟩ := Finset.exists_min_image T (fun i => i.2.2.val)
    ⟨k,Finset.mem_filter.mpr ⟨mk,rfl⟩⟩
  obtain ⟨m,e⟩ := Finset.mem_filter.mp mi
  let p := i.2.1.val
  have hp : p ∈ s := i.2.1.property
  refine ⟨p,i,m,?_⟩
  intro j mj ne
  rw [LocalOrder.product _ (pow_ne_zero _ nf) (nb _),LocalOrder.product _ (pow_ne_zero _ nf) (nb _),
    ord_power nf,ord_power nf,wf p hp,show (valAt p).o (b i.2) = (i.2.2.val:ℤ) from own i.2]
  have le : i.1.val ≤ j.1.val := e.symm ▸ low j mj
  have mul := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) (Int.natCast_nonneg (w p))
  have ij : (i.2.2.val:ℤ) < w p := Int.ofNat_lt.mpr i.2.2.isLt
  by_cases pp : p = j.2.1.val
  · rw [show (valAt p).o (b j.2) = (j.2.2.val:ℤ) from pp.symm ▸ own j.2]
    rcases le.eq_or_lt with same|lt
    · have a := mn j (Finset.mem_filter.mpr ⟨mj,same.symm.trans e⟩)
      have t : i.2.2.val ≠ j.2.2.val := by
        intro h
        apply ne
        apply Prod.ext (Fin.ext same.symm)
        have eq : j.2.1 = i.2.1 := Subtype.ext pp.symm
        apply Sigma.ext eq
        exact slot_eq (by rw [eq]) j.2.2 i.2.2 h.symm
      have jj := Int.ofNat_lt.mpr (lt_of_le_of_ne a t)
      exact add_lt_add_of_le_of_lt mul jj
    · have u := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (show i.1.val+1 ≤ j.1.val from lt)) (Int.natCast_nonneg (w p))
      rw [Nat.cast_succ,add_mul,one_mul] at u
      omega
  · exact add_lt_add_of_le_of_lt mul (ij.trans_le (other j.2 p hp pp))
end Geometry017.Direct
