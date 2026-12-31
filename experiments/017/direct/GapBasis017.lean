import Cofinite017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma equal_order_of_difference (p : Pt) {x y : K} (nx : x ≠ 0)
    (h : (valAt p).atLeast (x-y) ((valAt p).o x+1)) :
    y ≠ 0 ∧ (valAt p).o y = (valAt p).o x := by
  have ny : y ≠ 0 := by
    intro z
    rw [z,sub_zero] at h
    have := h nx
    omega
  refine ⟨ny,?_⟩
  by_cases e : x-y = 0
  · rw [sub_eq_zero.mp e]
  have a := h e
  have b := (valAt p).triangle nx e (by rw [sub_sub_cancel];exact ny)
  rw [sub_sub_cancel] at b
  have c := (valAt p).triangle ny (neg_ne_zero.mpr e)
    (by rw [sub_neg_eq_add,add_sub_cancel];exact nx)
  rw [LocalOrder.neg,sub_neg_eq_add,add_sub_cancel] at c
  omega

lemma kernel_order (p : Pt) (x : K) (n : ℕ) (hn : 0 < n) (nx : x ≠ 0)
    (ox : (valAt p).o x = -(n:ℤ)) (h : obstructionMap p x = 0) : n ∉ PoleGaps p := by
  obtain ⟨f,e⟩ := (obstruction_kernel p x).mp h
  have a := e p
  rw [atOne_here] at a
  obtain ⟨nf,of'⟩ := equal_order_of_difference p nx (y := f)
    (fun k => by have := a k;omega)
  intro gap
  refine gap ⟨f,nf,of'.trans ox,?_⟩
  intro q ne m
  have b := e q
  rw [atOne_away C p q ne,zero_sub] at b
  simpa only [LocalOrder.neg] using b (neg_ne_zero.mpr m)

lemma gap_positive (p : Pt) (i : PoleGaps p) : 0 < i.val := by
  by_contra! k
  have a : Sole p i.val 1 := by
    refine ⟨one_ne_zero,?_,fun q _ _ => (valAt q).one.ge⟩
    rw [LocalOrder.one];omega
  exact i.property ⟨1,a⟩

theorem gap_independent (p : Pt) {u : K} (nu : u ≠ 0) (ou : (valAt p).o u = -1) :
    LinearIndependent ℂ (fun i : PoleGaps p => (obstructionMap p).rangeRestrict (u^i.val)) := by
  classical
  let _ := (finite_gaps p).fintype
  rw [Fintype.linearIndependent_iff]
  intro a eq j
  by_contra n
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  obtain ⟨i,mi,mx⟩ := Finset.exists_max_image S (fun l => l.val) ⟨j,by simp [S,n]⟩
  let b := fun l : PoleGaps p => a l • u^l.val
  have k : obstructionMap p (∑ l, b l) = 0 := by
    have h : (obstructionMap p).rangeRestrict (∑ l, b l) = 0 := by
      simpa only [b,map_sum,map_smul] using eq
    exact congrArg Subtype.val h
  have ai := (Finset.mem_filter.mp mi).2
  have na := (map_ne_zero_iff _ (constants C).injective).mpr ai
  have ni : b i ≠ 0 := mul_ne_zero na (pow_ne_zero _ nu)
  have oi : (valAt p).o (b i) = -(i.val:ℤ) := by
    change (valAt p).o (constants C (a i)*u^i.val) = _
    rw [LocalOrder.product _ na (pow_ne_zero _ nu),ord_power nu,ou,
      show (valAt p).o (constants C (a i)) = 0 from scalar_value p _ ai]
    ring
  have bnd (T : Finset (PoleGaps p)) (ht : ∀ l ∈ T, l ≠ i) :
      (valAt p).atLeast (∑ l ∈ T, b l) ((valAt p).o (b i)+1) := by
    induction T using Finset.induction_on with
    | empty => simp [LocalOrder.atLeast]
    | @insert l T hl ih =>
      rw [Finset.sum_insert hl]
      apply (valAt p).add _ (ih (fun r m => ht r (Finset.mem_insert_of_mem m)))
      by_cases z : a l = 0
      · simp [b,z,LocalOrder.atLeast]
      apply scale_order p (a l)
      intro _
      rw [ord_power nu,ou,oi]
      have le := mx l (by simp [S,z])
      have ne : l.val ≠ i.val := fun e => ht l (Finset.mem_insert_self _ _) (Subtype.ext e)
      omega
  have d := bnd (Finset.univ.erase i) (fun l m => (Finset.mem_erase.mp m).1)
  have e : b i - ∑ l, b l = -(∑ l ∈ Finset.univ.erase i, b l) := by
    rw [← Finset.add_sum_erase _ b (Finset.mem_univ i)]
    abel
  obtain ⟨nt,ot⟩ := equal_order_of_difference p ni (y := ∑ l, b l) (by
    rw [e];intro m;rw [LocalOrder.neg];exact d (neg_ne_zero.mp m))
  exact kernel_order p _ i.val (gap_positive p i) nt (ot.trans oi) k i.property

theorem gap_spanning (p : Pt) {u : K} (nu : u ≠ 0) (ou : (valAt p).o u = -1) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun i : PoleGaps p =>
      (obstructionMap p).rangeRestrict (u^i.val))) := by
  classical
  let L := (obstructionMap p).rangeRestrict
  let W := Submodule.span ℂ (Set.range (fun i : PoleGaps p => L (u^i.val)))
  have aux (n : ℕ) (f : K) (m : (valAt p).atLeast f (-(n:ℤ))) : L f ∈ W := by
    induction n generalizing f with
    | zero =>
      have z : L f = 0 := by
        apply Subtype.ext
        apply (obstruction_kernel p f).mpr
        refine ⟨0,fun q => ?_⟩
        by_cases e : q = p
        · subst q;simpa using m
        simp [atOne_away C p q e,LocalOrder.atLeast]
      rw [z];exact W.zero_mem
    | succ n ih =>
      have ex : ∃ z : K, z ≠ 0 ∧ (valAt p).o z = -((n+1:ℕ):ℤ) ∧ L z ∈ W := by
        by_cases g : n+1 ∈ PoleGaps p
        · refine ⟨u^(n+1),pow_ne_zero _ nu,?_,Submodule.subset_span ⟨⟨n+1,g⟩,rfl⟩⟩
          rw [ord_power nu,ou,mul_neg_one]
        obtain ⟨z,h⟩ := (Classical.byContradiction (fun h => g h) : ∃ z : K, Sole p (n+1) z)
        have k : L z = 0 := Subtype.ext h.away.obstruction_zero
        exact ⟨z,h.nz,h.ord,k.symm ▸ W.zero_mem⟩
      obtain ⟨z,nz,oz,w⟩ := ex
      obtain ⟨a,h⟩ := cancel_lead p nz (f := f) (by rw [oz];exact m)
      rw [oz,show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at h
      have k := ih _ h
      rw [map_sub,L.map_smul] at k
      simpa using W.add_mem k (W.smul_mem a w)
  rintro ⟨_,f,rfl⟩ _
  exact aux (poles f p) f (fun _ => by unfold poles;omega)

def gapBasis (p : Pt) {u : K} (nu : u ≠ 0) (ou : (valAt p).o u = -1) :
    Module.Basis (PoleGaps p) ℂ (LinearMap.range (obstructionMap p)) :=
  Module.Basis.mk (gap_independent p nu ou) (gap_spanning p nu ou)

theorem gap_rank_count (p : Pt) : gapRank p = (Nat.card (PoleGaps p) : Cardinal) := by
  classical
  let _ := (finite_gaps p).fintype
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  have o : (valAt p).o t⁻¹ = -1 := by rw [LocalOrder.invO _ nt,ot]
  rw [Nat.card_eq_fintype_card]
  exact rank_eq_card_basis (gapBasis p (inv_ne_zero nt) o)
end Geometry017.Direct
