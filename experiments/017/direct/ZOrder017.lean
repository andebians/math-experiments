import DoubleBound017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma ord_sum_bound {ι : Type} (p : Pt) (f : ι → K) (s : Finset ι) (n : ℤ)
    (h : ∀ i ∈ s, (valAt p).atLeast (f i) n) :
    (valAt p).atLeast (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LocalOrder.atLeast]
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni]
    exact (valAt p).add (h _ (Finset.mem_insert_self _ _))
      (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

lemma ord_winner {ι : Type} [Fintype ι] (p : Pt) (f : ι → K) (i : ι) (n : f i ≠ 0)
    (h : ∀ j, f j ≠ 0 → j ≠ i → (valAt p).o (f i) < (valAt p).o (f j)) :
    (∑ j, f j) ≠ 0 ∧ (valAt p).o (∑ j, f j) = (valAt p).o (f i) := by
  classical
  apply equal_order_of_difference p n
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),sub_add_cancel_left]
  intro u
  rw [LocalOrder.neg]
  exact ord_sum_bound p f _ _ (fun j m nj => h j nj (Finset.mem_erase.mp m).1) (neg_ne_zero.mp u)

lemma polynomial_orders (S : Finset Pt) (ne : S.Nonempty) {t : K} (nt : t ≠ 0)
    (pos : ∀ q ∈ S, 0 < (valAt q).o t) {z : K} (nz : z ≠ 0)
    (hz : z ∈ polynomials t) :
    ∃ k : ℤ, ∀ q ∈ S, (valAt q).o z = k * (valAt q).o t := by
  obtain ⟨p,mp⟩ := ne
  generalize e : ((valAt p).o z).toNat = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    have s : StepAt (planeRing t t) 1 t t :=
      ⟨0,1,(planeRing t t).one_mem,by rw [map_zero,sub_zero,one_mul,mul_one]⟩
    have m : z ∈ planeRing t t := by simpa [planeRing,polynomials] using hz
    obtain ⟨c,r,mr,u⟩ := polynomial_step s s m
    rw [one_mul] at u
    have v (q) (mq : q ∈ S) : (valAt q).atLeast t 0 := fun _ => (pos q mq).le
    by_cases a : c = 0
    · rw [a,map_zero,sub_zero] at u
      have nr : r ≠ 0 := fun h => nz (by rw [u,h,mul_zero])
      have hp := pos p mp
      have r0 := plane_regular p (v p mp) (v p mp) mr nr
      rw [u,LocalOrder.product _ nt nr] at e
      obtain ⟨k,o⟩ := ih _ (show ((valAt p).o r).toNat < n by omega) nr
        (by simpa [polynomials,planeRing] using mr) rfl
      refine ⟨k+1,fun q mq => ?_⟩
      rw [u,LocalOrder.product _ nt nr,o q mq];ring
    refine ⟨0,fun q mq => ?_⟩
    have w : Value q z c := by
      refine ⟨plane_regular q (v q mq) (v q mq) m,?_⟩
      change (valAt q).atLeast (z-algebraMap ℂ K c) 1
      rw [u]
      exact (valAt q).mul (show (valAt q).atLeast t 1 from fun _ => pos q mq)
        (plane_regular q (v q mq) (v q mq) mr)
    rw [(w.unit a).2,zero_mul]

lemma rational_orders (S : Finset Pt) (ne : S.Nonempty) {t : K} (nt : t ≠ 0)
    (pos : ∀ q ∈ S, 0 < (valAt q).o t) {z : K} (nz : z ≠ 0)
    (hz : z ∈ IntermediateField.adjoin ℂ ({t} : Set K)) :
    ∃ k : ℤ, ∀ q ∈ S, (valAt q).o z = k * (valAt q).o t := by
  obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have na : a ≠ 0 := fun e => nz (by simp [e])
  have nb : b ≠ 0 := fun e => nz (by simp [e])
  obtain ⟨i,u⟩ := polynomial_orders S ne nt pos na ha
  obtain ⟨j,v⟩ := polynomial_orders S ne nt pos nb hb
  exact ⟨i-j,fun q m => by rw [LocalOrder.divO _ na nb,u q m,v q m,sub_mul]⟩

end Geometry017.Direct
