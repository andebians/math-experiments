import Bound017
import Separate017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma ord_power {f : K} (nf : f ≠ 0) (p : Pt) (k : ℕ) :
    (valAt p).o (f^k) = (k:ℤ)*(valAt p).o f := by
  induction k with
  | zero => simp [LocalOrder.one]
  | succ k ih => rw [pow_succ,LocalOrder.product _ (pow_ne_zero _ nf) nf,ih];push_cast;ring

lemma clip_order (S : Finset Pt) (f : K) (h : ∀ c, constants C c ≠ f) :
    ∃ g : K, g ≠ 0 ∧ ∀ p ∈ S, (valAt p).o g = max ((valAt p).o f) 0 := by
  classical
  let bad := fun p : Pt => {a : ℂ | 0 < principalOnCurve C (f-constants C a) p}
  have fin (p) : (bad p).Finite := Set.Subsingleton.finite (fun a u b v =>
    distinct_fibres h a b p u v)
  obtain ⟨a,ha⟩ := (S.finite_toSet.biUnion (fun p _ => fin p)).exists_notMem
  have nf : f ≠ 0 := fun e => h 0 (by simp [e])
  have na := shift_nonzero h a
  refine ⟨f/(f-constants C a),div_ne_zero nf na,?_⟩
  intro p m
  have t : ¬ 0 < (valAt p).o (f-constants C a) := fun e => ha (Set.mem_biUnion m e)
  have k := common_poles h a p
  change min ((valAt p).o (f-constants C a)) 0 = min ((valAt p).o f) 0 at k
  rw [LocalOrder.divO _ nf na]
  omega

lemma separator (S : Finset Pt) (p q : Pt) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) :
    ∃ u : K, u ≠ 0 ∧ (valAt p).o u = 0 ∧ 0 < (valAt q).o u ∧
      ∀ r ∈ S, 0 ≤ (valAt r).o u := by
  obtain ⟨f,fq,fp⟩ := separate p q ne
  have h : ∀ c, constants C c ≠ f := fun c e => fp (e ▸ scalar_stalk p c)
  obtain ⟨b,hb⟩ := actual_residue (smooth_dvr C) q f fq
  obtain ⟨g,ng,v⟩ := clip_order S _ (shift_moving h b)
  refine ⟨g,ng,?_,?_,fun r m => (v r m).symm ▸ le_max_right _ _⟩
  · have u : (valAt p).o f < 0 := by
      by_contra! e
      exact fp ((actual_mem (smooth_dvr C) p f).mpr (fun _ => e))
    have k := common_poles h b p
    change min ((valAt p).o (f-constants C b)) 0 = min ((valAt p).o f) 0 at k
    rw [v p hp]
    omega
  · rw [v q hq]
    exact lt_of_lt_of_le (hb (shift_nonzero h b)) (le_max_left _ _)

theorem jet_basis (S : Finset Pt) (w : Pt → ℕ) (p : Pt) (hp : p ∈ S) (j : ℕ) :
    ∃ u : K, u ≠ 0 ∧ (valAt p).o u = (j:ℤ) ∧
      ∀ q ∈ S, q ≠ p → (w q:ℤ) ≤ (valAt q).o u := by
  classical
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  have nc : ∀ c, constants C c ≠ t := by
    intro c e
    have z : c ≠ 0 := fun u => nt (by rw [← e,u,map_zero])
    have k : (valAt p).o t = 0 := e ▸ scalar_value p c z
    omega
  obtain ⟨a,na,oa⟩ := clip_order S t nc
  suffices ∀ T : Finset Pt, T ⊆ S →
      ∃ u : K, u ≠ 0 ∧ (valAt p).o u = (j:ℤ) ∧ (∀ r ∈ S, 0 ≤ (valAt r).o u) ∧
        ∀ q ∈ T, q ≠ p → (w q:ℤ) ≤ (valAt q).o u by
    obtain ⟨u,n,v,_,e⟩ := this S (Finset.Subset.refl _)
    exact ⟨u,n,v,e⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨a^j,pow_ne_zero _ na,?_,?_,by simp⟩
    · rw [ord_power na,oa p hp,ot];simp
    · intro r m
      rw [ord_power na,oa r m]
      exact mul_nonneg (by simp) (le_max_right _ _)
  | @insert q T _ ih =>
    intro sub
    obtain ⟨m,sub'⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨u,nu,ou,nn,e⟩ := ih sub'
    by_cases eq : q = p
    · refine ⟨u,nu,ou,nn,?_⟩
      intro r mr ne
      exact e r ((Finset.mem_insert.mp mr).resolve_left (by exact fun h => ne (h.trans eq))) ne
    obtain ⟨v,nv,vp,vq,vn⟩ := separator S p q hp m (Ne.symm eq)
    have k (r : Pt) : (valAt r).o (u*v^(w q)) =
        (valAt r).o u + (w q:ℤ)*(valAt r).o v := by
      rw [LocalOrder.product _ nu (pow_ne_zero _ nv),ord_power nv]
    refine ⟨_,mul_ne_zero nu (pow_ne_zero (w q) nv),by rw [k,vp,ou];ring,?_,?_⟩
    · intro r mr
      rw [k]
      exact add_nonneg (nn r mr) (mul_nonneg (by simp) (vn r mr))
    · intro r mr ne
      rw [k]
      rcases Finset.mem_insert.mp mr with rfl|z
      · exact le_add_of_nonneg_of_le (nn _ m)
          (le_mul_of_one_le_right (by simp) (by omega))
      exact le_add_of_le_of_nonneg (e _ z ne) (mul_nonneg (by simp) (vn _ (sub' z)))
end Geometry017.Direct
