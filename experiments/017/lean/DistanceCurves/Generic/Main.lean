import DistanceCurves.Generic.Quadratic
import DistanceCurves.Generic.Moebius

/-!
# The classification for an abstract smooth proper curve: proof

`four_odd`: the places of odd order of the functions `(z - a i) (M z - conj (a i))` number at most four,
because all points above such a place are ramified for `z`. Together with the Moebius map of
`DistanceCurves/Generic/Quadratic.lean` and the count in `DistanceCurves/Generic/Moebius.lean` this
gives `classification_complete`.
-/

set_option autoImplicit false

/-! ### Complete017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
open scoped ComplexConjugate OnePoint
open CrossDist

def pc (x : K) (p : Pt) : OnePoint ℂ → ℤ :=
  OnePoint.rec (C := fun _ => ℤ) (depth x p) (fun c => max ((valAt p).o (x-constants C c)) 0)

lemma lin_finite {x : K} (mx : ∀ c, constants C c ≠ x) (p : Pt) (c : ℂ)
    (hc : (valAt p).o (x-constants C c) = 1) (A B : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    (valAt p).o (constants C A*x+constants C B) = if A*c+B=0 then 1 else 0 := by
  have e : min ((valAt p).o (x-constants C c)) 0 = min ((valAt p).o x) 0 := common_poles mx c p
  have v : Value p x c := ⟨fun _ => by omega,fun _ => hc.ge⟩
  split
  next z =>
    have na : A ≠ 0 := by intro u; simp [u] at z h; contradiction
    have b : B = -(A*c) := by linear_combination z
    rw [b,map_neg,map_mul,← sub_eq_add_neg,← mul_sub,
      LocalOrder.product _ ((value_scalar p A).unit na).1 (sub_ne_zero.mpr (mx c).symm),
      ((value_scalar p A).unit na).2,hc,zero_add]
  next z => exact ((((value_scalar p A).mul v).add (value_scalar p B)).unit z).2

lemma lin_pole {x : K} (mx : ∀ c, constants C c ≠ x) (p : Pt)
    (hc : (valAt p).o x = -1) (A B : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    (valAt p).o (constants C A*x+constants C B) = if A=0 then 0 else -1 := by
  split
  next z => simp [z,((value_scalar p B).unit (h.resolve_left (not_not.mpr z))).2]
  next z =>
    have e : min ((valAt p).o (x-constants C (-B/A))) 0 = min ((valAt p).o x) 0 :=
      common_poles mx _ p
    have b : constants C A*x+constants C B = constants C A*(x-constants C (-B/A)) := by
      rw [mul_sub,← map_mul,mul_div_cancel₀ _ z,map_neg,sub_neg_eq_add]
    rw [b,LocalOrder.product _ ((value_scalar p A).unit z).1 (sub_ne_zero.mpr (mx _).symm),
      ((value_scalar p A).unit z).2]
    omega

lemma odd_no_simple {x y : K} (mx : ∀ c, constants C c ≠ x)
    {m : ℕ} (a : Fin m → ℂ) (r : Fin m → K)
    (eq : ∀ i, r i^2 = (x-constants C (a i))*(y-constants C (conj (a i))))
    (M : Mob) (den : constants C M.γ*x+constants C M.δ ≠ 0)
    (rel : y*(constants C M.γ*x+constants C M.δ) = constants C M.α*x+constants C M.β)
    (t : OnePoint ℂ) (h : t ∈ oddSet a M) (p : Pt) : pc x p t ≠ 1 := by
  obtain ⟨i,k,hk⟩ := h
  let A := M.α-conj (a i)*M.γ
  let B := M.β-conj (a i)*M.δ
  have ab : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! u
    apply M.det_ne_zero
    unfold A B at u
    linear_combination M.δ * u.1 - M.γ * u.2
  have ef : M.γ ≠ 0 ∨ M.δ ≠ 0 := by
    by_contra! u
    exact den (by simp [u.1,u.2])
  have nn : constants C A*x+constants C B ≠ 0 := by
    intro f
    obtain ⟨u,v⟩ := linear_indep mx f
    exact ab.elim (· u) (· v)
  have n := sub_ne_zero.mpr (mx (a i)).symm
  have l : r i^2*(constants C M.γ*x+constants C M.δ) =
      (x-constants C (a i))*(constants C A*x+constants C B) := by
    rw [eq i]
    simp only [A,B,map_sub,map_mul]
    linear_combination (x-constants C (a i))*rel
  have nr : r i ≠ 0 := by
    intro f
    exact mul_ne_zero n nn (by rw [← l,f];simp)
  have o := congrArg (valAt p).o l
  rw [LocalOrder.product _ (pow_ne_zero 2 nr) den,ord_power nr,
    LocalOrder.product _ n nn] at o
  unfold numF denF at hk
  intro ht
  induction t using OnePoint.rec with
  | infty =>
    change - min ((valAt p).o x) 0 = 1 at ht
    have e : min ((valAt p).o (x-constants C (a i))) 0 = min ((valAt p).o x) 0 :=
      common_poles mx _ p
    have f := lin_pole mx p (by omega)
    rw [realCirc_ordP1_infty _ ab] at hk
    rw [f _ _ ef,f _ _ ab] at o
    split_ifs at hk o <;> omega
  | coe c =>
    change max ((valAt p).o (x-constants C c)) 0 = 1 at ht
    have f := lin_finite mx p c (by omega)
    have u := f 1 (-(a i)) (Or.inl one_ne_zero)
    rw [map_one,one_mul,map_neg,← sub_eq_add_neg,one_mul,← sub_eq_add_neg] at u
    simp only [sub_eq_zero] at u
    rw [realCirc_ordP1_coe _ ab ef] at hk
    rw [f _ _ ef,f _ _ ab,u] at o
    split_ifs at hk o <;> omega

lemma pc_unique {x : K} (mx : ∀ c, constants C c ≠ x) (p : Pt)
    (i j : OnePoint ℂ) (u : 0 < pc x p i) (v : 0 < pc x p j) : i = j := by
  have e (c : ℂ) : min ((valAt p).o (x-constants C c)) 0 = min ((valAt p).o x) 0 :=
    common_poles mx c p
  induction i using OnePoint.rec <;> induction j using OnePoint.rec
  · rfl
  · rename_i c
    change 0 < -min ((valAt p).o x) 0 at u
    change 0 < max ((valAt p).o (x-constants C c)) 0 at v
    have := e c
    omega
  · rename_i c
    change 0 < -min ((valAt p).o x) 0 at v
    change 0 < max ((valAt p).o (x-constants C c)) 0 at u
    have := e c
    omega
  · rename_i c d
    change 0 < max ((valAt p).o (x-constants C c)) 0 at u
    change 0 < max ((valAt p).o (x-constants C d)) 0 at v
    rw [distinct_fibres mx c d p (lt_of_lt_of_le (by decide : (0:ℤ)<1)
      (show 1 ≤ (valAt p).o (x-constants C c) by omega))
      (show 0 < (valAt p).o (x-constants C d) by omega)]

theorem four_odd (V : VectorField C) {x : K} (mx : ∀ c, constants C c ≠ x)
    (dx : V.D x ≠ 0) (s : Set (OnePoint ℂ))
    (h : ∀ t ∈ s, ∀ p, pc x p t ≠ 1) : s.encard ≤ 4 := by
  classical
  by_contra! big
  obtain ⟨U,sub,size⟩ := Set.exists_subset_encard_eq (show 5 ≤ s.encard by
    exact Order.add_one_le_of_lt big)
  have fin := (Set.encard_le_coe_iff (s := U) (k := 5)).mp (by rw [size];norm_num) |>.1
  let S := fin.toFinset
  have card : S.card = 5 := by
    rw [fin.encard_eq_coe_toFinset_card] at size
    exact_mod_cast size
  let W : OnePoint ℂ → Finset Pt := OnePoint.rec (C := fun _ => Finset Pt) ∅
    (fun c => (principalOnCurve C (x-constants C c)).support)
  let T := (principalOnCurve C x).support ∪ ((principalOnCurve C (V.D x)).support ∪ S.biUnion W)
  have sx : (principalOnCurve C x).support ⊆ T := Finset.subset_union_left
  have tx : (principalOnCurve C (V.D x)).support ⊆ T :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have pos : 0 < mapDegree x := by
    obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) x mx
    have mp : p ∈ T := sx (Finsupp.mem_support_iff.mpr hp.ne)
    change (valAt p).o x < 0 at hp
    rw [degree_on sx]
    exact lt_of_lt_of_le (show 0 < depth x p by unfold depth;omega)
      (Finset.single_le_sum (f := depth x) (fun q _ => by unfold depth;omega) mp)
  have total (i) (m : i ∈ S) : ∑ p ∈ T, pc x p i = mapDegree x := by
    induction i using OnePoint.rec with
    | infty => exact (degree_on sx).symm
    | coe c =>
      have cov : coversMarks T x (fun _ => c) := fun _ p hp =>
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,m,hp⟩))
      exact (Finset.sum_congr rfl (fun p _ => (contact_finite mx (fun _ => c) p 0).symm)).trans
        (contact_total mx _ sx cov (some 0))
  have loc (p : Pt) : (∑ i ∈ S, pc x p i) ≤ 2 * branchWeight V x p := by
    have z : 0 ≤ branchWeight V x p := (branch_budget V mx dx (fun _ => 0) p).1
    by_cases u : ∃ i ∈ S, 0 < pc x p i
    · obtain ⟨i,m,hi⟩ := u
      rw [Finset.sum_eq_single_of_mem i m (fun j _ ne => by
        have l := le_of_not_gt (fun v => ne (pc_unique mx p j i v hi))
        apply le_antisymm l
        clear l ne
        induction j using OnePoint.rec with
        | infty => change 0 ≤ -min ((valAt p).o x) 0;omega
        | coe c => exact le_max_right _ _)]
      have k := h i (sub (fin.mem_toFinset.mp m)) p
      have l : pc x p i ≤ branchWeight V x p + 1 := by
        induction i using OnePoint.rec with
        | infty => exact (branch_budget V mx dx (fun _ => 0) p).2 none
        | coe c =>
          have l := (branch_budget V mx dx (fun _ => c) p).2 (some 0)
          rw [contact_finite mx] at l
          exact l
      omega
    push Not at u
    exact (Finset.sum_nonpos u).trans (mul_nonneg (by decide) z)
  have sum := Finset.sum_le_sum (s := T) (fun p _ => loc p)
  rw [Finset.sum_comm,Finset.sum_congr rfl total,Finset.sum_const,card,nsmul_eq_mul,← Finset.mul_sum] at sum
  simp only [branchWeight,Finset.sum_add_distrib,← Finset.mul_sum,order_sum T dx tx,
    ← degree_on sx] at sum
  omega

/-- The forward direction of part (a) for any distinct anchors. That they are not collinear is not
used. -/
theorem forward_general (m : ℕ) (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField) (model : PresentsCurve X r)
    (x y : X.left.functionField)
    (lift : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y)
    (g : genus X ≤ 1) :
    ∃ L : LineOrCircle, L.Adapted (Set.range a) ∧ OnComplexification X L x y := by
  have := model.1
  have := model.2.1
  obtain ⟨V⟩ := vector_complete X g
  let z := x + constants X Complex.I * y
  let w := x - constants X Complex.I * y
  let b := (starRingEnd ℂ) ∘ a
  have ib : Function.Injective b := (starRingEnd ℂ).injective.comp ha
  have eq (i) : r i ^ 2 = (z-constants X (a i))*(w-constants X (b i)) :=
    (lift i).trans (complex_distance _ _ _)
  obtain ⟨dz,dw⟩ := graph_from_vector V hm a b ha ib r model z w eq
  have mx : ∀ t, constants X t ≠ z := fun t h => dz (by rw [← h];exact V.D.map_algebraMap t)
  obtain ⟨A,B,E,F,n,den,rel,_⟩ := forward_mobius m a hm ha X r model x y lift g
  let M : Mob := ⟨A,B,E,F,n⟩
  have graph : w*(constants X E*z+constants X F) = constants X A*z+constants X B :=
    (eq_div_iff den).mp rel
  have bound := four_odd V mx dz (oddSet a M) (odd_no_simple mx a r eq M den graph)
  obtain ⟨L,⟨c,nc,u,v,s,t⟩,ad⟩ := (moebius_classification a (by omega) ha M).mp bound
  refine ⟨⟨L.c₃,L.c₀,L.B,L.nondeg⟩,ad,?_⟩
  have l : constants X L.c₃ * z*w + constants X L.B * w +
      constants X (conj L.B)*z + constants X L.c₀ = 0 := by
    change -conj L.B = c*A at u
    change -(L.c₀ : ℂ) = c*B at v
    change (L.c₃ : ℂ) = c*E at s
    change L.B = c*F at t
    rw [s,show constants X L.B = constants X (c*F) from congrArg _ t,
      neg_eq_iff_eq_neg.mp u,neg_eq_iff_eq_neg.mp v,map_neg,map_neg,map_mul,map_mul,map_mul,map_mul]
    linear_combination constants X c * graph
  have e : conj L.B = L.B.re - (L.B.im:ℂ)*Complex.I := by
    simpa [sub_eq_add_neg] using (Complex.re_add_im (conj L.B)).symm
  rw [show constants X L.B = constants X (L.B.re + (L.B.im:ℂ)*Complex.I) from congrArg _ (Complex.re_add_im L.B).symm,e,map_sub,map_mul,map_add,map_mul] at l
  have ii : constants X Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  unfold z w at l
  dsimp only [OnComplexification]
  linear_combination l + (constants X L.c₃ * y^2 + 2 * constants X L.B.im * y) * ii

theorem forward_complete : ForwardA := fun m a hm ha _ X _ r model x y lift g =>
  forward_general m a hm ha X r model x y lift g

theorem classification_complete : Classification := classification_iff_forward.mpr forward_complete

end Geometry017.Direct
end
end
