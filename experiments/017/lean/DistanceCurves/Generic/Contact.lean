import DistanceCurves.Generic.Converse

/-!
# Nine marked fibres

Let `r i ^ 2 = (x - a i) (y - b i)` for eight indices `i`. The eight pairs `(a i, b i)` and the pair of the
poles are the nine marks (`Marks`). `contactAt` is the multiplicity of `x` at a point of a marked fibre.

* `parity_contact`: the multiplicities of `x` and `y` for the same mark have an even sum.
* `branch_budget`, `global_matches`: with a vector field one finds at least `5 d` common points of
  corresponding fibres, where `d` is the degree of `x`.
* `boxEval_vanish`, `graph_control`: interpolation by polynomials of degree at most one, respectively
  two, in each variable.
* `FullMark`, `three_full`, `rational_graph`: if `y` is a rational function of `x`, then `x` and `y`
  satisfy a bilinear relation.
-/

set_option autoImplicit false

/-! ### Match017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

abbrev Marks := Option (Fin 8)
def depth (x : K) (p : Pt) : ℤ := - min ((valAt p).o x) 0
def contactAt (x : K) (a : Fin 8 → ℂ) (p : Pt) : Marks → ℤ
  | none => depth x p
  | some i => (valAt p).o (x-constants C (a i)) + depth x p

lemma contact_finite {x : K} (mx : ∀ c, constants C c ≠ x)
    (a : Fin 8 → ℂ) (p : Pt) (i : Fin 8) :
    contactAt x a p (some i) = max ((valAt p).o (x-constants C (a i))) 0 := by
  have e : min ((valAt p).o (x-constants C (a i))) 0 = min ((valAt p).o x) 0 :=
    common_poles mx _ p
  simp only [contactAt,depth]
  omega

lemma contact_nn {x : K} (mx : ∀ c, constants C c ≠ x)
    (a : Fin 8 → ℂ) (p : Pt) (i : Marks) : 0 ≤ contactAt x a p i := by
  cases i with
  | none => simp [contactAt,depth]
  | some i => rw [contact_finite mx];omega

lemma contact_unique {x : K} (mx : ∀ c, constants C c ≠ x)
    {a : Fin 8 → ℂ} (ia : Function.Injective a) (p : Pt) (i j : Marks)
    (u : 0 < contactAt x a p i) (v : 0 < contactAt x a p j) : i = j := by
  have sep (l : Fin 8) (h : 0 < contactAt x a p (some l)) :
      0 < (valAt p).o (x-constants C (a l)) ∧ depth x p = 0 := by
    have e := contact_finite mx a p l
    rw [e] at h
    rw [contactAt] at e
    omega
  cases i <;> cases j
  · rfl
  · rw [contactAt,(sep _ v).2] at u;omega
  · rw [contactAt,(sep _ u).2] at v;omega
  exact congrArg some (ia (distinct_fibres mx _ _ p (sep _ u).1 (sep _ v).1))

def shared (x y : K) (a b : Fin 8 → ℂ) (p : Pt) (i : Marks) : ℤ :=
  if 0 < contactAt x a p i ∧ 0 < contactAt y b p i then 1 else 0

lemma parity_contact {x y : K} (mx : ∀ c, constants C c ≠ x) (my : ∀ c, constants C c ≠ y)
    {a b : Fin 8 → ℂ} (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i)))
    (p : Pt) (i : Marks) : (2:ℤ) ∣ contactAt x a p i + contactAt y b p i := by
  have avoid (z : K) (mz : ∀ c, constants C c ≠ z) (u : Fin 8 → ℂ) (iu : Function.Injective u) :
      ∃ j : Fin 8, ∀ l, l ≠ j → contactAt z u p (some l) = 0 := by
    by_cases h : ∃ j, 0 < contactAt z u p (some j)
    · obtain ⟨j,h⟩ := h
      refine ⟨j,fun l ne => le_antisymm (le_of_not_gt ?_) (contact_nn mz u p _)⟩
      exact fun v => ne (Option.some.inj (contact_unique mz iu p _ _ v h))
    push Not at h
    exact ⟨0,fun l _ => le_antisymm (h l) (contact_nn mz u p _)⟩
  obtain ⟨j,hj⟩ := avoid x mx a ia
  obtain ⟨k,hk⟩ := avoid y my b ib
  obtain ⟨l,lj,lk⟩ : ∃ l : Fin 8, l ≠ j ∧ l ≠ k := by
    by_cases h : j ≠ 0 ∧ k ≠ 0
    · exact ⟨0,h.1.symm,h.2.symm⟩
    by_cases t : j ≠ 1 ∧ k ≠ 1
    · exact ⟨1,t.1.symm,t.2.symm⟩
    exact ⟨2,by omega,by omega⟩
  have e (t : Fin 8) : contactAt x a p (some t) + contactAt y b p (some t) =
      2*(valAt p).o (r t) + (depth x p + depth y p) := by
    have nx := shift_nonzero mx (a t)
    have ny := shift_nonzero my (b t)
    have n : r t ≠ 0 := fun z => mul_ne_zero nx ny (by rw [← eq,z];norm_num)
    have g := congrArg (valAt p).o (eq t)
    rw [ord_power n,LocalOrder.product _ nx ny] at g
    simp only [contactAt];omega
  have u := e l
  rw [hj l lj,hk l lk] at u
  cases i with
  | none => simp only [contactAt];omega
  | some i => rw [e];omega

lemma branch_budget (V : VectorField C) {x : K} (mx : ∀ c, constants C c ≠ x)
    (dx : V.D x ≠ 0) (a : Fin 8 → ℂ) (p : Pt) :
    let B := (valAt p).o (V.D x) + 2 * depth x p
    0 ≤ B ∧ ∀ i, contactAt x a p i ≤ B + 1 := by
  dsimp only
  by_cases neg : (valAt p).o x < 0
  · have nx : x ≠ 0 := fun z => mx 0 (by rw [z,map_zero])
    have n := inv_ne_zero nx
    have h := (regular_iff p V.D _ n (by rw [LocalOrder.invO _ nx];omega)).mp (V.preserves p)
    rw [Derivation.leibniz_inv,smul_eq_mul] at h
    have v := h (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 n)) dx)
    rw [LocalOrder.product _ (neg_ne_zero.mpr (pow_ne_zero 2 n)) dx,LocalOrder.neg,
      ord_power n,LocalOrder.invO _ nx] at v
    constructor
    · unfold depth;omega
    intro i
    cases i with
    | none => simp only [contactAt,depth];omega
    | some i =>
      have e := contact_finite mx a p i
      rw [contactAt] at e ⊢
      unfold depth at *
      omega
  have v : 0 ≤ (valAt p).o (V.D x) := (actual_mem (smooth_dvr C) p _).mp
    (V.preserves p x ((actual_mem (smooth_dvr C) p _).mpr (fun _ => le_of_not_gt neg))) dx
  have z : depth x p = 0 := by unfold depth;omega
  rw [z]
  refine ⟨by omega,?_⟩
  intro i
  cases i with
  | none => rw [contactAt,z];omega
  | some i =>
    rw [contactAt,z]
    by_cases pos : 0 < (valAt p).o (x-constants C (a i))
    · have h := (regular_iff p V.D _ (shift_nonzero mx _) pos).mp (V.preserves p)
      rw [map_sub,show V.D (constants C (a i)) = 0 from V.D.map_algebraMap _,sub_zero] at h
      have := h dx
      omega
    omega

lemma local_matches (V : VectorField C) {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) (dx : V.D x ≠ 0)
    {a b : Fin 8 → ℂ} (ia : Function.Injective a)
    (p : Pt) (par : ∀ i, (2:ℤ) ∣ contactAt x a p i + contactAt y b p i) :
    (∑ i, contactAt x a p i) ≤
      2*((valAt p).o (V.D x) + 2 * depth x p) + ∑ i, shared x y a b p i := by
  obtain ⟨nn,h⟩ := branch_budget V mx dx a p
  have sn (i : Marks) : 0 ≤ shared x y a b p i := by unfold shared;split <;> omega
  by_cases e : ∃ i, 0 < contactAt x a p i
  · obtain ⟨i,t⟩ := e
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ n =>
      le_antisymm (le_of_not_gt (fun g => n (contact_unique mx ia p j i g t))) (contact_nn mx a p j))]
    have u := Finset.single_le_sum (f := shared x y a b p) (fun j _ => sn j) (Finset.mem_univ i)
    have k := h i
    have l := par i
    have := contact_nn my b p i
    unfold shared at u ⊢
    split at u <;> omega
  push Not at e
  exact le_trans (Finset.sum_nonpos (fun i _ => e i))
    (add_nonneg (by omega) (Finset.sum_nonneg (fun i _ => sn i)))

lemma order_sum (T : Finset Pt) {f : K} (n : f ≠ 0)
    (sub : (principalOnCurve C f).support ⊆ T) :
    ∑ p ∈ T, (valAt p).o f = 0 := by
  rw [← Finset.sum_subset sub (fun p _ h => outside_order h)]
  exact principal_degree C f n

def coversMarks (T : Finset Pt) (x : K) (a : Fin 8 → ℂ) :=
  ∀ i, (principalOnCurve C (x-constants C (a i))).support ⊆ T

lemma global_matches (V : VectorField C) {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) (dx : V.D x ≠ 0)
    {a b : Fin 8 → ℂ} (ia : Function.Injective a)
    (par : ∀ p i, (2:ℤ) ∣ contactAt x a p i + contactAt y b p i)
    (T : Finset Pt) (cov : coversMarks T x a) (der : (principalOnCurve C (V.D x)).support ⊆ T) :
    5 * (∑ p ∈ T, depth x p) ≤ ∑ i, ∑ p ∈ T, shared x y a b p i := by
  have u := Finset.sum_le_sum (s := T) (fun p _ => local_matches V mx my dx ia p (par p))
  have e (i : Marks) : ∑ p ∈ T, contactAt x a p i = ∑ p ∈ T, depth x p := by
    cases i with
    | none => rfl
    | some i =>
      simp only [contactAt,Finset.sum_add_distrib,order_sum T (shift_nonzero mx (a i)) (cov i),zero_add]
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => e i),Finset.sum_const,
    Finset.card_univ,show Fintype.card Marks = 9 by decide,nsmul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    order_sum T dx der,← Finset.mul_sum,Finset.sum_comm (s := T)] at u
  omega

lemma omit_lightest (f : Marks → ℤ) (d : ℤ) (pos : 0 < d)
    (h : 5*d ≤ ∑ i, f i) : ∃ i, 4*d < ∑ j ∈ Finset.univ.erase i, f j := by
  classical
  obtain ⟨i,m,low⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have e := Finset.sum_le_sum low
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Marks = 9 by decide,nsmul_eq_mul] at e
  have s := Finset.sum_erase_add _ f m
  exact ⟨i,by omega⟩

abbrev BoxIdx (n : ℕ) := Fin (n+1) × Fin (n+1)
variable {n : ℕ}
def corner (n : ℕ) : BoxIdx n := (Fin.last n, Fin.last n)
def monomialBox {F : Type} [Field F] (x y : F) (j : (BoxIdx n)) :=
  x ^ j.1.val * y ^ j.2.val

def markedBox (a b : Fin 8 → ℂ) (j : (BoxIdx n)) : Marks → ℂ
  | none => if j = corner n then 1 else 0
  | some i => monomialBox (a i) (b i) j

def boxEval (x y : K) (c : (BoxIdx n) → ℂ) : K :=
  ∑ j, constants C (c j) * monomialBox x y j

lemma interpolateBox (a b : Fin 8 → ℂ) (T : Finset Marks) (small : T.card < (n+1)*(n+1)) :
    ∃ c : (BoxIdx n) → ℂ, (∃ j, c j ≠ 0) ∧
      ∀ k ∈ T, ∑ j, c j * markedBox a b j k = 0 := by
  classical
  let v : (BoxIdx n) → T → ℂ := fun j t => markedBox a b j t.val
  have h : ¬ LinearIndependent ℂ v := by
    intro u
    have le := u.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at le
    omega
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,e,j,n⟩ := h
  refine ⟨c,⟨j,n⟩,fun k m => ?_⟩
  have g := congrFun e (⟨k,m⟩ : T)
  rw [Finset.sum_apply] at g
  exact g

lemma boxEval_value {x y : K} {p : Pt} {u v : ℂ}
    (hx : Value p x u) (hy : Value p y v) (c : (BoxIdx n) → ℂ) :
    Value p (boxEval x y c) (∑ j, c j * monomialBox u v j) := by
  classical
  unfold boxEval
  suffices ∀ s : Finset (BoxIdx n), Value p (∑ j ∈ s, constants C (c j) * monomialBox x y j)
      (∑ j ∈ s, c j * monomialBox u v j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact value_zero (fun n => (n rfl).elim)
  | @insert j s m ih =>
    rw [Finset.sum_insert m,Finset.sum_insert m]
    exact ((value_scalar p (c j)).mul ((hx.pow _).mul (hy.pow _))).add ih

lemma boxEval_order {x y : K} (nx : x ≠ 0) (ny : y ≠ 0) (p : Pt) (c : (BoxIdx n) → ℂ)
    (k : ℤ) (h : k ≤ 0 ∨ (k = 1 ∧ 0 < depth x p ∧ 0 < depth y p ∧ c (corner n) = 0)) :
    (valAt p).atLeast (boxEval x y c) (k - (n:ℤ) * depth x p - (n:ℤ) * depth y p) := by
  apply ord_sum_bound
  intro j _
  by_cases z : c j = 0
  · simp [z,LocalOrder.atLeast]
  apply scale_order p (c j)
  intro _
  unfold monomialBox
  rw [LocalOrder.product _ (pow_ne_zero _ nx) (pow_ne_zero _ ny),ord_power nx,ord_power ny]
  have e : k ≤ 0 ∨ j ≠ corner n := by
    rcases h with l|⟨_,_,_,zero⟩
    · exact .inl l
    exact .inr (by intro eq;subst j;contradiction)
  have bound (i : Fin (n+1)) (z : K) :
      -(n:ℤ) * depth z p ≤ (i.val:ℤ) * (valAt p).o z ∧
      (i ≠ Fin.last n → 0 < depth z p → -(n:ℤ) * depth z p < (i.val:ℤ) * (valAt p).o z) := by
    have j : (i.val:ℤ) ≤ n := by omega
    unfold depth
    by_cases neg : (valAt p).o z < 0
    · rw [min_eq_left neg.le,neg_mul_neg]
      refine ⟨mul_le_mul_of_nonpos_right j neg.le,fun ne _ => ?_⟩
      exact mul_lt_mul_of_neg_right (lt_of_le_of_ne j (fun t => ne (Fin.ext (by simpa using t)))) neg
    rw [min_eq_right (le_of_not_gt neg),neg_zero,mul_zero]
    exact ⟨mul_nonneg (by omega) (le_of_not_gt neg),fun _ g => (lt_irrefl _ g).elim⟩
  obtain ⟨a,b⟩ := bound j.1 x
  obtain ⟨d,f⟩ := bound j.2 y
  simp only [neg_mul] at a b d f
  rcases h with h|⟨rfl,u,v,_⟩
  · omega
  by_cases t : j.1 = Fin.last n
  · have := f (fun w => (e.resolve_left (by decide)) (Prod.ext t w)) v
    omega
  have := b t u
  omega

lemma boxEval_shared {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) {a b : Fin 8 → ℂ} (p : Pt)
    (c : (BoxIdx n) → ℂ) (i : Marks) (h : ∑ j, c j * markedBox a b j i = 0)
    (u : 0 < contactAt x a p i) (v : 0 < contactAt y b p i) :
    (valAt p).atLeast (boxEval x y c) (1 - (n:ℤ) * depth x p - (n:ℤ) * depth y p) := by
  cases i with
  | none =>
    have nx : x ≠ 0 := fun z => mx 0 (by rw [z,map_zero])
    have ny : y ≠ 0 := fun z => my 0 (by rw [z,map_zero])
    apply boxEval_order nx ny
    exact .inr ⟨rfl,u,v,by simpa [markedBox] using h⟩
  | some i =>
    have hit {z : K} (mz : ∀ d, constants C d ≠ z) (t : Fin 8 → ℂ)
        (l : 0 < contactAt z t p (some i)) : depth z p = 0 ∧ Value p z (t i) := by
      have e := contact_finite mz t p i
      rw [contactAt] at l e
      have d : depth z p = 0 := by omega
      refine ⟨d,fun _ => ?_,fun _ => by omega⟩
      unfold depth at d;omega
    obtain ⟨zx,hx⟩ := hit mx a u
    obtain ⟨zy,hy⟩ := hit my b v
    have k := boxEval_value hx hy c
    simp only [markedBox] at h
    rw [h] at k
    have t := k.modP
    rw [map_zero,sub_zero] at t
    simpa [zx,zy] using t

lemma boxEval_vanish {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) {a b : Fin 8 → ℂ} (ia : Function.Injective a)
    (T : Finset Pt) (out : ∀ p ∉ T, depth x p = 0 ∧ depth y p = 0)
    (S : Finset Marks) (c : (BoxIdx n) → ℂ)
    (h : ∀ i ∈ S, ∑ j, c j * markedBox a b j i = 0)
    (big : (n:ℤ) * (∑ p ∈ T, depth x p) + (n:ℤ) * (∑ p ∈ T, depth y p) <
      ∑ i ∈ S, ∑ p ∈ T, shared x y a b p i) :
    boxEval x y c = 0 := by
  classical
  by_contra nf
  have nx : x ≠ 0 := fun z => mx 0 (by rw [z,map_zero])
  have ny : y ≠ 0 := fun z => my 0 (by rw [z,map_zero])
  let f := boxEval x y c
  have base (p : Pt) := boxEval_order nx ny p c 0 (.inl le_rfl) nf
  have localB (p : Pt) : (∑ i ∈ S, shared x y a b p i) - (n:ℤ)*depth x p - (n:ℤ)*depth y p ≤
      (valAt p).o f := by
    by_cases z : ∃ i ∈ S, 0 < contactAt x a p i ∧ 0 < contactAt y b p i
    · obtain ⟨i,m,u,v⟩ := z
      rw [Finset.sum_eq_single_of_mem i m]
      · rw [shared,if_pos ⟨u,v⟩]
        exact boxEval_shared mx my p c i (h i m) u v nf
      intro j _ ne
      exact if_neg (fun t => ne (contact_unique mx ia p j i t.1 u))
    push Not at z
    rw [Finset.sum_eq_zero (fun i mi => show shared x y a b p i = 0 from
      if_neg (fun t => (z i mi t.1).not_gt t.2))]
    exact base p
  let U := T ∪ (principalOnCurve C f).support
  have le : (∑ p ∈ T, (valAt p).o f) ≤ 0 := by
    rw [← order_sum U nf Finset.subset_union_right]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    intro p _ m
    obtain ⟨u,v⟩ := out p m
    simpa [u,v] using base p
  have bad := (Finset.sum_le_sum (s := T) (fun p _ => localB p)).trans le
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_comm] at bad
  omega

lemma best_three (f : Marks → ℤ) :
    ∃ S : Finset Marks, S.card = 3 ∧ ∑ i, f i ≤ 3 * ∑ i ∈ S, f i := by
  classical
  let U := (Finset.univ : Finset Marks)
  have c : U.card = 9 := by decide
  obtain ⟨i,mi,hi⟩ := Finset.exists_max_image U f (Finset.card_pos.mp (by omega))
  have ci : (U.erase i).card = 8 := by rw [Finset.card_erase_of_mem mi,c]
  obtain ⟨j,mj,hj⟩ := Finset.exists_max_image (U.erase i) f (Finset.card_pos.mp (by omega))
  have cj : ((U.erase i).erase j).card = 7 := by rw [Finset.card_erase_of_mem mj,ci]
  obtain ⟨k,mk,hk⟩ := Finset.exists_max_image ((U.erase i).erase j) f (Finset.card_pos.mp (by omega))
  have a := Finset.sum_le_card_nsmul _ _ _ hk
  rw [cj,nsmul_eq_mul] at a
  have b := Finset.sum_erase_add _ f mi
  have d := Finset.sum_erase_add _ f mj
  have e := hi j (Finset.mem_of_mem_erase mj)
  have g := hj k (Finset.mem_of_mem_erase mk)
  have ji := (Finset.mem_erase.mp mj).1
  have kj := (Finset.mem_erase.mp mk).1
  have ki := (Finset.mem_erase.mp (Finset.mem_erase.mp mk).2).1
  refine ⟨{i,j,k},by simp [ji.symm,ki.symm,kj.symm],?_⟩
  rw [Finset.sum_insert (by simp [ji.symm,ki.symm]),Finset.sum_insert (by simp [kj.symm]),
    Finset.sum_singleton]
  change (∑ t ∈ (U.erase i).erase j, f t) ≤ (7:ℤ)*f k at a
  unfold U at *
  omega

def BilinearRelation (x y : K) : Prop :=
  ∃ c : BoxIdx 1 → ℂ, (∃ j, c j ≠ 0) ∧ boxEval x y c = 0

lemma three_bound {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) {a b : Fin 8 → ℂ} (ia : Function.Injective a)
    (T : Finset Pt) (out : ∀ p ∉ T, depth x p = 0 ∧ depth y p = 0)
    (no : ¬ BilinearRelation x y) (S : Finset Marks) (hs : S.card ≤ 3) :
    (∑ i ∈ S, ∑ p ∈ T, shared x y a b p i) ≤ (∑ p ∈ T, depth x p) + ∑ p ∈ T, depth y p := by
  by_contra! big
  obtain ⟨c,nz,hc⟩ := interpolateBox (n := 1) a b S (by omega)
  exact no ⟨c,nz,boxEval_vanish mx my ia T out S c hc (by simpa using big)⟩

def mapDegree (x : K) := ∑ p ∈ (principalOnCurve C x).support, depth x p

theorem graph_control (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i))) :
    (∃ c : BoxIdx 2 → ℂ, (∃ j, c j ≠ 0) ∧ boxEval x y c = 0 ∧
      ∃ i : Marks, ∀ k ∈ Finset.univ.erase i, ∑ j, c j * markedBox a b j k = 0) ∧
    (¬ BilinearRelation x y → 2 * max (mapDegree x) (mapDegree y) ≤
      3 * min (mapDegree x) (mapDegree y)) := by
  classical
  have moving' (z : K) (n : V.D z ≠ 0) (t : ℂ) : constants C t ≠ z := by
    intro e
    apply n
    rw [← e];exact V.D.map_algebraMap t
  have mx := moving' x dx
  have my := moving' y dy
  let W := fun (z : K) (u : Fin 8 → ℂ) => (principalOnCurve C z).support ∪
    ((principalOnCurve C (V.D z)).support ∪
      Finset.univ.biUnion (fun i => (principalOnCurve C (z-constants C (u i))).support))
  let T := W x a ∪ W y b
  have cover (z : K) (u : Fin 8 → ℂ) (s : W z u ⊆ T) :
      (principalOnCurve C z).support ⊆ T ∧
      (principalOnCurve C (V.D z)).support ⊆ T ∧ coversMarks T z u := by
    refine ⟨Finset.subset_union_left.trans s,
      Finset.subset_union_left.trans (Finset.subset_union_right.trans s),?_⟩
    intro i p m
    exact s (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)))
  obtain ⟨sx,tx,ux⟩ := cover x a Finset.subset_union_left
  obtain ⟨sy,ty,uy⟩ := cover y b Finset.subset_union_right
  have out (p : Pt) (m : p ∉ T) : depth x p = 0 ∧ depth y p = 0 := by
    unfold depth
    rw [outside_order (f := x) (fun e => m (sx e)),outside_order (f := y) (fun e => m (sy e))]
    simp
  have par := parity_contact mx my ia ib r eq
  have h := global_matches V mx my dx ia par T ux tx
  have k := global_matches V my mx dy ib (fun p i => by rw [add_comm];exact par p i) T uy ty
  have symm (p : Pt) (i) : shared y x b a p i = shared x y a b p i := by
    simp [shared,and_comm]
  simp_rw [symm] at k
  let d := max (∑ p ∈ T, depth x p) (∑ p ∈ T, depth y p)
  have pos : 0 < d := by
    obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) x mx
    have mp : p ∈ T := sx (Finsupp.mem_support_iff.mpr hp.ne)
    change (valAt p).o x < 0 at hp
    apply lt_of_lt_of_le _ (le_max_left _ _)
    exact lt_of_lt_of_le (show 0 < depth x p by unfold depth;omega)
      (Finset.single_le_sum (f := depth x) (fun q _ => by unfold depth;omega) mp)
  constructor
  · obtain ⟨i,hi⟩ := omit_lightest (fun i => ∑ p ∈ T, shared x y a b p i) d pos
      (by unfold d;omega)
    obtain ⟨c,n,hc⟩ := interpolateBox (n := 2) a b (Finset.univ.erase i)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ];decide)
    exact ⟨c,n,boxEval_vanish mx my ia T out _ c hc (by push_cast;unfold d at hi;omega),i,hc⟩
  intro no
  obtain ⟨S,card,hi⟩ := best_three (fun i => ∑ p ∈ T, shared x y a b p i)
  have le := three_bound (b := b) mx my ia T out no S card.le
  have deg (z : K) (m : (principalOnCurve C z).support ⊆ T) : mapDegree z = ∑ p ∈ T, depth z p := by
    apply Finset.sum_subset m
    intro p _ mp
    unfold depth
    rw [outside_order mp];simp
  rw [deg x sx,deg y sy]
  omega

lemma degree_on {z : K} {T : Finset Pt} (m : (principalOnCurve C z).support ⊆ T) :
    mapDegree z = ∑ p ∈ T, depth z p := by
  apply Finset.sum_subset m
  intro p _ mp
  unfold depth
  rw [outside_order mp];simp

lemma linear_order (x : K) (p : Pt) (a b : ℂ) :
    (valAt p).atLeast (constants C a * x + constants C b) (-depth x p) := by
  have z : -depth x p ≤ 0 := by unfold depth;omega
  apply (valAt p).add
  · apply scale_order p a
    intro _;unfold depth;omega
  exact fun n => z.trans ((value_scalar p b).reg n)

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma linear_indep {x : K} (mx : ∀ c, constants C c ≠ x) {a b : ℂ}
    (e : constants C a * x + constants C b = 0) : a = 0 ∧ b = 0 := by
  by_cases h : a = 0
  · rw [h,map_zero,zero_mul,zero_add] at e
    exact ⟨h,(map_eq_zero_iff _ (constants C).injective).mp e⟩
  have n := (map_ne_zero_iff _ (constants C).injective).mpr h
  exfalso
  apply mx (-b/a)
  rw [map_div₀,map_neg,div_eq_iff n,mul_comm x]
  exact (eq_neg_of_add_eq_zero_left e).symm

open scoped ComplexConjugate

end Geometry017.Direct
end
end

/-! ### FibreTransfer017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma contact_total {x : K} (mx : ∀ c, constants C c ≠ x)
    (a : Fin 8 → ℂ) {T : Finset Pt} (sx : (principalOnCurve C x).support ⊆ T)
    (cov : coversMarks T x a) (i : Marks) :
    ∑ p ∈ T, contactAt x a p i = mapDegree x := by
  rw [degree_on sx]
  cases i with
  | none => rfl
  | some i =>
    simp only [contactAt,Finset.sum_add_distrib,order_sum T (shift_nonzero mx (a i)) (cov i),zero_add]

lemma fibre_coordinate {x : K} (mx : ∀ c, constants C c ≠ x)
    (a : Fin 8 → ℂ) (i : Marks) :
    ∃ t : K, t ≠ 0 ∧ baseField x ≤ baseField t ∧
      ∀ p, 0 < contactAt x a p i → (valAt p).o t = contactAt x a p i := by
  cases i with
  | none =>
    have nx : x ≠ 0 := fun e => mx 0 (by rw [e,map_zero])
    refine ⟨x⁻¹,inv_ne_zero nx,?_,?_⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      simpa using (baseField x⁻¹).inv_mem (base_mem x⁻¹)
    intro p h
    rw [LocalOrder.invO _ nx]
    simp only [contactAt,depth] at h ⊢
    omega
  | some i =>
    refine ⟨_,shift_nonzero mx (a i),?_,?_⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      let F := baseField (x-constants C (a i))
      have h := F.add_mem (base_mem (x-constants C (a i)))
        (show constants C (a i) ∈ F from F.algebraMap_mem _)
      rwa [sub_add_cancel] at h
    intro p h
    rw [contact_finite mx] at h ⊢
    omega

def sectionOrder (x y f : K) (p : Pt) : ℤ :=
  (valAt p).o f + depth x p + depth y p

lemma rational_transfer {x y f : K} (mx : ∀ c, constants C c ≠ x)
    (ny : y ≠ 0) (nf : f ≠ 0) (hy : y ∈ baseField x) (hf : f ∈ baseField x)
    (a : Fin 8 → ℂ) (i : Marks) (q : Pt) (hq : 0 < contactAt x a q i)
    (hit : 0 < sectionOrder x y f q) (p : Pt) (hp : 0 < contactAt x a p i) :
    contactAt x a p i ≤ sectionOrder x y f p := by
  classical
  obtain ⟨t,nt,sub,ht⟩ := fibre_coordinate mx a i
  let S : Finset Pt := {p,q}
  have pos (r : Pt) (m : r ∈ S) : 0 < (valAt r).o t := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact (ht _ hp).symm ▸ hp
    exact (ht _ hq).symm ▸ hq
  have ne : S.Nonempty := ⟨p,by simp [S]⟩
  have pole (u : K) (n : u ≠ 0) (m : u ∈ baseField x) :
      ∃ k : ℤ, ∀ r ∈ S, depth u r = k * (valAt r).o t := by
    obtain ⟨k,e⟩ := rational_orders S ne nt pos n (sub m)
    refine ⟨-min k 0,fun r mr => ?_⟩
    unfold depth
    rw [e _ mr,neg_mul]
    rcases le_total k 0 with h|h
    · rw [min_eq_left h,min_eq_left (mul_nonpos_of_nonpos_of_nonneg h (pos _ mr).le)]
    rw [min_eq_right h,min_eq_right (mul_nonneg h (pos _ mr).le),zero_mul]
  obtain ⟨j,ej⟩ := pole x (fun e => mx 0 (by rw [e,map_zero])) (base_mem x)
  obtain ⟨k,ek⟩ := pole y ny hy
  obtain ⟨l,el⟩ := rational_orders S ne nt pos nf (sub hf)
  have eq (r : Pt) (mr : r ∈ S) : sectionOrder x y f r = (l+j+k) * (valAt r).o t := by
    unfold sectionOrder
    rw [el r mr,ej r mr,ek r mr,add_mul,add_mul]
  rw [eq q (by simp [S]),ht q hq] at hit
  have u : 0 < l+j+k := pos_of_mul_pos_left hit hq.le
  rw [eq p (by simp [S]),ht p hp]
  exact le_mul_of_one_le_left hp.le u

def FullMark (x y : K) (a b : Fin 8 → ℂ) (i : Marks) : Prop :=
  ∀ c : BoxIdx 1 → ℂ, boxEval x y c ≠ 0 →
    (∑ j, c j * markedBox a b j i) = 0 →
    ∀ p, 0 < contactAt x a p i → contactAt x a p i ≤ sectionOrder x y (boxEval x y c) p

lemma full_of_rational {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) (mem : y ∈ baseField x)
    (a b : Fin 8 → ℂ) (i : Marks) (q : Pt)
    (u : 0 < contactAt x a q i) (v : 0 < contactAt y b q i) : FullMark x y a b i := by
  intro c nf h
  have ny : y ≠ 0 := fun e => my 0 (by rw [e,map_zero])
  have hf : boxEval x y c ∈ baseField x := by
    apply sum_mem
    intro j _
    let E := baseField x
    exact E.mul_mem (E.algebraMap_mem _) (E.mul_mem (pow_mem (base_mem x) _) (pow_mem mem _))
  apply rational_transfer mx ny nf mem hf a i q u
  have k := boxEval_shared mx my q c i h u v nf
  unfold sectionOrder
  omega

theorem three_full {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) {a b : Fin 8 → ℂ} (ia : Function.Injective a)
    (T : Finset Pt) (sx : (principalOnCurve C x).support ⊆ T)
    (sy : (principalOnCurve C y).support ⊆ T) (cov : coversMarks T x a)
    (small : mapDegree y < 2 * mapDegree x)
    (S : Finset Marks) (card : S.card = 3) (full : ∀ i ∈ S, FullMark x y a b i) :
    BilinearRelation x y := by
  classical
  obtain ⟨c,n,h⟩ := interpolateBox (n := 1) a b S (by omega)
  refine ⟨c,n,?_⟩
  by_contra nf
  have nx : x ≠ 0 := fun z => mx 0 (by rw [z,map_zero])
  have ny : y ≠ 0 := fun z => my 0 (by rw [z,map_zero])
  let f := boxEval x y c
  have base (p : Pt) : 0 ≤ sectionOrder x y f p := by
    have k := boxEval_order nx ny p c 0 (.inl le_rfl) nf
    unfold sectionOrder f;omega
  have bound (p : Pt) : ∑ i ∈ S, contactAt x a p i ≤ sectionOrder x y f p := by
    by_cases e : ∃ i ∈ S, 0 < contactAt x a p i
    · obtain ⟨i,mi,u⟩ := e
      rw [Finset.sum_eq_single_of_mem i mi (fun j _ ne =>
        le_antisymm (le_of_not_gt (fun v => ne (contact_unique mx ia p j i v u))) (contact_nn mx a p j))]
      exact full i mi c nf (h i mi) p u
    push Not at e
    exact (Finset.sum_nonpos e).trans (base p)
  let U := T ∪ (principalOnCurve C f).support
  have ht := Finset.sum_le_sum (s := T) (fun p _ => bound p)
  have le : ∑ p ∈ T, sectionOrder x y f p ≤ ∑ p ∈ U, sectionOrder x y f p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun p _ _ => base p)
  have hh := ht.trans le
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => contact_total mx a sx cov i),
      Finset.sum_const,card,nsmul_eq_mul] at hh
  simp only [sectionOrder,Finset.sum_add_distrib] at hh
  rw [order_sum U nf Finset.subset_union_right,← degree_on (sx.trans Finset.subset_union_left),
    ← degree_on (sy.trans Finset.subset_union_left)] at hh
  omega

lemma shared_many {x y : K} (mx : ∀ c, constants C c ≠ x)
    (a b : Fin 8 → ℂ) (T : Finset Pt) (sx : (principalOnCurve C x).support ⊆ T)
    (cov : coversMarks T x a) (pos : 0 < mapDegree x)
    (hits : 5 * mapDegree x ≤ ∑ i, ∑ p ∈ T, shared x y a b p i) :
    ∃ S : Finset Marks, S.card = 5 ∧
      ∀ i ∈ S, ∃ p, 0 < contactAt x a p i ∧ 0 < contactAt y b p i := by
  classical
  let P := fun i => ∃ p, 0 < contactAt x a p i ∧ 0 < contactAt y b p i
  let S := Finset.univ.filter P
  have le (i : Marks) : ∑ p ∈ T, shared x y a b p i ≤ mapDegree x := by
    rw [← contact_total mx a sx cov i]
    apply Finset.sum_le_sum
    intro p _
    unfold shared
    split
    · rename_i h;exact h.1
    exact contact_nn mx a p i
  have e : (∑ i ∈ S, ∑ p ∈ T, shared x y a b p i) =
      ∑ i, ∑ p ∈ T, shared x y a b p i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ m
    exact Finset.sum_eq_zero fun p _ => if_neg (fun h =>
      m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,h⟩))
  rw [← e] at hits
  have h := hits.trans (Finset.sum_le_card_nsmul S _ _ (fun i _ => le i))
  rw [nsmul_eq_mul] at h
  have big : 5 ≤ S.card := by
    by_contra! n
    exact (not_lt.mpr h) (mul_lt_mul_of_pos_right (by omega) pos)
  obtain ⟨U,s,u⟩ := Finset.exists_subset_card_eq big
  exact ⟨U,u,fun i m => (Finset.mem_filter.mp (s m)).2⟩

theorem rational_graph (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i)))
    (mem : y ∈ baseField x) : BilinearRelation x y := by
  classical
  by_contra no
  have ratio := (graph_control V dx dy a b ia ib r eq).2 no
  have moving' (z : K) (n : V.D z ≠ 0) (t : ℂ) : constants C t ≠ z := by
    intro e
    apply n
    rw [← e];exact V.D.map_algebraMap t
  have mx := moving' x dx
  have my := moving' y dy
  let W := fun (z : K) (u : Fin 8 → ℂ) => (principalOnCurve C z).support ∪
    ((principalOnCurve C (V.D z)).support ∪
      Finset.univ.biUnion (fun i => (principalOnCurve C (z-constants C (u i))).support))
  let T := W x a ∪ W y b
  have cover (z : K) (u : Fin 8 → ℂ) (s : W z u ⊆ T) :
      (principalOnCurve C z).support ⊆ T ∧
      (principalOnCurve C (V.D z)).support ⊆ T ∧ coversMarks T z u := by
    refine ⟨Finset.subset_union_left.trans s,
      Finset.subset_union_left.trans (Finset.subset_union_right.trans s),?_⟩
    intro i p m
    exact s (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)))
  obtain ⟨sx,tx,ux⟩ := cover x a Finset.subset_union_left
  obtain ⟨sy,_,_⟩ := cover y b Finset.subset_union_right
  have pos : 0 < mapDegree x := by
    obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) x mx
    have mp : p ∈ T := sx (Finsupp.mem_support_iff.mpr hp.ne)
    change (valAt p).o x < 0 at hp
    rw [degree_on sx]
    exact lt_of_lt_of_le (show 0 < depth x p by unfold depth;omega)
      (Finset.single_le_sum (f := depth x) (fun q _ => by unfold depth;omega) mp)
  have h := global_matches V mx my dx ia (parity_contact mx my ia ib r eq) T ux tx
  rw [← degree_on sx] at h
  obtain ⟨S,card,hit⟩ := shared_many mx a b T sx ux pos h
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  apply no
  apply three_full (b := b) mx my ia T sx sy ux (by omega) U size
  intro i m
  obtain ⟨q,u,v⟩ := hit i (sub m)
  exact full_of_rational mx my mem a b i q u v

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma quad_indep {x : K} (mx : ∀ c, constants C c ≠ x) (a b c : ℂ)
    (h : constants C a + constants C b * x + constants C c * x^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases n : c = 0
  · rw [n,map_zero,zero_mul,add_zero,add_comm] at h
    obtain ⟨u,v⟩ := linear_indep mx h
    exact ⟨v,u,n⟩
  have nc := (map_ne_zero_iff _ (constants C).injective).mpr n
  have sq : (2*constants C c*x + constants C b)^2 = constants C (b^2 - 4*c*a) := by
    rw [map_sub,map_mul,map_mul,map_pow,map_ofNat]
    linear_combination 4 * constants C c * h
  obtain ⟨t,u⟩ := square_constant sq
  exfalso
  apply mx ((t-b)/(2*c))
  rw [map_div₀,map_sub,map_mul,map_ofNat,div_eq_iff (mul_ne_zero (by norm_num) nc),u]
  ring

def rowValue (x : K) (c : BoxIdx 2 → ℂ) (j : Fin 3) : K :=
  constants C (c (0,j)) + constants C (c (1,j))*x + constants C (c (2,j))*x^2

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma row_mem (x : K) (c : BoxIdx 2 → ℂ) (j : Fin 3) :
    rowValue x c j ∈ baseField x := by
  let E := baseField x
  exact E.add_mem (E.add_mem (E.algebraMap_mem _) (E.mul_mem (E.algebraMap_mem _) (base_mem x)))
    (E.mul_mem (E.algebraMap_mem _) (pow_mem (base_mem x) 2))

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma row_eval (x y : K) (c : BoxIdx 2 → ℂ) :
    boxEval x y c = rowValue x c 2*y^2 + rowValue x c 1*y + rowValue x c 0 := by
  unfold boxEval
  rw [Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_three,
    Fin.sum_univ_three,Fin.sum_univ_three]
  norm_num [rowValue,monomialBox]
  ring

def GenuineQuadratic (x y : K) : Prop :=
  y ∉ baseField x ∧ ∃ c : BoxIdx 2 → ℂ,
    rowValue x c 2 ≠ 0 ∧ boxEval x y c = 0 ∧
    ¬ ∃ t : K, t ∈ baseField x ∧
      t^2 = rowValue x c 1 ^ 2 - 4 * rowValue x c 2 * rowValue x c 0

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma genuine_of_relation {x y : K} (mx : ∀ t, constants C t ≠ x)
    (ny : y ∉ baseField x) (c : BoxIdx 2 → ℂ) (nz : ∃ j, c j ≠ 0)
    (h : boxEval x y c = 0) : GenuineQuadratic x y := by
  let E := baseField x
  have m := row_mem x c
  let A := rowValue x c 2
  let B := rowValue x c 1
  let F := rowValue x c 0
  have e : A*y^2 + B*y + F = 0 := (row_eval x y c).symm.trans h
  have na : A ≠ 0 := by
    intro z
    rw [z,zero_mul,zero_add] at e
    have b : B = 0 := by
      by_contra nb
      apply ny
      have ey : y = -F/B := by
        rw [eq_div_iff nb,mul_comm];exact eq_neg_of_add_eq_zero_left e
      rw [ey]
      exact E.div_mem (E.neg_mem (m 0)) (m 1)
    rw [b,zero_mul,zero_add] at e
    have all (j : Fin 3) : rowValue x c j = 0 := by
      fin_cases j
      · exact e
      · exact b
      · exact z
    obtain ⟨⟨i,j⟩,n⟩ := nz
    obtain ⟨u,v,w⟩ := quad_indep mx _ _ _ (all j)
    apply n
    fin_cases i
    · exact u
    · exact v
    · exact w
  refine ⟨ny,c,na,h,?_⟩
  rintro ⟨t,mt,ht⟩
  have eq : (2*A*y + B)^2 = t^2 := by
    rw [ht]
    change _ = B^2 - 4*A*F
    linear_combination 4 * A * e
  have mem : 2*A*y + B ∈ E := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with u|u
    · rw [u];exact mt
    rw [u];exact E.neg_mem mt
  have nt : (2:K)*A ≠ 0 := mul_ne_zero (by norm_num) na
  apply ny
  have v := E.div_mem (E.sub_mem mem (m 1)) (E.mul_mem (show (2:K) ∈ E by
    simpa only [one_add_one_eq_two] using E.add_mem E.one_mem E.one_mem) (m 2))
  change (2*A*y + B - B)/(2*A) ∈ E at v
  rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ nt] at v

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma bilinear_swap {x y : K} (h : BilinearRelation x y) : BilinearRelation y x := by
  obtain ⟨c,⟨⟨i,j⟩,n⟩,e⟩ := h
  refine ⟨fun z => c (z.2,z.1),⟨(j,i),n⟩,?_⟩
  unfold boxEval at e ⊢
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rw [Fintype.sum_prod_type] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change constants C (c (i,j)) * (y ^ j.val * x ^ i.val) = _
  rw [mul_comm (y ^ j.val)];rfl

theorem graph_dichotomy (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i))) :
    BilinearRelation x y ∨ (GenuineQuadratic x y ∧ GenuineQuadratic y x) := by
  by_cases h : BilinearRelation x y
  · exact Or.inl h
  have swap (i) : r i ^ 2 = (y-constants C (b i))*(x-constants C (a i)) := by
    rw [eq,mul_comm]
  have mx : ∀ t, constants C t ≠ x := fun t e => dx (by rw [← e];exact V.D.map_algebraMap t)
  have my : ∀ t, constants C t ≠ y := fun t e => dy (by rw [← e];exact V.D.map_algebraMap t)
  obtain ⟨c,n,e,_⟩ := (graph_control V dx dy a b ia ib r eq).1
  obtain ⟨d,k,u,_⟩ := (graph_control V dy dx b a ib ia r swap).1
  exact .inr ⟨genuine_of_relation mx (fun z => h (rational_graph V dx dy a b ia ib r eq z)) c n e,
    genuine_of_relation my (fun z => h (bilinear_swap (rational_graph V dy dx b a ib ia r swap z))) d k u⟩

open scoped ComplexConjugate

end Geometry017.Direct
end
end
