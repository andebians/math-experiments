import DistanceCurves.Generic.LocalOrders

/-!
# The degree of a principal divisor is zero

`principal_degree`: the orders of a nonzero rational function on a smooth proper curve add up to zero.
The proof compares dimensions. The functions whose poles are bounded by a divisor `E` span a space of
dimension at most `deg E + 1` (`bounded_span`). If `f` had more zeros than poles, then the powers of
`f` times functions with prescribed orders at the zeros of `f` would be too many independent functions
(`independent_powers`, `count_powers`).
-/

set_option autoImplicit false

/-! ### Bound017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

abbrev valAt (p : Pt) := actualOrder (smooth_dvr C) p

lemma scale_order (p : Pt) {f : K} {n : ℤ} (a : ℂ) (h : (valAt p).atLeast f n) :
    (valAt p).atLeast (a • f) n := by
  change (valAt p).atLeast (constants C a*f) n
  intro ne
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp ne
  rw [(valAt p).product u v,scalar_value p a (fun e => u (by simp [e])),zero_add]
  exact h v

lemma cancel_lead (p : Pt) {f g : K} (ng : g ≠ 0)
    (h : (valAt p).atLeast f ((valAt p).o g)) :
    ∃ a : ℂ, (valAt p).atLeast (f-a • g) ((valAt p).o g + 1) := by
  let L := valAt p
  have div : inStalk C p (f/g) := by
    apply (actual_mem (smooth_dvr C) p _).mpr
    intro d
    have nf : f ≠ 0 := fun e => d (by simp [e])
    rw [LocalOrder.divO _ nf ng]
    exact sub_nonneg.mpr (h nf)
  obtain ⟨a,r⟩ := actual_residue (smooth_dvr C) p _ div
  refine ⟨a,?_⟩
  have m := L.mul r (show L.atLeast g (L.o g) from fun _ => le_rfl)
  rw [sub_mul,div_mul_cancel₀ f ng,add_comm] at m
  exact m

def boundedBy (E : Pt → ℕ) (f : K) : Prop :=
  ∀ p, (valAt p).atLeast f (-(E p:ℤ))

lemma bounded_sub {E : Pt → ℕ} {f g : K} (h : boundedBy E f) (k : boundedBy E g) (a : ℂ) :
    boundedBy E (f-a • g) := by
  intro p
  rw [sub_eq_add_neg,← neg_smul]
  exact (valAt p).add (h p) (scale_order p (-a) (k p))

theorem bounded_span (s : Finset Pt) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) :
    ∃ B : Finset K, B.card ≤ (∑ p ∈ s, E p) + 1 ∧
      ∀ f, boundedBy E f → f ∈ Submodule.span ℂ (B : Set K) := by
  classical
  generalize hn : ∑ p ∈ s, E p = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases z : ∀ p, E p = 0
    · refine ⟨{1}, by simp, fun f hf => ?_⟩
      obtain ⟨c,rfl⟩ := constant_of_all_stalks f (fun p =>
        (actual_mem (smooth_dvr C) p _).mpr (by simpa [z] using hf p))
      have m : (1:K) ∈ Submodule.span ℂ (({1} : Finset K) : Set K) :=
        Submodule.subset_span (by simp)
      have k := Submodule.smul_mem _ c m
      change constants C c * 1 ∈ _ at k
      rwa [mul_one] at k
    push Not at z
    obtain ⟨p,hp⟩ := z
    have mem : p ∈ s := Classical.byContradiction fun h => hp (out p h)
    let F := fun q => E q - if q = p then 1 else 0
    have step : (∑ q ∈ s, F q) + 1 = n := by
      have eq : E = fun q => F q + (if q = p then 1 else 0) := by
        funext q
        by_cases e : q = p
        · subst q; simp [F,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]
        simp [F,e]
      conv at hn => lhs; arg 2; rw [eq]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos mem] at hn
      exact hn
    obtain ⟨B,hB,b⟩ := ih _ (Nat.lt_of_succ_le step.le) F
      (fun q m => by simp [F,out q m]) rfl
    have smaller (f : K) (hf : boundedBy E f)
        (u : (valAt p).atLeast f (-(E p:ℤ)+1)) : boundedBy F f := by
      intro q
      by_cases e : q = p
      · subst q
        intro ne
        have := u ne
        simp only [F,if_true]
        omega
      simpa [F,e] using hf q
    by_cases ex : ∃ g : K, boundedBy E g ∧ g ≠ 0 ∧ (valAt p).o g = -(E p:ℤ)
    · obtain ⟨g,hg,ng,v⟩ := ex
      refine ⟨insert g B, (Finset.card_insert_le _ _).trans (by omega), fun f hf => ?_⟩
      obtain ⟨a,r⟩ := cancel_lead p ng (f := f) (by rw [v]; exact hf p)
      rw [v] at r
      let M := Submodule.span ℂ ((insert g B : Finset K) : Set K)
      have m : f-a • g ∈ M := (Submodule.span_mono (show (B : Set K) ⊆
          ((insert g B : Finset K) : Set K) from fun x hx => Finset.mem_insert_of_mem hx))
          (b _ (smaller _ (bounded_sub hf hg a) r))
      have k : g ∈ M := Submodule.subset_span (by simp)
      change f ∈ M
      simpa using M.add_mem m (M.smul_mem a k)
    refine ⟨B,by omega,fun f hf => b _ (smaller f hf ?_)⟩
    intro ne
    have a := hf p ne
    have t : (valAt p).o f ≠ -(E p:ℤ) := fun e => ex ⟨f,hf,ne,e⟩
    omega

theorem count_bound {ι : Type} [Fintype ι] (b : ι → K) (li : LinearIndependent ℂ b)
    (s : Finset Pt) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) (ok : ∀ i, boundedBy E (b i)) :
    Fintype.card ι ≤ (∑ p ∈ s, E p) + 1 := by
  classical
  obtain ⟨B,hB,m⟩ := bounded_span s E out
  let M := Submodule.span ℂ (B : Set K)
  let v : ι → M := fun i => ⟨b i,m _ (ok i)⟩
  have hl : LinearIndependent ℂ v := LinearIndependent.of_comp M.subtype li
  have le : Module.finrank ℂ M ≤ B.card := by
    simpa using (finrank_span_le_card (R := ℂ) (B : Set K))
  exact hl.fintype_card_le_finrank.trans (le.trans hB)
end Geometry017.Direct
end
end

/-! ### Separate017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory TopologicalSpace

lemma lift_range {A B F : Type} [CommRing A] [CommRing B] [Field F]
    (i : A →+* F) (j : B →+* F) (inj : Function.Injective j)
    (h : ∀ a, ∃ b, j b = i a) : ∃ g : A →+* B, j.comp g = i := by
  choose u hu using h
  let g : A →+* B := {
    toFun := u
    map_one' := inj (by simp [hu])
    map_zero' := inj (by simp [hu])
    map_add' := fun x y => inj (by simp [hu])
    map_mul' := fun x y => inj (by simp [hu]) }
  exact ⟨g,RingHom.ext hu⟩

lemma spec_left_cancel {A B R : CommRingCat} (i : A ⟶ B) (inj : Function.Injective i.hom)
    {u v : Spec A ⟶ Spec R} (e : Spec.map i ≫ u = Spec.map i ≫ v) : u = v := by
  have k : Spec.preimage u ≫ i = Spec.preimage v ≫ i := by
    apply Spec.map_injective
    rwa [Spec.map_comp,Spec.map_comp,Spec.map_preimage,Spec.map_preimage]
  have eq : Spec.preimage u = Spec.preimage v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply inj
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom k) x
  exact (Spec.map_preimage u).symm.trans ((congrArg Spec.map eq).trans (Spec.map_preimage v))

variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem separate (p q : ClosedPt C) (ne : p ≠ q) :
    ∃ f : K, inStalk C q f ∧ ¬inStalk C p f := by
  by_contra! h
  let A := C.left.presheaf.stalk p.val
  let B := C.left.presheaf.stalk q.val
  have := smooth_dvr C p
  let i := CommRingCat.ofHom (algebraMap A K)
  have inj := IsFractionRing.injective A K
  obtain ⟨u,hu⟩ := lift_range (algebraMap B K) (algebraMap A K) inj
    (fun a => h _ ⟨a,rfl⟩)
  let g := Spec.map (CommRingCat.ofHom u) ≫ C.left.fromSpecStalk q.val
  let η := C.left.fromSpecStalk (genericPoint C.left)
  let l := C.left.fromSpecStalk p.val
  have eq : Spec.map i ≫ g = η := by
    have j : CommRingCat.ofHom u ≫ i =
        C.left.presheaf.stalkSpecializes (genericPoint_specializes q.val) :=
      CommRingCat.hom_ext hu
    unfold g
    rw [← Category.assoc,← Spec.map_comp,j,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have el : Spec.map i ≫ l = η :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes p.val)
  have sq : CommSq η (Spec.map i) C.hom (l ≫ C.hom) := by
    constructor
    rw [← Category.assoc,el]
  have ge : g ≫ C.hom = l ≫ C.hom := by
    apply spec_left_cancel i inj
    rw [← Category.assoc (Spec.map i) g C.hom,eq,← Category.assoc (Spec.map i) l C.hom,el]
  have ss : Subsingleton sq.LiftStruct := IsSeparated.valuativeCriterion C.hom
    (ValuativeCommSq.mk A K _ _ sq)
  have gl : g = l := congrArg CommSq.LiftStruct.l
    (ss.elim ⟨g,eq,ge⟩ ⟨l,el,rfl⟩)
  have m : p.val ∈ Set.range (C.left.fromSpecStalk q.val) := by
    refine ⟨Spec.map (CommRingCat.ofHom u) (IsLocalRing.closedPoint A),?_⟩
    change g (IsLocalRing.closedPoint A) = p.val
    rw [gl]
    exact Scheme.fromSpecStalk_closedPoint
  rw [Scheme.range_fromSpecStalk] at m
  have sp : p.val ⤳ q.val := m
  exact ne (Subtype.ext (Eq.symm (sp.mem_closed p.property (Set.mem_singleton _))))
end Geometry017.Direct
end
end

/-! ### Jets017 -/

section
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
end
end

/-! ### Independent017 -/

section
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
end
end

/-! ### Heights017 -/

section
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
end
end

/-! ### Degree017 -/

section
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
end
end

/-! ### AxisDegree017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable (C : Model) [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]

def curveDivisors : Divisors C :=
  have := noeth_of_proper C
  divisorsOfDegree (smooth_dvr C) (principal_degree C)

theorem inputs_from_vector (V : VectorField C) : FibreInput V.D ∧ PlaneInput V.D :=
  curve_inputs (curveDivisors C) V

def VectorGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → Nonempty (VectorField X)

theorem smooth_of_vector (h : VectorGoal) : SmoothGeometry := by
  intro X inst pr sm g
  exact ⟨principal_degree X,h X g⟩

theorem axis_of_vector (h : VectorGoal) :
    ∀ (m : ℕ) (a : Fin m → ℝ), 8 ≤ m → Function.Injective a →
    ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
    PresentsCurve X r → ∀ x q : X.left.functionField,
    (∀ i, r i^2 = (x-constants X (a i))^2+q) → genus X ≤ 1 → q = 0 :=
  axis_smooth (smooth_of_vector h)
end Geometry017.Direct
end
end

/-! ### Finish017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar

theorem signed_of_vector (h : VectorGoal) (m : ℕ) (a : Fin m → ℝ)
    (hm : 8 ≤ m) (ha : Function.Injective a)
    (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField)
    (model : PresentsCurve C r)
    (lift : ∃ x q : C.left.functionField, ∀ i, r i ^ 2 = (x - constants C (a i))^2 + q)
    (g : genus C ≤ 1) : Signed (fun i => constants C (a i)) r := by
  obtain ⟨x,q,eq⟩ := lift
  have zero := axis_of_vector h m a hm ha C r model x q eq g
  rw [signed_iff]
  exact ⟨x,fun i => by simpa [zero] using eq i⟩

theorem graph_from_vector {C : Model} [IsIntegral C.left] (V : VectorField C)
    {m : ℕ} (hm : 8 ≤ m) (a b : Fin m → ℂ) (ia : Function.Injective a)
    (ib : Function.Injective b) (r : Fin m → C.left.functionField) (model : PresentsCurve C r)
    (z w : C.left.functionField)
    (eq : ∀ i, r i^2 = (z-constants C (a i))*(w-constants C (b i))) :
    V.D z ≠ 0 ∧ V.D w ≠ 0 := by
  have := model.1
  have := model.2.1
  let E := IntermediateField.adjoin ℂ (Set.range r)
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro y (⟨c,rfl⟩ | h)
    · exact E.algebraMap_mem c
    · exact IntermediateField.subset_adjoin ℂ (Set.range r) h
  rw [model.2.2.2] at sub
  have gen : E = ⊤ := top_unique (fun y _ => sub (Subfield.mem_top y))
  exact graph_general V.nz (inputs_from_vector C V).1 hm z w
    (constants C ∘ a) (constants C ∘ b) r
    (fun i => V.D.map_algebraMap (a i)) (fun i => V.D.map_algebraMap (b i))
    ((constants C).injective.comp ia) ((constants C).injective.comp ib) gen eq
end Geometry017.Direct
end
end
