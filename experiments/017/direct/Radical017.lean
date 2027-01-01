import Converse017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma sum_scaled_dvd (p : Pt) (d k : ℤ) (u v : K)
    (hu : u ≠ 0 → d ∣ k * (valAt p).o u) (hv : v ≠ 0 → d ∣ k * (valAt p).o v)
    (hn : u^2-v^2 ≠ 0 → d ∣ k * (valAt p).o (u^2-v^2))
    (nz : u+v ≠ 0) : d ∣ k * (valAt p).o (u+v) := by
  by_cases a : u = 0
  · rw [a,zero_add] at nz ⊢;exact hv nz
  by_cases b : v = 0
  · rw [b,add_zero] at nz ⊢;exact hu nz
  by_cases lt : (valAt p).o v < (valAt p).o u
  · have e := equal_order_of_difference p (y := u+v) b (by
      rw [sub_add_cancel_right];intro _;rw [LocalOrder.neg];exact lt)
    rw [e.2];exact hv b
  have bound : (valAt p).o u ≤ (valAt p).o (u+v) :=
    (valAt p).add (fun _ => le_rfl) (fun _ => le_of_not_gt lt) nz
  rcases bound.eq_or_lt with e|t
  · rw [← e];exact hu a
  have two : (2:K) ≠ 0 := by norm_num
  have ot : (valAt p).o (2:K) = 0 := by
    simpa only [map_ofNat] using scalar_value p 2 (by norm_num)
  have w := equal_order_of_difference p (y := u-v) (mul_ne_zero two a) (by
    rw [show 2*u-(u-v) = u+v by ring,LocalOrder.product _ two a,ot,zero_add]
    exact fun _ => t)
  rw [LocalOrder.product _ two a,ot,zero_add] at w
  rw [sq_sub_sq] at hn
  have h := hn (mul_ne_zero nz w.1)
  rw [LocalOrder.product _ nz w.1,w.2,mul_add] at h
  exact (dvd_add_left (hu a)).mp h

lemma quadratic_step {F : Type} [Field F] [Algebra ℂ F] (S : Set F) (x : F)
    (sq : x^2 ∈ Algebra.adjoin ℂ S) (z : F) (hz : z ∈ Algebra.adjoin ℂ (insert x S)) :
    ∃ u ∈ Algebra.adjoin ℂ S, ∃ v ∈ Algebra.adjoin ℂ S, z = u + v*x := by
  let A := Algebra.adjoin ℂ S
  induction hz using Algebra.adjoin_induction with
  | mem y h =>
    rcases Set.mem_insert_iff.mp h with rfl|hy
    · exact ⟨0,A.zero_mem,1,A.one_mem,by ring⟩
    exact ⟨y,Algebra.subset_adjoin hy,0,A.zero_mem,by ring⟩
  | algebraMap c => exact ⟨_,A.algebraMap_mem c,0,A.zero_mem,by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,mu,v,mv,rfl⟩ := ha
    obtain ⟨s,ms,t,mt,rfl⟩ := hb
    exact ⟨_,A.add_mem mu ms,_,A.add_mem mv mt,by ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,mu,v,mv,rfl⟩ := ha
    obtain ⟨s,ms,t,mt,rfl⟩ := hb
    exact ⟨_,A.add_mem (A.mul_mem mu ms) (A.mul_mem (A.mul_mem mv mt) sq),
      _,A.add_mem (A.mul_mem mu mt) (A.mul_mem mv ms),by ring⟩


lemma scaled_radical_orders (p : Pt) (d k : ℤ) (E : IntermediateField ℂ K)
    (base : ∀ z ∈ E, z ≠ 0 → d ∣ k * (valAt p).o z)
    {m : ℕ} (r : Fin m → K) (sq : ∀ i, r i ^ 2 ∈ E)
    (ord : ∀ i, r i ≠ 0 → d ∣ k * (valAt p).o (r i))
    (s : Finset (Fin m)) (z : K)
    (hz : z ∈ Algebra.adjoin ℂ (r '' (s : Set (Fin m)) ∪ (E : Set K)))
    (nz : z ≠ 0) : d ∣ k * (valAt p).o z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.coe_empty,Set.image_empty,Set.empty_union] at hz
    apply base z _ nz
    exact (Algebra.adjoin_le (S := E.toSubalgebra) (by exact Set.Subset.rfl)) hz
  | @insert i s _ ih =>
    let S := r '' (s : Set (Fin m)) ∪ (E : Set K)
    let A := Algebra.adjoin ℂ S
    have ms : r i ^ 2 ∈ A := Algebra.subset_adjoin (Or.inr (sq i))
    rw [show r '' (↑(insert i s) : Set (Fin m)) ∪ (E : Set K) = insert (r i) S by
      ext a
      simp [S,or_assoc,eq_comm]] at hz
    obtain ⟨u,mu,v,mv,rfl⟩ := quadratic_step S _ ms z hz
    refine sum_scaled_dvd p d k u _ (ih u mu) ?_ ?_ nz
    · intro h
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
      rw [LocalOrder.product _ a b,mul_add]
      exact dvd_add (ih v mv a) (ord i b)
    · rw [mul_pow]
      exact ih _ (A.sub_mem (A.pow_mem mu 2) (A.mul_mem (A.pow_mem mv 2) ms))

theorem radical_index (p : Pt) {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    {t : K} (nt : t ≠ 0) (pos : 0 < (valAt p).o t)
    (sq : ∀ i, r i ^ 2 ∈ baseField t) (k : ℤ) (ord : ∀ i, r i ≠ 0 → (valAt p).o t ∣ k * (valAt p).o (r i)) :
    (valAt p).o t ∣ k := by
  classical
  let E := baseField t
  let S := r '' (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) ∪ (E : Set K)
  let F := IntermediateField.adjoin ℂ S
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ F.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z (⟨c,rfl⟩|⟨i,rfl⟩)
    · exact F.algebraMap_mem c
    exact IntermediateField.subset_adjoin ℂ S (Or.inl ⟨i,Finset.mem_univ _,rfl⟩)
  rw [model.2.2.2] at sub
  obtain ⟨w,nw,ow⟩ := (valAt p).param
  have mw : w ∈ F := sub (Subfield.mem_top w)
  obtain ⟨u,mu,v,mv,e⟩ := IntermediateField.mem_adjoin_iff_div.mp mw
  have nu : u ≠ 0 := fun h => nw (by rw [e,h,zero_div])
  have nv : v ≠ 0 := fun h => nw (by rw [e,h,div_zero])
  have base (z : K) (mz : z ∈ E) (nz : z ≠ 0) : (valAt p).o t ∣ k * (valAt p).o z := by
    obtain ⟨l,h⟩ := rational_orders {p} (Finset.singleton_nonempty p) nt
      (fun q a => by rw [Finset.mem_singleton.mp a];exact pos) nz mz
    rw [h p (by simp)]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have H := scaled_radical_orders p _ k E base r sq ord Finset.univ
  have d := dvd_sub (H u mu nu) (H v mv nv)
  rw [← mul_sub,← LocalOrder.divO _ nu nv,← e,ow,mul_one] at d
  exact d

theorem radical_ramification (p : Pt) {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    {t : K} (nt : t ≠ 0) (pos : 0 < (valAt p).o t)
    (sq : ∀ i, r i ^ 2 ∈ baseField t) :
    (valAt p).o t = 1 ∨ ((valAt p).o t = 2 ∧
      ∃ i, r i ≠ 0 ∧ ¬ (2:ℤ) ∣ (valAt p).o (r i)) := by
  classical
  have d := radical_index p r model nt pos sq 2 (by
    intro i n
    obtain ⟨l,h⟩ := rational_orders {p} (Finset.singleton_nonempty p) nt
      (fun q a => by rw [Finset.mem_singleton.mp a];exact pos) (pow_ne_zero 2 n) (sq i)
    have e := h p (by simp)
    rw [ord_power n] at e
    norm_num at e
    exact ⟨l,by rw [mul_comm ((valAt p).o t)];exact e⟩)
  have bound := Int.le_of_dvd (by decide : (0:ℤ) < 2) d
  by_cases h : (valAt p).o t = 1
  · exact Or.inl h
  have e : (valAt p).o t = 2 := by omega
  refine Or.inr ⟨e,?_⟩
  by_contra! bad
  have v := radical_index p r model nt pos sq 1 (fun i n => by rw [e,one_mul];exact bad i n)
  exact h (Int.eq_one_of_dvd_one pos.le v)

theorem genus_of_vector (V : VectorField C) : genus C ≤ 1 := by
  let D := V.D
  let L := D.liftKaehlerDifferential
  have reg (w : forms C) : ∃ c : ℂ, constants C c = L (genericForm C w) := by
    apply constant_of_all_stalks (C := C)
    intro p
    obtain ⟨a,f,ha,hf,e⟩ := generic_regular C p w
    rw [← e,map_smul,smul_eq_mul]
    change inStalk C p (a * D.liftKaehlerDifferential (KaehlerDifferential.D ℂ K f))
    rw [D.liftKaehlerDifferential_comp_D]
    apply (actual_mem (smooth_dvr C) p _).mpr
    exact (valAt p).mul ((actual_mem (smooth_dvr C) p _).mp ha)
      ((actual_mem (smooth_dvr C) p _).mp (V.preserves p f hf))
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    by_contra n
    apply V.nz
    ext f
    obtain ⟨a,e⟩ := differential_ratio (α := KaehlerDifferential.D ℂ K f) n
    change D f = 0
    rw [← D.liftKaehlerDifferential_comp_D f,← e,map_smul]
    exact (congrArg (fun v : K => a • v) hu).trans (smul_zero _)
  unfold genus
  by_cases z : ∀ w : forms C, w = 0
  · rw [rank_zero_iff_forall_zero.mpr z];exact zero_le
  push Not at z
  obtain ⟨w,nw⟩ := z
  obtain ⟨c,hc⟩ := reg w
  have nc : c ≠ 0 := by
    intro e
    apply nw
    apply genericForm_injective C
    apply inj
    rw [map_zero,map_zero,← hc,e,map_zero]
  apply le_of_eq
  apply rank_eq_one_iff.mpr
  refine ⟨w,nw,fun v => ?_⟩
  obtain ⟨b,hb⟩ := reg v
  refine ⟨b/c,?_⟩
  apply genericForm_injective C
  apply inj
  rw [map_smul,← IsScalarTower.algebraMap_smul K (b/c),map_smul,smul_eq_mul,← hc,← hb]
  exact (map_mul (constants C) (b/c) c).symm.trans (congrArg (constants C) (div_mul_cancel₀ b nc))

theorem radical_genus {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    {x y : K} (mov : ∀ c, constants C c ≠ x) (ny : y ≠ 0)
    (sq : ∀ i, r i ^ 2 ∈ baseField x)
    (bounds : ∀ p : Pt, let b := 2 * min ((valAt p).o x) 0;
                         b ≤ (valAt p).o y ∧
                         (∀ i, r i ≠ 0 → ¬ (2:ℤ) ∣ (valAt p).o (r i) →
                           ¬ (2:ℤ) ∣ (valAt p).o x ∨ b < (valAt p).o y)) : genus C ≤ 1 := by
  have nx : x ≠ 0 := fun e => mov 0 (by rw [e,map_zero])
  obtain ⟨D,nd,d⟩ := normalized_derivation C x
  obtain ⟨q,hq⟩ := pole_of_nonconstant (C := C) x mov
  change (valAt q).o x < 0 at hq
  have dx := d.resolve_left (by
    intro e
    apply positive_derivative q D nd (inv_ne_zero nx) (by rw [LocalOrder.invO _ nx];omega)
    rw [Derivation.leibniz_inv,e,smul_zero])
  let V := y • D
  have vx : V x = y := by change y * D x = y;rw [dx,mul_one]
  have nv : V ≠ 0 := fun e => ny (by rw [← vx,e];rfl)
  apply genus_of_vector (C := C) ⟨V,nv,?_⟩
  intro p
  have h := bounds p
  by_cases neg : (valAt p).o x < 0
  · have sub : baseField x ≤ baseField x⁻¹ := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      simpa using (baseField x⁻¹).inv_mem (base_mem x⁻¹)
    have nt := inv_ne_zero nx
    have pos : 0 < (valAt p).o x⁻¹ := by rw [LocalOrder.invO _ nx];omega
    apply (regular_iff p V _ nt pos).mpr
    rw [Derivation.leibniz_inv,vx,smul_eq_mul]
    intro _
    rw [LocalOrder.product _ (neg_ne_zero.mpr (pow_ne_zero 2 nt)) ny,LocalOrder.neg,ord_power nt]
    have t := radical_ramification p r model nt pos (fun i => sub (sq i))
    rw [LocalOrder.invO _ nx] at t ⊢
    rcases t with e|⟨e,i,n,o⟩
    · omega
    have u := h.2 i n o
    omega
  obtain ⟨c,v⟩ := value_of_regular p (x := x) (fun _ => le_of_not_gt neg)
  have nt := shift_nonzero mov c
  have sub : baseField x ≤ baseField (x-constants C c) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    let F := baseField (x-constants C c)
    have j := F.add_mem (base_mem (x-constants C c))
      (show constants C c ∈ F from F.algebraMap_mem c)
    rwa [sub_add_cancel] at j
  apply (regular_iff p V _ nt (v.modP nt)).mpr
  rw [map_sub,show V (constants C c) = 0 from V.map_algebraMap c,sub_zero,vx]
  intro _
  rcases radical_ramification p r model nt (v.modP nt) (fun i => sub (sq i)) with e|⟨e,i,n,o⟩
  · omega
  have u := h.2 i n o
  have even : (2:ℤ) ∣ (valAt p).o x := by
    by_cases z : c = 0
    · rw [z,map_zero,sub_zero] at e
      rw [e]
    rw [(v.unit z).2];exact dvd_zero _
  omega

theorem two_radicals {x u v : K} (mov : ∀ c, constants C c ≠ x)
    (nu : u ≠ 0) (nv : v ≠ 0)
    (su : u^2 ∈ baseField x) (sv : v^2 ∈ baseField x)
    (bound : ∀ p : Pt, let b := min ((valAt p).o x) 0;
      b ≤ (valAt p).o u ∧ b ≤ (valAt p).o v)
    (gen : IntermediateField.adjoin ℂ ({x,u,v} : Set K) = ⊤) : genus C ≤ 1 := by
  let r : Fin 3 → K := ![x,u,v]
  have model : PresentsCurve C r := by
    refine ⟨inferInstance,inferInstance,⟨0,fun c => (mov c).symm⟩,?_⟩
    let F := Subfield.closure (Set.range (constants C) ∪ Set.range r)
    have ca (c : ℂ) : constants C c ∈ F := Subfield.subset_closure (.inl ⟨c,rfl⟩)
    let E : IntermediateField ℂ K := { F with algebraMap_mem' := ca }
    have m (i) : r i ∈ E := Subfield.subset_closure (.inr ⟨i,rfl⟩)
    have h : IntermediateField.adjoin ℂ ({x,u,v} : Set K) ≤ E := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro a ha
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl
      · exact m 0
      · exact m 1
      · exact m 2
    rw [gen] at h
    exact top_unique (fun z _ => h (show z ∈ (⊤ : IntermediateField ℂ K) from trivial))
  apply radical_genus r model mov (mul_ne_zero nu nv)
  · intro i
    fin_cases i
    · exact pow_mem (base_mem x) 2
    · exact su
    · exact sv
  intro p
  dsimp only
  rw [LocalOrder.product _ nu nv]
  obtain ⟨a,b⟩ := bound p
  constructor
  · omega
  intro i _ odd
  fin_cases i <;> simp [r] at odd <;> omega

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma square_constant {z : K} {c : ℂ} (h : z^2 = constants C c) :
    ∃ a, constants C a = z := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨_,e.symm⟩
  exact ⟨-a,by rw [map_neg,e]⟩

def pairPoly (C : Model) [IsIntegral C.left] (x : C.left.functionField)
    (k a b : ℂ) := constants C k * (x-constants C a) * (x-constants C b)

lemma pair_root {x u : K} {k a b : ℂ} (mov : ∀ c, constants C c ≠ x)
    (nk : k ≠ 0) (eq : u^2 = pairPoly C x k a b) :
    u ≠ 0 ∧ u^2 ∈ baseField x ∧ ∀ p : Pt, min ((valAt p).o x) 0 ≤ (valAt p).o u := by
  have n := (map_ne_zero_iff _ (constants C).injective).mpr nk
  have na := shift_nonzero mov a
  have nb := shift_nonzero mov b
  unfold pairPoly at eq
  have nu : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at eq
    exact mul_ne_zero (mul_ne_zero n na) nb eq.symm
  refine ⟨nu,?_,?_⟩
  · rw [eq]
    let E := baseField x
    exact E.mul_mem (E.mul_mem (E.algebraMap_mem k) (E.sub_mem (base_mem x) (E.algebraMap_mem a)))
      (E.sub_mem (base_mem x) (E.algebraMap_mem b))
  intro p
  have e := congrArg (valAt p).o eq
  rw [ord_power nu,LocalOrder.product _ (mul_ne_zero n na) nb,LocalOrder.product _ n na,
    show (valAt p).o (constants C k) = 0 from scalar_value p _ nk] at e
  have h (c : ℂ) : min ((valAt p).o (x-constants C c)) 0 = min ((valAt p).o x) 0 :=
    common_poles mov c p
  have := h a
  have := h b
  omega

lemma pick_pair {m : ℕ} (r : Fin m → K) {x : K} (mov : ∀ c, constants C c ≠ x)
    {k : ℂ} (nk : k ≠ 0) (a b : ℂ) :
    ∃ u : K, u ≠ 0 ∧ u^2 ∈ baseField x ∧
      (∀ p : Pt, min ((valAt p).o x) 0 ≤ (valAt p).o u) ∧
      ∀ i, r i ^ 2 = pairPoly C x k a b → r i = u ∨ r i = -u := by
  by_cases e : ∃ i, r i ^ 2 = pairPoly C x k a b
  · obtain ⟨i,h⟩ := e
    obtain ⟨n,s,o⟩ := pair_root mov nk h
    exact ⟨_,n,s,o,fun j u => sq_eq_sq_iff_eq_or_eq_neg.mp (u.trans h.symm)⟩
  exact ⟨1,one_ne_zero,by simp,fun p => by rw [LocalOrder.one];omega,
    fun i h => (e ⟨i,h⟩).elim⟩

theorem paired_genus {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    (x : K) (k : ℂ) (nk : k ≠ 0) (a b c d : ℂ)
    (eq : ∀ i, (∃ t, r i ^ 2 = pairPoly C x k t t) ∨
      r i ^ 2 = pairPoly C x k a b ∨ r i ^ 2 = pairPoly C x k c d) :
    genus C ≤ 1 := by
  have mov : ∀ t, constants C t ≠ x := by
    intro t e
    obtain ⟨i,hi⟩ := model.2.2.1
    have bad (u v : ℂ) (h : r i ^ 2 = pairPoly C x k u v) : False := by
      have j : r i ^ 2 = constants C (k*(t-u)*(t-v)) := by
        rw [map_mul,map_mul,map_sub,map_sub,e];exact h
      obtain ⟨w,hw⟩ := square_constant j
      exact hi w hw.symm
    rcases eq i with ⟨z,h⟩|h|h
    · exact bad _ _ h
    · exact bad _ _ h
    · exact bad _ _ h
  obtain ⟨u,nu,su,ou,hu⟩ := pick_pair r mov nk a b
  obtain ⟨v,nv,sv,ov,hv⟩ := pick_pair r mov nk c d
  apply two_radicals mov nu nv su sv (fun p => ⟨ou p,ov p⟩)
  let E := IntermediateField.adjoin ℂ ({x,u,v} : Set K)
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z (⟨t,rfl⟩|⟨i,rfl⟩)
    · exact E.algebraMap_mem t
    have mem (y : K) (my : y ∈ ({x,u,v} : Set K)) : y ∈ E :=
      IntermediateField.subset_adjoin ℂ _ my
    have sign (y : K) (my : y ∈ E) (h : r i = y ∨ r i = -y) : r i ∈ E := by
      rcases h with h|h
      · rw [h];exact my
      rw [h];exact E.neg_mem my
    rcases eq i with ⟨t,h⟩|h|h
    · obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
      apply sign (constants C w * (x-constants C t))
        (E.mul_mem (E.algebraMap_mem w) (E.sub_mem (mem x (by simp)) (E.algebraMap_mem t)))
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [h,mul_pow,← map_pow,hw]
      unfold pairPoly
      ring
    · exact sign _ (mem u (by simp)) (hu i h)
    exact sign _ (mem v (by simp)) (hv i h)
  rw [model.2.2.2] at sub
  exact top_unique (fun z _ => sub (Subfield.mem_top z))

open scoped ComplexConjugate

lemma line_coeff (L : LineOrCircle) (h : L.c₃ = 0) : L.B ≠ 0 := by
  have v := L.nondeg
  rw [h,zero_mul] at v
  exact fun e => v.ne' (Complex.normSq_eq_zero.mpr e)

lemma line_sigma (L : LineOrCircle) (h : L.c₃ = 0) (a : ℂ) :
    conj L.B * L.sigma a = -(L.B * conj a + L.c₀) := by
  have n := line_coeff L h
  unfold LineOrCircle.sigma
  simp only [h,Complex.ofReal_zero,zero_mul,zero_add]
  rw [mul_div_cancel₀ _ (by simpa using n : conj L.B ≠ 0)]

lemma line_involution (L : LineOrCircle) (h : L.c₃ = 0) (a : ℂ) :
    L.sigma (L.sigma a) = a := by
  have e := congrArg (starRingEnd ℂ) (line_sigma L h a)
  simp at e
  apply mul_left_cancel₀ (show conj L.B ≠ 0 by simpa using line_coeff L h)
  rw [line_sigma L h,e]
  ring

lemma line_fixed (L : LineOrCircle) (h : L.c₃ = 0) (a : ℂ) (ha : a ∈ L.carrier) :
    L.sigma a = a := by
  change L.c₃ * Complex.normSq a + 2 * (conj L.B * a).re + L.c₀ = 0 at ha
  rw [h,zero_mul,zero_add] at ha
  have e := congrArg Complex.ofReal ha
  rw [Complex.ofReal_add,← Complex.add_conj,map_mul,starRingEnd_self_apply,Complex.ofReal_zero] at e
  apply mul_left_cancel₀ (show conj L.B ≠ 0 by simpa using line_coeff L h)
  rw [line_sigma L h]
  linear_combination -e

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma line_coordinates (L : LineOrCircle) (h : L.c₃ = 0) {x y : K}
    (onL : OnComplexification C L x y) :
    constants C (conj L.B) * (x + constants C Complex.I * y) +
    constants C L.B * (x - constants C Complex.I * y) + constants C L.c₀ = 0 := by
  unfold OnComplexification at onL
  rw [h,Complex.ofReal_zero,map_zero,zero_mul,zero_add] at onL
  have e : conj L.B = L.B.re - (L.B.im:ℂ)*Complex.I := by
    simpa [sub_eq_add_neg] using (Complex.re_add_im (conj L.B)).symm
  rw [show constants C L.B = constants C (L.B.re + (L.B.im:ℂ)*Complex.I) from congrArg _ (Complex.re_add_im L.B).symm,e,map_sub,map_mul,map_add,map_mul]
  have ii : constants C Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  linear_combination onL - 2 * constants C L.B.im * y * ii

open scoped ComplexConjugate

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma complex_distance (a : ℂ) (x y : K) :
    (x-constants C a.re)^2 + (y-constants C a.im)^2 =
      (x + constants C Complex.I * y - constants C a) *
      (x - constants C Complex.I * y - constants C (conj a)) := by
  have e : conj a = a.re - (a.im:ℂ)*Complex.I := by
    simpa [sub_eq_add_neg] using (Complex.re_add_im (conj a)).symm
  rw [show constants C a = constants C (a.re + (a.im:ℂ)*Complex.I) from
    congrArg _ (Complex.re_add_im a).symm,e,map_sub,map_mul,map_add,map_mul]
  have ii : constants C Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  linear_combination (y-constants C a.im)^2 * ii

theorem adapted_line {m : ℕ} (a : Fin m → ℂ) (r : Fin m → K) (model : PresentsCurve C r)
    (x y : K) (lift : Lift (fun i => constants C (a i).re) (fun i => constants C (a i).im) r x y)
    (L : LineOrCircle) (h : L.c₃ = 0) (adapt : L.Adapted (Set.range a))
    (onL : OnComplexification C L x y) : genus C ≤ 1 := by
  classical
  obtain ⟨p,q,cov⟩ := (adapt.resolve_right (fun u => u.1 h)).2
  let z := x + constants C Complex.I * y
  let w := x - constants C Complex.I * y
  let k := -conj L.B / L.B
  have n := line_coeff L h
  have nk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by simpa using n)) n
  have nb := (map_ne_zero_iff _ (constants C).injective).mpr n
  have rel (t : ℂ) : w - constants C (conj t) =
      constants C k * (z - constants C (L.sigma t)) := by
    have e := congrArg (constants C) (line_sigma L h t)
    rw [map_mul,map_neg,map_add,map_mul] at e
    have g : constants C (conj L.B)*z + constants C L.B*w + constants C L.c₀ = 0 :=
      line_coordinates L h onL
    unfold k
    rw [map_div₀,map_neg,div_mul_eq_mul_div,eq_div_iff nb]
    linear_combination g - e
  have d (i) : r i ^ 2 = pairPoly C z k (a i) (L.sigma (a i)) := by
    rw [lift i,complex_distance]
    change (z-constants C (a i))*(w-constants C (conj (a i))) = _
    rw [rel];unfold pairPoly;ring
  have swap (t : ℂ) : pairPoly C z k (L.sigma t) (L.sigma (L.sigma t)) =
      pairPoly C z k t (L.sigma t) := by
    rw [line_involution L h];unfold pairPoly;ring
  apply paired_genus r model z k nk p (L.sigma p) q (L.sigma q)
  intro i
  rw [d]
  by_cases m : a i ∈ L.carrier
  · exact .inl ⟨a i,by rw [line_fixed L h _ m]⟩
  right
  have v := cov ⟨⟨i,rfl⟩,m⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at v
  rcases v with e|e|e|e
  · left;rw [e]
  · left;rw [e,swap]
  · right;rw [e]
  · right;rw [e,swap]

end Geometry017.Direct
