import Match017
set_option autoImplicit false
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

theorem forward_dichotomy (m : ℕ) (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField) (model : PresentsCurve X r)
    (x y : X.left.functionField)
    (lift : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y)
    (g : genus X ≤ 1) :
    let z := x + constants X Complex.I * y
    let w := x - constants X Complex.I * y
    BilinearRelation z w ∨ (GenuineQuadratic z w ∧ GenuineQuadratic w z) := by
  let e := Fin.castLE hm
  have ie := Fin.castLE_injective hm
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
  exact graph_dichotomy V dz dw (a ∘ e) (b ∘ e) (ha.comp ie) (ib.comp ie) (r ∘ e)
    (fun i => eq (e i))

end Geometry017.Direct
