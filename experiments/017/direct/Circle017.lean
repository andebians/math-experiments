import Radical017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

open scoped ComplexConjugate

def shiftedAnchor (L : LineOrCircle) (a : ℂ) : ℂ := L.c₃ * a + L.B
def radiusTerm (L : LineOrCircle) : ℂ := ↑(Complex.normSq L.B - L.c₃ * L.c₀)

lemma radius_ne (L : LineOrCircle) : radiusTerm L ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr L.nondeg.ne')

lemma shifted_zero (L : LineOrCircle) (h : L.c₃ ≠ 0) (a : ℂ) :
    shiftedAnchor L a = 0 ↔ a = L.centre := by
  unfold shiftedAnchor LineOrCircle.centre
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr h),mul_comm a,add_eq_zero_iff_eq_neg]

lemma shifted_carrier (L : LineOrCircle) (a : ℂ) (ha : a ∈ L.carrier) :
    shiftedAnchor L a * conj (shiftedAnchor L a) = radiusTerm L := by
  change L.c₃ * Complex.normSq a + 2 * (conj L.B * a).re + L.c₀ = 0 at ha
  have e := congrArg Complex.ofReal ha
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul,← Complex.add_conj,
    map_mul,starRingEnd_self_apply,Complex.ofReal_zero,← Complex.mul_conj] at e
  unfold shiftedAnchor radiusTerm
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul,← Complex.mul_conj]
  linear_combination (L.c₃ : ℂ) * e

lemma shifted_sigma (L : LineOrCircle) (h : L.c₃ ≠ 0) (a : ℂ) (ha : a ≠ L.centre) :
    shiftedAnchor L (L.sigma a) * conj (shiftedAnchor L a) = radiusTerm L := by
  have ne : conj (shiftedAnchor L a) ≠ 0 := by
    simpa using mt (shifted_zero L h a).mp ha
  unfold shiftedAnchor at ne ⊢
  rw [map_add,map_mul,Complex.conj_ofReal] at ne ⊢
  unfold LineOrCircle.sigma radiusTerm
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ ne,Complex.ofReal_sub,Complex.ofReal_mul,← Complex.mul_conj]
  ring

lemma carrier_anchor {m : ℕ} (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (L : LineOrCircle) (h : L.c₃ ≠ 0) (adapt : L.Adapted (Set.range a)) :
    ∃ i, a i ∈ L.carrier := by
  classical
  obtain ⟨p,_,cov⟩ := (adapt.resolve_left (fun u => h u.1)).2
  by_contra! no
  have sub : Finset.univ.image a ⊆ ({L.centre,p,L.sigma p} : Finset ℂ) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have e := cov ⟨⟨i,rfl⟩,no i⟩
    simpa using e
  have v := (Finset.card_le_card sub).trans Finset.card_le_three
  rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin] at v
  omega

open scoped ComplexConjugate

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma circle_coordinates (L : LineOrCircle) {x y : K}
    (onL : OnComplexification C L x y) :
    (constants C L.c₃ * (x + constants C Complex.I * y) + constants C L.B) *
    (constants C L.c₃ * (x - constants C Complex.I * y) + constants C (conj L.B)) =
    constants C (radiusTerm L) := by
  unfold OnComplexification at onL
  have e : conj L.B = L.B.re - (L.B.im:ℂ)*Complex.I := by
    simpa [sub_eq_add_neg] using (Complex.re_add_im (conj L.B)).symm
  unfold radiusTerm
  rw [Complex.ofReal_sub,Complex.ofReal_mul,← Complex.mul_conj,map_sub,map_mul,map_mul,
    show constants C L.B = constants C (L.B.re + (L.B.im:ℂ)*Complex.I) from
      congrArg _ (Complex.re_add_im L.B).symm,e,map_sub,map_mul,map_add,map_mul]
  have ii : constants C Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  linear_combination constants C L.c₃ * onL -
    (constants C L.c₃ ^ 2 * y^2 + 2 * constants C L.c₃ * constants C L.B.im * y) * ii

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shifted_distance (L : LineOrCircle) (a : ℂ) (x y r : K)
    (lift : r^2 = (x-constants C a.re)^2 + (y-constants C a.im)^2) :
    (constants C L.c₃ * r)^2 =
    (constants C L.c₃ * (x + constants C Complex.I * y) + constants C L.B -
      constants C (shiftedAnchor L a)) *
    (constants C L.c₃ * (x - constants C Complex.I * y) + constants C (conj L.B) -
      constants C (conj (shiftedAnchor L a))) := by
  unfold shiftedAnchor
  rw [mul_pow,lift,complex_distance,map_add,map_mul,map_add,map_mul,Complex.conj_ofReal,
    map_add,map_mul]
  ring

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma proportional_square {u v : K} {c : ℂ} (h : u^2 = constants C c * v^2) :
    ∃ b, u = constants C b * v := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [map_pow,← mul_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨a,e⟩
  exact ⟨-a,by rw [map_neg,neg_mul,e]⟩

lemma circle_radicals {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    (x u : K) (mov : ∀ c, constants C c ≠ x) (eu : u^2 = x)
    (a b : ℂ) (cases : ∀ i, (∃ c, r i = constants C c) ∨
      (∃ c d, u * r i = constants C c * (x-constants C d)) ∨
      ∃ k : ℂ, k ≠ 0 ∧ (u*r i)^2 = pairPoly C x k a b) : genus C ≤ 1 := by
  have nx : x ≠ 0 := fun e => mov 0 (by rw [e,map_zero])
  have nu : u ≠ 0 := fun e => nx (by rw [← eu,e];norm_num)
  have ex : ∃ v : K, v ≠ 0 ∧ v^2 ∈ baseField x ∧
      (∀ p : Pt, min ((valAt p).o x) 0 ≤ (valAt p).o v) ∧
      ∀ i, (∃ k : ℂ, k ≠ 0 ∧ (u*r i)^2 = pairPoly C x k a b) →
        ∃ c, u*r i = constants C c * v := by
    by_cases h : ∃ i, ∃ k : ℂ, k ≠ 0 ∧ (u*r i)^2 = pairPoly C x k a b
    · obtain ⟨i,k,nk,h⟩ := h
      obtain ⟨n,s,o⟩ := pair_root mov nk h
      refine ⟨_,n,s,o,?_⟩
      rintro j ⟨l,_,e⟩
      apply proportional_square (c := l/k)
      rw [e,h,map_div₀]
      unfold pairPoly
      have nz := (map_ne_zero_iff _ (constants C).injective).mpr nk
      field_simp
    exact ⟨1,one_ne_zero,by simp,fun p => by rw [LocalOrder.one];omega,
      fun i e => (h ⟨i,e⟩).elim⟩
  obtain ⟨v,nv,sv,ov,hv⟩ := ex
  apply two_radicals mov nu nv (by rw [eu];exact base_mem x) sv
  · intro p
    have e := congrArg (valAt p).o eu
    rw [ord_power nu] at e
    exact ⟨by omega,ov p⟩
  let E := IntermediateField.adjoin ℂ ({x,u,v} : Set K)
  have mem (y : K) (my : y ∈ ({x,u,v} : Set K)) : y ∈ E :=
    IntermediateField.subset_adjoin ℂ _ my
  have sub : Subfield.closure (Set.range (constants C) ∪ Set.range r) ≤ E.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z (⟨t,rfl⟩|⟨i,rfl⟩)
    · exact E.algebraMap_mem t
    change r i ∈ E
    have mu := mem u (by simp)
    suffices u*r i ∈ E by simpa [nu] using E.mul_mem (E.inv_mem mu) this
    rcases cases i with ⟨c,e⟩|⟨c,d,e⟩|h
    · rw [e];exact E.mul_mem mu (E.algebraMap_mem c)
    · rw [e];exact E.mul_mem (E.algebraMap_mem c) (E.sub_mem (mem x (by simp)) (E.algebraMap_mem d))
    obtain ⟨c,e⟩ := hv i h
    rw [e];exact E.mul_mem (E.algebraMap_mem c) (mem v (by simp))
  rw [model.2.2.2] at sub
  exact top_unique (fun z _ => sub (Subfield.mem_top z))

open scoped ComplexConjugate

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma rescale_model {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    (c : ℂ) (nc : c ≠ 0) : PresentsCurve C (fun i => constants C c * r i) := by
  have nz := (map_ne_zero_iff _ (constants C).injective).mpr nc
  obtain ⟨i,hi⟩ := model.2.2.1
  refine ⟨model.1,model.2.1,⟨i,?_⟩,?_⟩
  · intro a e
    apply hi (a/c)
    rw [map_div₀,eq_div_iff nz,mul_comm];exact e
  let S := Set.range (constants C) ∪ Set.range (fun i => constants C c * r i)
  have ca (a : ℂ) : constants C a ∈ Subfield.closure S :=
    Subfield.subset_closure (.inl ⟨a,rfl⟩)
  apply top_unique
  rw [← model.2.2.2]
  apply Subfield.closure_le.mpr
  rintro z (⟨a,rfl⟩|⟨j,rfl⟩)
  · exact ca _
  have t : constants C c * r j ∈ Subfield.closure S := Subfield.subset_closure (.inr ⟨j,rfl⟩)
  simpa [nz] using (Subfield.closure S).mul_mem ((Subfield.closure S).inv_mem (ca c)) t

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shifted_pair {x y r : K} {a b d : ℂ}
    (xy : x*y = constants C d) (ab : b*conj a = d)
    (e : r^2 = (x-constants C a)*(y-constants C (conj a))) :
    x*r^2 = pairPoly C x (-conj a) a b := by
  have k := congrArg (constants C) ab
  rw [map_mul] at k
  unfold pairPoly
  rw [map_neg,e]
  linear_combination (x-constants C a) * xy - (x-constants C a) * k

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma shifted_moving {m : ℕ} (r : Fin m → K) (model : PresentsCurve C r)
    {x y : K} {d : ℂ} (nd : d ≠ 0) (xy : x*y = constants C d)
    (A : Fin m → ℂ) (e : ∀ i, r i ^ 2 = (x-constants C (A i))*(y-constants C (conj (A i)))) :
    ∀ c, constants C c ≠ x := by
  intro c h
  have nx := (mul_ne_zero_iff.mp (show x*y ≠ 0 by
    rw [xy];exact (map_ne_zero_iff _ (constants C).injective).mpr nd)).1
  have ey : constants C (d/c) = y := by
    rw [map_div₀,h,div_eq_iff nx,mul_comm,xy]
  obtain ⟨i,hi⟩ := model.2.2.1
  have sq : r i ^ 2 = constants C ((c-A i)*(d/c-conj (A i))) := by
    rw [map_mul,map_sub,map_sub,h,ey,e]
  obtain ⟨a,ha⟩ := square_constant sq
  exact hi a ha.symm

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma circle_sqrt {x r : K} {a k : ℂ} (mov : ∀ c, constants C c ≠ x)
    (nk : k ≠ 0) (h : x*r^2 = pairPoly C x k a a) : ∃ u : K, u^2 = x := by
  have n := (map_ne_zero_iff _ (constants C).injective).mpr nk
  have na := shift_nonzero mov a
  have nr : r ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    exact mul_ne_zero (mul_ne_zero n na) na h.symm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
  refine ⟨constants C b * (x-constants C a)/r,?_⟩
  rw [div_pow,mul_pow,← map_pow,hb,div_eq_iff (pow_ne_zero _ nr),h]
  unfold pairPoly
  ring

open scoped ComplexConjugate

theorem adapted_circle {m : ℕ} (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (r : Fin m → K) (model : PresentsCurve C r)
    (x y : K) (lift : Lift (fun i => constants C (a i).re) (fun i => constants C (a i).im) r x y)
    (L : LineOrCircle) (h : L.c₃ ≠ 0) (adapt : L.Adapted (Set.range a))
    (onL : OnComplexification C L x y) : genus C ≤ 1 := by
  classical
  let z := constants C L.c₃ * (x + constants C Complex.I * y) + constants C L.B
  let w := constants C L.c₃ * (x - constants C Complex.I * y) + constants C (conj L.B)
  let R := fun i => constants C L.c₃ * r i
  let A := shiftedAnchor L
  have modR : PresentsCurve C R := rescale_model r model _ (Complex.ofReal_ne_zero.mpr h)
  have zw : z*w = constants C (radiusTerm L) := circle_coordinates L onL
  have e (i) : R i ^ 2 = (z-constants C (A (a i)))*(w-constants C (conj (A (a i)))) :=
    shifted_distance L _ x y _ (lift i)
  have mov := shifted_moving R modR (radius_ne L) zw (fun i => A (a i)) e
  have nk (b t : ℂ) (v : t * conj b = radiusTerm L) : -conj b ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero_iff.mp (v.symm ▸ radius_ne L : t * conj b ≠ 0)).2
  obtain ⟨j,mj⟩ := carrier_anchor a hm ha L h adapt
  have hh := shifted_carrier L _ mj
  obtain ⟨u,eu⟩ := circle_sqrt mov (nk _ _ hh) (shifted_pair zw hh (e j))
  obtain ⟨p,np,cov⟩ := (adapt.resolve_left (fun v => h v.1)).2
  have ep : A (L.sigma p) * conj (A p) = radiusTerm L := shifted_sigma L h p np
  have eq : A p * conj (A (L.sigma p)) = radiusTerm L := by
    have t := congrArg (starRingEnd ℂ) ep
    rw [map_mul,starRingEnd_self_apply,mul_comm] at t
    simpa only [radiusTerm,Complex.conj_ofReal] using t
  apply circle_radicals R modR z u mov eu (A p) (A (L.sigma p))
  intro i
  by_cases m : a i ∈ L.carrier
  · right;left
    have v := shifted_pair zw (shifted_carrier L _ m) (e i)
    have k : (u * R i)^2 = constants C (-conj (A (a i))) * (z-constants C (A (a i)))^2 := by
      rw [mul_pow,eu,v];unfold pairPoly A;ring
    obtain ⟨c,t⟩ := proportional_square k
    exact ⟨c,_,t⟩
  have v := cov ⟨⟨i,rfl⟩,m⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at v
  have t := e i
  rcases v with v|v|v
  · left
    rw [v,show A L.centre = 0 from (shifted_zero L h _).mpr rfl,map_zero,map_zero,map_zero,
      sub_zero,sub_zero,zw] at t
    obtain ⟨c,k⟩ := square_constant t
    exact ⟨c,k.symm⟩
  · right;right
    rw [v] at t
    exact ⟨_,nk _ _ ep,by rw [mul_pow,eu];exact shifted_pair zw ep t⟩
  right;right
  rw [v] at t
  refine ⟨_,nk _ _ eq,?_⟩
  rw [mul_pow,eu,shifted_pair zw eq t]
  unfold pairPoly
  ring

theorem partA_reverse (m : ℕ) (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField) (model : PresentsCurve X r)
    (x y : X.left.functionField)
    (lift : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y)
    (geom : ∃ L : LineOrCircle, L.Adapted (Set.range a) ∧ OnComplexification X L x y) :
    genus X ≤ 1 := by
  have := model.1
  have := model.2.1
  obtain ⟨L,ad,onL⟩ := geom
  by_cases h : L.c₃ = 0
  · exact adapted_line a r model x y lift L h ad onL
  exact adapted_circle a hm ha r model x y lift L h ad onL

def ForwardA : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ), 8 ≤ m → Function.Injective a → Noncollinear a →
  ∀ (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField),
  PresentsCurve X r → ∀ x y,
  Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y →
  genus X ≤ 1 → ∃ L : LineOrCircle, L.Adapted (Set.range a) ∧ OnComplexification X L x y

theorem classification_iff_forward : Classification ↔ ForwardA := by
  constructor
  · intro h m a hm ha nc X inst r model x y lift
    exact (h.1 m a hm ha nc X r model x y lift).mp
  intro h
  refine ⟨?_,partB_complete⟩
  intro m a hm ha nc X inst r model x y lift
  exact ⟨h m a hm ha nc X r model x y lift,partA_reverse m a hm ha X r model x y lift⟩

end Geometry017.Direct

