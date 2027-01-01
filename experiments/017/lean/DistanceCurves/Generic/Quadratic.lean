import DistanceCurves.Generic.Contact

/-!
# The bilinear relation and the Moebius map

`graph_bilinear`: in the situation of `DistanceCurves/Generic/Contact.lean`, `x` and `y` satisfy a
bilinear relation. Otherwise `y` is a root of a quadratic equation over `ℂ(x)` whose discriminant
`Δ(x)` has degree at most four. If `(D x) ^ 2` is a function of `x`, at most four marks are bad
(`derivative_square_graph`). If not, `D x / sqrt Δ` has a pole, so `Δ` has a double root
(`discriminant_drop`), `x` and `y` are rational functions of one parameter (`parameter_formula`), and at
most six of the nine marks are bad (`parameter_graph`). Three good marks give the relation.
`forward_mobius` states the resulting Moebius map for the distance equations.
-/

set_option autoImplicit false

/-! ### Disc017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def branchWeight (V : VectorField C) (x : K) (p : Pt) : ℤ :=
  (valAt p).o (V.D x) + 2 * depth x p

lemma branch_transfer (V : VectorField C) {x : K} (mx : ∀ c, constants C c ≠ x)
    (dx : V.D x ≠ 0) (sq : (V.D x)^2 ∈ baseField x)
    (a : Fin 8 → ℂ) (i : Marks) (q : Pt) (hq : 0 < contactAt x a q i)
    (hit : 0 < branchWeight V x q) (p : Pt) (hp : 0 < contactAt x a p i) :
    contactAt x a p i ≤ 2 * branchWeight V x p := by
  have nx : x ≠ 0 := fun e => mx 0 (by rw [e,map_zero])
  have e (r : Pt) : sectionOrder x (x^3) ((V.D x)^2) r = 2 * branchWeight V x r := by
    unfold sectionOrder branchWeight depth
    rw [ord_power dx,ord_power nx]
    omega
  rw [← e]
  exact rational_transfer mx (pow_ne_zero 3 nx) (pow_ne_zero 2 dx) (pow_mem (base_mem x) 3)
    sq a i q hq (by rw [e];omega) p hp

lemma full_unbranched (V : VectorField C) {x y : K}
    (mx : ∀ c, constants C c ≠ x) (my : ∀ c, constants C c ≠ y)
    (dx : V.D x ≠ 0) {a b : Fin 8 → ℂ} (i : Marks)
    (par : ∀ p, (2:ℤ) ∣ contactAt x a p i + contactAt y b p i)
    (zero : ∀ p, 0 < contactAt x a p i → branchWeight V x p ≤ 0) :
    FullMark x y a b i := by
  intro c nf h p hp
  have le := (branch_budget V mx dx a p).2 i
  have z := zero p hp
  unfold branchWeight at z
  have py : 0 < contactAt y b p i := by
    have := par p
    have := contact_nn my b p i
    omega
  have v := boxEval_shared mx my p c i h hp py nf
  unfold sectionOrder
  omega

theorem derivative_square_graph (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i)))
    (sq : (V.D x)^2 ∈ baseField x) : BilinearRelation x y := by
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

  let S := Finset.univ.filter (fun i : Marks =>
    ∃ p, 0 < contactAt x a p i ∧ 0 < branchWeight V x p)
  have loc (p : Pt) : (∑ i ∈ S, contactAt x a p i) ≤ 2 * branchWeight V x p := by
    by_cases u : ∃ i ∈ S, 0 < contactAt x a p i
    · obtain ⟨i,m,hi⟩ := u
      rw [Finset.sum_eq_single_of_mem i m (fun j _ ne =>
        le_antisymm (le_of_not_gt (fun v => ne (contact_unique mx ia p j i v hi))) (contact_nn mx a p j))]
      obtain ⟨q,hq,v⟩ := (Finset.mem_filter.mp m).2
      exact branch_transfer V mx dx sq a i q hq v p hi
    push Not at u
    exact (Finset.sum_nonpos u).trans (mul_nonneg (by decide) (branch_budget V mx dx a p).1)
  have sum := Finset.sum_le_sum (s := T) (fun p _ => loc p)
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => contact_total mx a sx ux i),
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at sum
  simp only [branchWeight,Finset.sum_add_distrib,← Finset.mul_sum,order_sum T dx tx,
    ← degree_on sx] at sum
  have card : S.card ≤ 4 := by
    by_contra! h
    have u := mul_le_mul_of_nonneg_right (show (5:ℤ) ≤ S.card by omega) pos.le
    omega
  have big : 3 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      show Fintype.card Marks = 9 by decide]
    omega
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq big
  apply no
  apply three_full (b := b) mx my ia T sx sy ux (by omega) U size
  intro i m
  apply full_unbranched V mx my dx i (fun p => parity_contact mx my ia ib r eq p i)
  intro p hp
  exact le_of_not_gt (fun u => (Finset.mem_sdiff.mp (sub m)).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,u⟩))

def quadForm (x : K) (a b c : ℂ) : K :=
  constants C a + constants C b*x + constants C c*x^2

def quartForm (x : K) (a b c d e : ℂ) : K :=
  constants C a + x*(constants C b + x * quadForm x c d e)

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma quartic_rows (x : K) (c : BoxIdx 2 → ℂ) :
    ∃ a b d e f : ℂ, rowValue x c 1 ^ 2 - 4 * rowValue x c 2 * rowValue x c 0 =
      quartForm x a b d e f := by
  let u := fun i => c (i,1)
  let v := fun i => c (i,2)
  let w := fun i => c (i,0)
  refine ⟨u 0^2-4*v 0*w 0,2*u 0*u 1-4*(v 1*w 0+v 0*w 1),
    u 1^2+2*u 0*u 2-4*(v 2*w 0+v 1*w 1+v 0*w 2),
    2*u 1*u 2-4*(v 2*w 1+v 1*w 2),u 2^2-4*v 2*w 2,?_⟩
  simp only [quartForm,quadForm,rowValue,u,v,w,map_mul,map_sub,map_add,map_ofNat,map_pow]
  ring

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma translate_quart (x : K) (a b c d e h : ℂ) :
    ∃ j k l m n : ℂ, quartForm x a b c d e = quartForm (x-constants C h) j k l m n := by
  refine ⟨a+b*h+c*h^2+d*h^3+e*h^4,b+2*c*h+3*d*h^2+4*e*h^3,
    c+3*d*h+6*e*h^2,d+4*e*h,e,?_⟩
  simp only [quartForm,quadForm,map_mul,map_add,map_ofNat,map_pow]
  ring

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma invert_quart {x u : K} (nx : x ≠ 0) (a b c d e : ℂ)
    (eq : u^2 = quartForm x a b c d e) :
    (u/x^2)^2 = quartForm x⁻¹ e d c b a := by
  rw [div_pow,eq]
  unfold quartForm quadForm
  field_simp
  ring

lemma quart_double (p : Pt) {t s : K} (nt : t ≠ 0) (ns : s ≠ 0)
    (pos : 0 < (valAt p).o t) (high : (valAt p).o t ≤ (valAt p).o s)
    (a b c d e : ℂ) (eq : s^2 = quartForm t a b c d e) :
    a = 0 ∧ b = 0 ∧ (s/t)^2 = quadForm t c d e := by
  have vt := value_zero (p := p) (x := t) (fun _ => pos)
  have vs := value_zero (p := p) (x := s) (fun _ => pos.trans_le high)
  have vq := ((value_scalar p c).add ((value_scalar p d).mul vt)).add
    ((value_scalar p e).mul (vt.pow 2))
  have vb := (value_scalar p b).add (vt.mul vq)
  have va := (value_scalar p a).add (vt.mul vb)
  have z := vs.pow 2
  rw [eq] at z
  have ha : a = 0 := by simpa using va.unique z
  unfold quartForm at eq
  rw [ha,map_zero,zero_add] at eq
  have r : (valAt p).atLeast (s^2/t) 1 := by
    intro _
    rw [LocalOrder.divO _ (pow_ne_zero _ ns) nt,ord_power ns]
    omega
  rw [eq,mul_div_cancel_left₀ _ nt] at r
  have hb : b = 0 := by simpa using vb.unique (value_zero r)
  refine ⟨ha,hb,?_⟩
  rw [div_pow,eq,hb,map_zero,zero_add,div_eq_iff (pow_ne_zero _ nt)]
  ring

lemma ratio_pole (V : VectorField C) {x u : K} (nu : u ≠ 0)
    (sq : u^2 ∈ baseField x) (bad : (V.D x)^2 ∉ baseField x) :
    ∃ p : Pt, (valAt p).o (V.D x) < (valAt p).o u := by
  have dx : V.D x ≠ 0 := fun h => bad (by rw [h];simp)
  have mov (c : ℂ) : constants C c ≠ V.D x / u := by
    intro h
    apply bad
    rw [eq_div_iff nu] at h
    rw [← h,mul_pow]
    exact (baseField x).mul_mem (pow_mem ((baseField x).algebraMap_mem c) 2) sq
  obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) _ mov
  change (valAt p).o (V.D x / u) < 0 at hp
  rw [LocalOrder.divO _ dx nu] at hp
  exact ⟨p,by omega⟩

def DiscDrop (x u : K) : Prop :=
  ∃ t s : K, t ≠ 0 ∧ (∀ E : IntermediateField ℂ K, (t ∈ E ∧ s ∈ E) ↔ (x ∈ E ∧ u ∈ E)) ∧
    (∀ E : IntermediateField ℂ K, t ∈ E ↔ x ∈ E) ∧
    (t = x⁻¹ ∨ ∃ c : ℂ, t = x-constants C c) ∧
    ∃ a b c : ℂ, s^2 = quartForm t 0 0 a b c ∧ (s/t)^2 = quadForm t a b c

theorem discriminant_drop (V : VectorField C) {x u : K} (mx : ∀ c, constants C c ≠ x)
    (nu : u ≠ 0) (sq : u^2 ∈ baseField x) (bad : (V.D x)^2 ∉ baseField x)
    (a b c d e : ℂ) (eq : u^2 = quartForm x a b c d e) : DiscDrop x u := by
  obtain ⟨p,hp⟩ := ratio_pole V nu sq bad
  have dx : V.D x ≠ 0 := fun h => bad (by rw [h];simp)
  have nx : x ≠ 0 := fun h => mx 0 (by rw [h,map_zero])
  by_cases neg : (valAt p).o x < 0
  · have nt := inv_ne_zero nx
    have ns := div_ne_zero nu (pow_ne_zero 2 nx)
    have pos : 0 < (valAt p).o x⁻¹ := by rw [LocalOrder.invO _ nx];omega
    have h := (regular_iff p V.D _ nt pos).mp (V.preserves p)
    rw [Derivation.leibniz_inv,smul_eq_mul] at h
    have v := h (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 nt)) dx)
    rw [LocalOrder.product _ (neg_ne_zero.mpr (pow_ne_zero 2 nt)) dx,LocalOrder.neg,
      ord_power nt,LocalOrder.invO _ nx] at v
    have hi : (valAt p).o x⁻¹ ≤ (valAt p).o (u/x^2) := by
      rw [LocalOrder.invO _ nx,LocalOrder.divO _ nu (pow_ne_zero _ nx),ord_power nx]
      omega
    have k := invert_quart nx _ _ _ _ _ eq
    obtain ⟨he,hd,hq⟩ := quart_double p nt ns pos hi _ _ _ _ _ k
    rw [he,hd] at k
    have mem (E : IntermediateField ℂ K) : x⁻¹ ∈ E ↔ x ∈ E :=
      ⟨fun m => by simpa using E.inv_mem m, E.inv_mem⟩
    refine ⟨_,_,nt,?_,mem,.inl rfl,c,b,a,k,hq⟩
    intro E
    rw [mem]
    constructor
    · rintro ⟨m,l⟩
      exact ⟨m,by simpa [nx] using E.mul_mem l (pow_mem m 2)⟩
    exact fun h => ⟨h.1,E.div_mem h.2 (pow_mem h.1 2)⟩
  obtain ⟨z,v⟩ := value_of_regular p (x := x) (fun _ => le_of_not_gt neg)
  have nt := shift_nonzero mx z
  have pos : 0 < (valAt p).o (x-constants C z) := v.modP nt
  have h := (regular_iff p V.D _ nt pos).mp (V.preserves p)
  rw [map_sub,show V.D (constants C z) = 0 from V.D.map_algebraMap z,sub_zero] at h
  have := h dx
  obtain ⟨i,j,l,m,n,k⟩ := translate_quart x a b c d e z
  rw [k] at eq
  obtain ⟨hi,hj,hq⟩ := quart_double p nt nu pos (by omega) _ _ _ _ _ eq
  rw [hi,hj] at eq
  have mem (E : IntermediateField ℂ K) : x-constants C z ∈ E ↔ x ∈ E := by
    have c0 : constants C z ∈ E := E.algebraMap_mem z
    exact ⟨fun t => by simpa using E.add_mem t c0,fun t => E.sub_mem t c0⟩
  exact ⟨_,u,nt,fun E => by rw [mem],mem,.inr ⟨z,rfl⟩,l,m,n,eq,hq⟩

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem parameter_formula {x u : K} (nonrat : u ∉ baseField x) (h : DiscDrop x u) :
    ∃ z : K, (∀ E : IntermediateField ℂ K, z ∈ E ↔ (x ∈ E ∧ u ∈ E)) ∧
      ∃ t : K, (t = x⁻¹ ∨ ∃ c : ℂ, t = x-constants C c) ∧
        ∃ b k c : ℂ, z^2 - constants C c ≠ 0 ∧
        t = (constants C b - (1+1)*constants C k*z)/(z^2 - constants C c) := by
  obtain ⟨t,s,nt,pair,first,chart,a,b,c,_,eq⟩ := h
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  let z := (s/t - constants C k)/t
  have line : constants C k + z*t = s/t := by
    unfold z
    rw [div_mul_cancel₀ _ nt];ring
  have sm (E : IntermediateField ℂ K) (mt : t ∈ E) (mz : z ∈ E) : s ∈ E := by
    have m : constants C k + z*t ∈ E := E.add_mem (E.algebraMap_mem k) (E.mul_mem mz mt)
    rw [line] at m
    simpa [nt] using E.mul_mem m mt
  have den : z^2 - constants C c ≠ 0 := by
    intro e
    obtain ⟨l,hl⟩ := square_constant (sub_eq_zero.mp e)
    have mt := (first (baseField x)).mpr (base_mem x)
    have mz : z ∈ baseField x := by rw [← hl];exact (baseField x).algebraMap_mem l
    exact nonrat ((pair _).mp ⟨mt,sm _ mt mz⟩).2
  have rel : t = (constants C b - (1+1)*constants C k*z)/(z^2 - constants C c) := by
    rw [eq_div_iff den]
    apply mul_right_cancel₀ nt
    unfold quadForm at eq
    rw [← line,← hk,map_pow] at eq
    linear_combination eq
  refine ⟨z,fun E => ?_,t,chart,b,k,c,den,rel⟩
  rw [← pair E]
  constructor
  · intro mz
    have mt : t ∈ E := by
      rw [rel]
      exact E.div_mem (E.sub_mem (E.algebraMap_mem b)
        (E.mul_mem (E.mul_mem (E.add_mem E.one_mem E.one_mem) (E.algebraMap_mem k)) mz))
          (E.sub_mem (pow_mem mz 2) (E.algebraMap_mem c))
    exact ⟨mt,sm E mt mz⟩
  rintro ⟨mt,ms⟩
  exact E.div_mem (E.sub_mem (E.div_mem ms mt) (E.algebraMap_mem k)) mt

lemma degree_invert {x : K} (nx : x ≠ 0) : mapDegree x⁻¹ = mapDegree x := by
  classical
  let T := (principalOnCurve C x⁻¹).support ∪ (principalOnCurve C x).support
  have s : (principalOnCurve C x).support ⊆ T := Finset.subset_union_right
  have e (p : Pt) : depth x⁻¹ p = depth x p + (valAt p).o x := by
    unfold depth
    rw [LocalOrder.invO _ nx];omega
  rw [degree_on (T := T) (z := x⁻¹) Finset.subset_union_left,degree_on s,
    Finset.sum_congr rfl (fun p _ => e p),Finset.sum_add_distrib,order_sum T nx s,add_zero]

lemma degree_shift {x : K} (mx : ∀ c, constants C c ≠ x) (a : ℂ) :
    mapDegree (x-constants C a) = mapDegree x := by
  classical
  let T := (principalOnCurve C (x-constants C a)).support ∪ (principalOnCurve C x).support
  rw [degree_on (T := T) (z := x-constants C a) Finset.subset_union_left,
    degree_on (T := T) (z := x) Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun p _ => congrArg Neg.neg (common_poles mx a p))

lemma parameter_degree {z t : K} (nz : z ≠ 0) (nt : t ≠ 0) (b k c : ℂ)
    (den : z^2 - constants C c ≠ 0)
    (rel : t = (constants C b - (1+1)*constants C k*z)/(z^2 - constants C c)) :
    mapDegree t ≤ 2 * mapDegree z := by
  classical
  let f := z^2 - constants C c
  have le (p : Pt) : depth t p ≤ 2 * depth z p + (valAt p).o f := by
    have a : -depth z p ≤ 0 := by unfold depth;omega
    have u : -2 * depth z p ≤ (valAt p).o f := by
      unfold f
      rw [sub_eq_add_neg]
      apply (valAt p).add _ _ (show z^2 + -constants C c ≠ 0 by rwa [← sub_eq_add_neg])
      · intro _;rw [ord_power nz];unfold depth;omega
      intro n
      rw [LocalOrder.neg]
      have := (value_scalar p c).reg (neg_ne_zero.mp n)
      omega
    have v : (valAt p).atLeast (f*t) (-depth z p) := by
      rw [show f*t = constants C (-(1+1)*k)*z + constants C b by
        rw [mul_comm,(eq_div_iff den).mp rel,map_mul,map_neg,map_add,map_one];ring]
      exact linear_order _ _ _ _
    have w := v (mul_ne_zero den nt)
    rw [LocalOrder.product _ den nt] at w
    change -depth z p ≤ (valAt p).o f + (valAt p).o t at w
    unfold depth at *
    omega
  let T := (principalOnCurve C z).support ∪ (principalOnCurve C t).support ∪
    (principalOnCurve C f).support
  have h := Finset.sum_le_sum (s := T) (fun p _ => le p)
  rw [Finset.sum_add_distrib,order_sum T den Finset.subset_union_right,add_zero,← Finset.mul_sum,
    ← degree_on (Finset.subset_union_right.trans Finset.subset_union_left),
    ← degree_on (Finset.subset_union_left.trans Finset.subset_union_left)] at h
  exact h

lemma section_multiple {t x y f : K} (nt : t ≠ 0)
    (nx : x ≠ 0) (ny : y ≠ 0) (nf : f ≠ 0)
    (hx : x ∈ baseField t) (hy : y ∈ baseField t) (hf : f ∈ baseField t)
    (p q : Pt) (hp : 0 < (valAt p).o t) (hq : 0 < (valAt q).o t) :
    ∃ k : ℤ, sectionOrder x y f p = k * (valAt p).o t ∧
      sectionOrder x y f q = k * (valAt q).o t := by
  classical
  let S : Finset Pt := {p,q}
  have pos (r : Pt) (m : r ∈ S) : 0 < (valAt r).o t := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact hp
    exact hq
  have ne : S.Nonempty := ⟨p,by simp [S]⟩
  have pole (u : K) (n : u ≠ 0) (m : u ∈ baseField t) :
      ∃ k : ℤ, ∀ r ∈ S, depth u r = k * (valAt r).o t := by
    obtain ⟨k,e⟩ := rational_orders S ne nt pos n m
    refine ⟨-min k 0,fun r mr => ?_⟩
    unfold depth
    rw [e _ mr,neg_mul]
    rcases le_total k 0 with h|h
    · rw [min_eq_left h,min_eq_left (mul_nonpos_of_nonpos_of_nonneg h (pos _ mr).le)]
    rw [min_eq_right h,min_eq_right (mul_nonneg h (pos _ mr).le),zero_mul]
  obtain ⟨j,ej⟩ := pole x nx hx
  obtain ⟨k,ek⟩ := pole y ny hy
  obtain ⟨l,el⟩ := rational_orders S ne nt pos nf hf
  have eq (r : Pt) (mr : r ∈ S) : sectionOrder x y f r = (l+j+k) * (valAt r).o t := by
    unfold sectionOrder
    rw [el r mr,ej r mr,ek r mr,add_mul,add_mul]
  exact ⟨_,eq p (by simp [S]),eq q (by simp [S])⟩

lemma contact_multiple {t x : K} (nt : t ≠ 0)
    (mx : ∀ c, constants C c ≠ x) (hx : x ∈ baseField t) (a : Fin 8 → ℂ)
    (i : Marks) (p q : Pt) (hp : 0 < (valAt p).o t) (hq : 0 < (valAt q).o t) :
    ∃ k : ℤ, contactAt x a p i = k * (valAt p).o t ∧
      contactAt x a q i = k * (valAt q).o t := by
  have nx : x ≠ 0 := fun h => mx 0 (by rw [h,map_zero])
  have s (f : K) (n : f ≠ 0) (m : f ∈ baseField t) :=
    section_multiple nt nx (one_ne_zero : (1:K) ≠ 0) n hx (baseField t).one_mem m p q hp hq
  cases i with
  | none =>
    simpa only [sectionOrder,depth,LocalOrder.one,min_self,neg_zero,zero_add,add_zero,contactAt]
      using s 1 one_ne_zero (baseField t).one_mem
  | some i =>
    simpa only [sectionOrder,depth,LocalOrder.one,min_self,neg_zero,zero_add,add_zero,contactAt]
      using s _ (shift_nonzero mx (a i)) ((baseField t).sub_mem hx ((baseField t).algebraMap_mem _))

lemma bad_fibre (V : VectorField C) {x y z : K}
    (mx : ∀ c, constants C c ≠ x) (my : ∀ c, constants C c ≠ y)
    (mz : ∀ c, constants C c ≠ z) (dx : V.D x ≠ 0) (dz : V.D z ≠ 0)
    (hx : x ∈ baseField z) (hy : y ∈ baseField z)
    (a b : Fin 8 → ℂ) (i : Marks)
    (par : ∀ p, (2:ℤ) ∣ contactAt x a p i + contactAt y b p i)
    (bad : ¬ FullMark x y a b i) :
    ∃ t : K, t ≠ 0 ∧ mapDegree t = mapDegree z ∧
      ∀ p, 0 < (valAt p).o t → 0 < contactAt x a p i ∧
        (valAt p).o t ≤ branchWeight V x p + branchWeight V z p := by
  classical
  unfold FullMark at bad
  push Not at bad
  obtain ⟨c,nf,zero,q,hq,low⟩ := bad
  have nz : z ≠ 0 := fun e => mz 0 (by rw [e,map_zero])
  have chooseT : ∃ t : K, t ≠ 0 ∧ mapDegree t = mapDegree z ∧
      baseField z ≤ baseField t ∧ 0 < (valAt q).o t ∧
      ∀ p, (valAt p).o t ≤ branchWeight V z p + 1 := by
    by_cases neg : (valAt q).o z < 0
    · refine ⟨_,inv_ne_zero nz,degree_invert nz,?_,by rw [LocalOrder.invO _ nz];omega,?_⟩
      · apply IntermediateField.adjoin_le_iff.mpr
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        simpa using (baseField z⁻¹).inv_mem (base_mem z⁻¹)
      intro p
      rw [LocalOrder.invO _ nz]
      apply le_trans _ ((branch_budget V mz dz a p).2 none)
      simp only [contactAt,depth];omega
    obtain ⟨d,v⟩ := value_of_regular q (x := z) (fun _ => le_of_not_gt neg)
    have n := shift_nonzero mz d
    refine ⟨_,n,degree_shift mz d,?_,v.modP n,?_⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      let E := baseField (z-constants C d)
      have k := E.add_mem (base_mem (z-constants C d)) (show constants C d ∈ E from E.algebraMap_mem _)
      rwa [sub_add_cancel] at k
    intro p
    apply le_trans _ ((branch_budget V mz dz (fun _ => d) p).2 (some 0))
    rw [contact_finite mz];exact le_max_left _ _
  obtain ⟨t,nt,deg,sub,pos,bound⟩ := chooseT
  refine ⟨t,nt,deg,?_⟩
  intro p hp
  obtain ⟨k,ep,eq⟩ := contact_multiple nt mx (sub hx) a i p q hp pos
  have pk := pos_of_mul_pos_left (eq ▸ hq : 0 < k * (valAt q).o t) pos.le
  have u : 0 < contactAt x a p i := ep.symm ▸ mul_pos pk hp
  refine ⟨u,?_⟩
  have big : 1 < contactAt x a p i := by
    by_contra! h
    have v : 0 < contactAt y b p i := by
      have := par p
      have := contact_nn my b p i
      omega
    have e := boxEval_shared mx my p c i zero u v nf
    have nx : x ≠ 0 := fun g => mx 0 (by rw [g,map_zero])
    have ny : y ≠ 0 := fun g => my 0 (by rw [g,map_zero])
    have hf : boxEval x y c ∈ baseField t := by
      apply sum_mem
      intro j _
      let E := baseField t
      exact E.mul_mem (E.algebraMap_mem _) (E.mul_mem (pow_mem (sub hx) _) (pow_mem (sub hy) _))
    obtain ⟨l,lp,lq⟩ := section_multiple nt nx ny nf (sub hx) (sub hy) hf p q hp pos
    have more : contactAt x a p i ≤ sectionOrder x y (boxEval x y c) p := by
      unfold sectionOrder;omega
    rw [ep,lp] at more
    rw [eq,lq] at low
    exact (not_lt.mpr (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right more hp) pos.le)) low
  have j := (branch_budget V mx dx a p).2 i
  have g := bound p
  unfold branchWeight at *
  omega

theorem parameter_graph (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i)))
    {z : K} (mz : ∀ c, constants C c ≠ z) (hx : x ∈ baseField z) (hy : y ∈ baseField z)
    (deg : mapDegree x ≤ 2 * mapDegree z) : BilinearRelation x y := by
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
  let T := (W x a ∪ W y b) ∪ W z a
  have cover (z : K) (u : Fin 8 → ℂ) (s : W z u ⊆ T) :
      (principalOnCurve C z).support ⊆ T ∧
      (principalOnCurve C (V.D z)).support ⊆ T ∧ coversMarks T z u := by
    refine ⟨Finset.subset_union_left.trans s,
      Finset.subset_union_left.trans (Finset.subset_union_right.trans s),?_⟩
    intro i p m
    exact s (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)))
  obtain ⟨sx,tx,ux⟩ := cover x a (Finset.subset_union_left.trans Finset.subset_union_left)
  obtain ⟨sy,_,_⟩ := cover y b (Finset.subset_union_right.trans Finset.subset_union_left)
  obtain ⟨sz,tz,_⟩ := cover z a Finset.subset_union_right
  have pos : 0 < mapDegree x := by
    obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) x mx
    have mp : p ∈ T := sx (Finsupp.mem_support_iff.mpr hp.ne)
    change (valAt p).o x < 0 at hp
    rw [degree_on sx]
    exact lt_of_lt_of_le (show 0 < depth x p by unfold depth;omega)
      (Finset.single_le_sum (f := depth x) (fun q _ => by unfold depth;omega) mp)

  have dz : V.D z ≠ 0 := by
    obtain ⟨p,hp⟩ := pole_of_nonconstant (C := C) z mz
    change (valAt p).o z < 0 at hp
    have nz : z ≠ 0 := fun e => mz 0 (by rw [e,map_zero])
    intro e
    apply positive_derivative p V.D V.nz (inv_ne_zero nz) (by rw [LocalOrder.invO _ nz];omega)
    rw [Derivation.leibniz_inv,e,smul_zero]
  let S := Finset.univ.filter (fun i => ¬ FullMark x y a b i)
  let B := fun p => branchWeight V x p + branchWeight V z p
  let cost := fun i p => if 0 < contactAt x a p i then B p else 0
  have nn (p) : 0 ≤ B p := add_nonneg (branch_budget V mx dx a p).1 (branch_budget V mz dz a p).1
  have cn (i p) : 0 ≤ cost i p := by unfold cost;split;exact nn p;exact le_rfl
  have lower (i) (mi : i ∈ S) : mapDegree z ≤ ∑ p ∈ T, cost i p := by
    obtain ⟨t,nt,dt,k⟩ := bad_fibre V mx my mz dx dz hx hy a b i
      (fun p => parity_contact mx my ia ib r eq p i) (Finset.mem_filter.mp mi).2
    let U := T ∪ (principalOnCurve C t).support
    have sub : (principalOnCurve C t).support ⊆ U := Finset.subset_union_right
    have l (p : Pt) : (valAt p).o t + depth t p ≤ cost i p := by
      by_cases h : 0 < (valAt p).o t
      · obtain ⟨u,v⟩ := k p h
        unfold cost
        rw [if_pos u]
        unfold B depth;omega
      exact le_trans (by unfold depth;omega) (cn i p)
    have le := Finset.sum_le_sum (s := U) (fun p _ => l p)
    rw [Finset.sum_add_distrib,order_sum U nt sub,zero_add,← degree_on sub,dt] at le
    refine le.trans_eq (Finset.sum_subset (show T ⊆ U from Finset.subset_union_left) ?_).symm
    intro p _ m
    have q : B p = 0 := by
      unfold B branchWeight depth
      rw [outside_order (f := V.D x) (fun e => m (tx e)),outside_order (f := V.D z) (fun e => m (tz e)),
        outside_order (f := x) (fun e => m (sx e)),outside_order (f := z) (fun e => m (sz e))]
      simp
    simp [cost,q]
  have upper (p : Pt) : ∑ i ∈ S, cost i p ≤ B p := by
    by_cases h : ∃ i ∈ S, 0 < contactAt x a p i
    · obtain ⟨i,m,u⟩ := h
      rw [Finset.sum_eq_single_of_mem i m (fun j _ n => show cost j p = 0 from
        if_neg (fun v => n (contact_unique mx ia p j i v u)))]
      exact le_of_eq (if_pos u)
    push Not at h
    rw [Finset.sum_eq_zero (fun i m => show cost i p = 0 from if_neg (h i m).not_gt)]
    exact nn p
  have sum := Finset.sum_le_sum lower
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at sum
  have total := sum.trans (Finset.sum_le_sum (fun p _ => upper p))
  simp only [B,branchWeight,Finset.sum_add_distrib,← Finset.mul_sum,order_sum T dx tx,
    order_sum T dz tz,← degree_on sx,← degree_on sz] at total
  have card : S.card ≤ 6 := by
    by_contra! n
    have := mul_le_mul_of_nonneg_right (show (7:ℤ) ≤ S.card by omega)
      (show 0 ≤ mapDegree z by omega)
    omega
  have big : 3 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      show Fintype.card Marks = 9 by decide]
    omega
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq big
  apply no
  apply three_full (b := b) mx my ia T sx sy ux (by omega) U size
  intro i m
  exact Classical.byContradiction (fun h => (Finset.mem_sdiff.mp (sub m)).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem graph_bilinear (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i)))
    : BilinearRelation x y := by
  by_contra no
  have mx : ∀ t, constants C t ≠ x := fun t e => dx (by rw [← e];exact V.D.map_algebraMap t)
  have bad : (V.D x)^2 ∉ baseField x :=
    fun mem => no (derivative_square_graph V dx dy a b ia ib r eq mem)
  obtain ⟨_,c,na,h,ns⟩ := ((graph_dichotomy V dx dy a b ia ib r eq).resolve_left no).1
  let A := rowValue x c 2
  let B := rowValue x c 1
  let F := rowValue x c 0
  let u := 2*A*y+B
  have e : A*y^2+B*y+F = 0 := (row_eval x y c).symm.trans h
  have sq : u^2 = B^2-4*A*F := by
    unfold u
    linear_combination 4*A*e
  have nonrat : u ∉ baseField x := fun m => ns ⟨u,m,sq⟩
  have nu : u ≠ 0 := fun g => nonrat (by rw [g];exact (baseField x).zero_mem)
  have mem : u^2 ∈ baseField x := by
    rw [sq]
    let E := baseField x
    exact E.sub_mem (pow_mem (row_mem x c 1) 2)
      (E.mul_mem (E.mul_mem (show (4:K) ∈ E by simpa only [map_ofNat] using
        (show constants C 4 ∈ E from E.algebraMap_mem 4)) (row_mem x c 2)) (row_mem x c 0))
  obtain ⟨a₀,a₁,a₂,a₃,a₄,poly⟩ := quartic_rows x c
  have drop := discriminant_drop V mx nu mem bad a₀ a₁ a₂ a₃ a₄ (sq.trans poly)
  obtain ⟨z,gen,t,chart,l,k,d,den,rel⟩ := parameter_formula nonrat drop
  obtain ⟨hx,hu⟩ := (gen (baseField z)).mp (base_mem z)
  have sub : baseField x ≤ baseField z := IntermediateField.adjoin_le_iff.mpr
    (by simpa using hx)
  have mz : ∀ j, constants C j ≠ z := by
    intro j g
    have v : z ∈ baseField x := by rw [← g];exact (baseField x).algebraMap_mem j
    exact nonrat ((gen _).mp v).2
  have nz : z ≠ 0 := fun g => mz 0 (by rw [g,map_zero])
  have nx : x ≠ 0 := fun g => mx 0 (by rw [g,map_zero])
  have nt : t ≠ 0 ∧ mapDegree t = mapDegree x := by
    rcases chart with rfl|⟨j,rfl⟩
    · exact ⟨inv_ne_zero nx,degree_invert nx⟩
    exact ⟨shift_nonzero mx j,degree_shift mx j⟩
  have deg := parameter_degree nz nt.1 l k d den rel
  rw [nt.2] at deg
  have my : y ∈ baseField z := by
    let E := baseField z
    have two : (2:K) ∈ E := by simpa only [one_add_one_eq_two] using E.add_mem E.one_mem E.one_mem
    have m := E.div_mem (E.sub_mem hu (sub (row_mem x c 1)))
      (E.mul_mem two (sub (row_mem x c 2)))
    change (2*A*y+B-B)/(2*A) ∈ E at m
    rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) na)] at m
  exact no (parameter_graph V dx dy a b ia ib r eq mz hx my deg)

open scoped ComplexConjugate

theorem forward_bilinear (m : ℕ) (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField) (model : PresentsCurve X r)
    (x y : X.left.functionField)
    (lift : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y)
    (g : genus X ≤ 1) :
    let z := x + constants X Complex.I * y
    let w := x - constants X Complex.I * y
    BilinearRelation z w := by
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
  exact graph_bilinear V dz dw (a ∘ e) (b ∘ e) (ha.comp ie) (ib.comp ie) (r ∘ e)
    (fun i => eq (e i))

def FractionalGraph (x y : K) : Prop :=
  ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ constants C c*x + constants C d ≠ 0 ∧
    y = (constants C a*x + constants C b)/(constants C c*x + constants C d)

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma mobius_coefficients {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y)
    (a b c d : ℂ) (n : ¬ (c = 0 ∧ d = 0 ∧ a = 0 ∧ b = 0))
    (eq : (constants C c*x + constants C d)*y = constants C a*x + constants C b) :
    FractionalGraph x y := by
  have den : constants C c*x + constants C d ≠ 0 := by
    intro e
    rw [e,zero_mul] at eq
    obtain ⟨u,v⟩ := linear_indep mx e
    exact n ⟨u,v,linear_indep mx eq.symm⟩
  refine ⟨a,b,c,d,?_,den,(eq_div_iff den).mpr ((mul_comm _ _).trans eq)⟩
  intro zero
  have t := congrArg (constants C) zero
  rw [map_sub,map_mul,map_mul,map_zero] at t
  by_cases h : c = 0
  · have nd : d ≠ 0 := fun u => den (by rw [h,u,map_zero,zero_mul,zero_add])
    apply my (b/d)
    rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ (constants C).injective).mpr nd)]
    apply mul_left_cancel₀ den
    linear_combination - constants C d * eq - x * t
  apply my (a/c)
  rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ (constants C).injective).mpr h)]
  apply mul_left_cancel₀ den
  linear_combination - constants C c * eq + t

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
lemma bilinear_mobius {x y : K} (mx : ∀ c, constants C c ≠ x)
    (my : ∀ c, constants C c ≠ y) (rel : BilinearRelation x y) :
    FractionalGraph x y := by
  obtain ⟨c,⟨⟨i,j⟩,n⟩,eq⟩ := rel
  have h : ¬ (c (1,1) = 0 ∧ c (0,1) = 0 ∧ c (1,0) = 0 ∧ c (0,0) = 0) := by
    rintro ⟨a,b,d,e⟩
    fin_cases i <;> fin_cases j <;> exact n (by first | exact a | exact b | exact d | exact e)
  unfold boxEval at eq
  rw [Fintype.sum_prod_type] at eq
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at eq
  simp only [monomialBox,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    one_mul,mul_one] at eq
  apply mobius_coefficients mx my (-c (1,0)) (-c (0,0)) (c (1,1)) (c (0,1))
  · simpa only [neg_eq_zero] using h
  rw [map_neg,map_neg];linear_combination eq

theorem four_anchors (V : VectorField C) {x y : K} (dx : V.D x ≠ 0) (dy : V.D y ≠ 0)
    (a b : Fin 8 → ℂ) (ia : Function.Injective a) (ib : Function.Injective b)
    (r : Fin 8 → K) (eq : ∀ i, r i ^ 2 = (x-constants C (a i))*(y-constants C (b i)))
    : ∃ S : Finset (Fin 8), 4 ≤ S.card ∧ ∀ i ∈ S, ∃ p : Pt, Value p x (a i) ∧ Value p y (b i) := by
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
  let U := Finset.univ.filter (fun i : Fin 8 => some i ∈ S)
  have sub : S ⊆ insert none (U.image some) := by
    intro i m
    cases i with
    | none => simp
    | some i => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have k : (U.image some).card ≤ U.card := Finset.card_image_le
  refine ⟨U,by omega,?_⟩
  intro i m
  obtain ⟨p,u,v⟩ := hit _ (Finset.mem_filter.mp m).2
  have val {z : K} (mz : ∀ t, constants C t ≠ z) {f : Fin 8 → ℂ}
      (h : 0 < contactAt z f p (some i)) : Value p z (f i) := by
    have e := contact_finite mz f p i
    rw [contactAt] at h e
    unfold depth at *
    exact ⟨fun _ => by omega,fun _ => by omega⟩
  exact ⟨p,val mx u,val my v⟩

open scoped ComplexConjugate

theorem forward_mobius (m : ℕ) (a : Fin m → ℂ) (hm : 8 ≤ m) (ha : Function.Injective a)
    (X : Model) [IsIntegral X.left] (r : Fin m → X.left.functionField) (model : PresentsCurve X r)
    (x y : X.left.functionField)
    (lift : Lift (fun i => constants X (a i).re) (fun i => constants X (a i).im) r x y)
    (g : genus X ≤ 1) :
    let z := x + constants X Complex.I * y
    let w := x - constants X Complex.I * y
    ∃ A B E F : ℂ, A*F-B*E ≠ 0 ∧ constants X E*z + constants X F ≠ 0 ∧
      w = (constants X A*z + constants X B)/(constants X E*z + constants X F) ∧
      ∃ S : Finset (Fin m), 4 ≤ S.card ∧ ∀ i ∈ S,
        (E*a i+F)*conj (a i) = A*a i+B := by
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
  have mx : ∀ t, constants X t ≠ z := fun t h => dz (by rw [← h];exact V.D.map_algebraMap t)
  have my : ∀ t, constants X t ≠ w := fun t h => dw (by rw [← h];exact V.D.map_algebraMap t)
  obtain ⟨A,B,E,F,n,den,rel⟩ := bilinear_mobius mx my (forward_bilinear m a hm ha X r model x y lift g)
  obtain ⟨U,card,hit⟩ := four_anchors V dz dw (a ∘ e) (b ∘ e) (ha.comp ie) (ib.comp ie)
    (r ∘ e) (fun i => eq (e i))
  refine ⟨A,B,E,F,n,den,rel,U.image e,by rwa [Finset.card_image_of_injective _ ie],?_⟩
  intro j m
  obtain ⟨i,mi,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨p,u,v⟩ := hit i mi
  have l := (((value_scalar p E).mul u).add (value_scalar p F)).mul v
  have g' := (eq_div_iff den).mp rel
  rw [mul_comm] at g'
  rw [g'] at l
  exact l.unique (((value_scalar p A).mul u).add (value_scalar p B))

end Geometry017.Direct
end
end
