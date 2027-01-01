import DistanceCurves.Generic.Cubic
import DistanceCurves.Generic.GlobalForms

/-!
# Functions with a single pole

`eventual_poles`: for every closed point `p` and every large `n` some function has a pole of order `n`
at `p` and no other pole. `triple_of_double`: if the genus is at most one and a function has a single
pole, of order two, then another one has a single pole of order three at the same point.
-/

set_option autoImplicit false

/-! ### Odd017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField}

lemma Sole.moving_two (sx : Sole p 2 x) : ∀ c, constants C c ≠ x := by
  intro c e
  have m := (value_scalar p c).reg
  rw [e] at m
  have := m sx.nz
  have := sx.ord
  omega

lemma Sole.shift_two (sx : Sole p 2 x) (c : ℂ) : Sole p 2 (x-constants C c) := by
  have k (q : Pt) : min ((valAt q).o (x-constants C c)) 0 = min ((valAt q).o x) 0 :=
    common_poles sx.moving_two c q
  refine ⟨shift_nonzero sx.moving_two c,?_,fun q m _ => ?_⟩
  · have := k p
    have := sx.ord
    omega
  have := k q
  have := sx.away q m sx.nz
  omega

theorem odd_exists (sx : Sole p 2 x) : ∃ n : ℕ, n % 2 = 1 ∧ ∃ y : K, Sole p n y := by
  classical
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  suffices ∀ (s : Finset Pt) (f : K) (k : ℕ), f ≠ 0 → (valAt p).o f = -((2*k+1:ℕ):ℤ) →
      (∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast f 0) →
      ∃ n : ℕ, n % 2 = 1 ∧ ∃ y : K, Sole p n y from
    this (principalOnCurve C t⁻¹).support t⁻¹ 0 (inv_ne_zero nt)
      (by rw [LocalOrder.invO _ nt,ot];norm_num)
      (fun q _ m _ => by rw [outside_order m])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f k n o h
    exact ⟨2*k+1,by omega,f,n,o,fun q ne => h q ne (by simp)⟩
  | @insert q s mq ih =>
    intro f k nf of' h
    by_cases e : q = p
    · subst q
      exact ih f k nf of' (fun r nr m => h r nr (by simp [nr,m]))
    obtain ⟨c,w⟩ := value_of_regular q (sx.away q e)
    let z := x-constants C c
    have sz := sx.shift_two c
    let n := poles f q
    have nz : z ≠ 0 := sz.nz
    apply ih (f*z^n) (k+n) (mul_ne_zero nf (pow_ne_zero n nz))
    · rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz,
        show (valAt p).o z = -2 from sz.ord]
      omega
    intro r nr mr _
    rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz]
    by_cases t : r = q
    · subst r
      have vz : 1 ≤ (valAt q).o z := w.modP nz
      have l := mul_le_mul_of_nonneg_left vz (Int.natCast_nonneg n)
      unfold n poles at *
      omega
    exact add_nonneg (h r nr (by simp [t,mr]) nf)
      (mul_nonneg (by positivity) (sz.away r nr nz))

def FirstOdd (p : Pt) (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ∀ m : ℕ, m % 2 = 1 → ∀ z : K, Sole p m z → n ≤ m

theorem first_odd (sx : Sole p 2 x) : ∃ n : ℕ, FirstOdd p n ∧ ∃ y : K, Sole p n y := by
  classical
  have h := odd_exists sx
  obtain ⟨odd,z⟩ := Nat.find_spec h
  exact ⟨_,⟨odd,fun m o y k => Nat.find_min' h ⟨o,y,k⟩⟩,z⟩
end Geometry017.Direct
end
end

/-! ### Quadratic017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField} {n : ℕ}

def polynomials {F : Type} [Field F] [Algebra ℂ F] (x : F) := Algebra.adjoin ℂ ({x} : Set F)

theorem reduce_quadratic (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (k : ℕ) (le : k ≤ 2*n) (f : K) (hf : Away p f) (of' : (valAt p).atLeast f (-(k:ℤ))) :
    ∃ a ∈ polynomials x, ∃ b ∈ polynomials x, f = a+b*y ∧ (valAt p).atLeast b (1-(n:ℤ)) := by
  let A := polynomials x
  have mx : x ∈ A := Algebra.subset_adjoin (by simp : x ∈ ({x} : Set K))
  have ca (c : ℂ) : constants C c ∈ A := A.algebraMap_mem c
  induction k generalizing f with
  | zero =>
    obtain ⟨c,rfl⟩ := constant_of_all_stalks f (fun q => by
      apply (actual_mem (smooth_dvr C) q _).mpr
      by_cases h : q = p
      · subst q;simpa using of'
      exact hf q h)
    exact ⟨_,ca c,0,A.zero_mem,by simp,by simp [LocalOrder.atLeast]⟩
  | succ k ih =>
    by_cases ev : (k+1)%2 = 0
    · let i := (k+1)/2
      have hi : i*2 = k+1 := by unfold i;omega
      have h : Sole p (k+1) (x^i) := by simpa only [hi] using sx.pow i
      obtain ⟨c,g,v⟩ := lower_pole hf of' h
      obtain ⟨a,ma,b,mb,e,t⟩ := ih (by omega) _ g v
      refine ⟨_,A.add_mem ma (A.mul_mem (ca c) (A.pow_mem mx i)),b,mb,?_,t⟩
      change f-constants C c*x^i = a+b*y at e
      linear_combination e
    by_cases short : k+1 < n
    · apply ih (by omega) f hf
      intro nf
      have b := of' nf
      by_contra! lt
      have e : (valAt p).o f = -((k+1:ℕ):ℤ) := by omega
      exact short.not_ge (m.2 (k+1) (by omega) f ⟨nf,e,hf⟩)
    let i := (k+1-n)/2
    have odd := m.1
    have hi : i*2+n = k+1 := by unfold i;omega
    have h : Sole p (k+1) (x^i*y) := by simpa only [hi] using (sx.pow i).mul sy
    obtain ⟨c,g,v⟩ := lower_pole hf of' h
    obtain ⟨a,ma,b,mb,e,t⟩ := ih (by omega) _ g v
    refine ⟨a,ma,_,A.add_mem mb (A.mul_mem (ca c) (A.pow_mem mx i)),?_,?_⟩
    · change f-constants C c*(x^i*y) = a+b*y at e
      linear_combination e
    apply (valAt p).add t
    apply scale_order p c
    intro _
    rw [(sx.pow i).ord]
    omega

lemma poly_value {q : Pt} {c : ℂ} (h : Value p x c) (k : Value q x c)
    {z : K} (m : z ∈ polynomials x) : ∃ a, Value p z a ∧ Value q z a := by
  unfold polynomials at m
  induction m using Algebra.adjoin_induction with
  | mem z e =>
    obtain rfl := Set.mem_singleton_iff.mp e
    exact ⟨c,h,k⟩
  | algebraMap d => exact ⟨d,value_scalar p d,value_scalar q d⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨u,a,b⟩ := ha
    obtain ⟨v,d,e⟩ := hb
    exact ⟨u+v,a.add d,b.add e⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨u,a,b⟩ := ha
    obtain ⟨v,d,e⟩ := hb
    exact ⟨u*v,a.mul d,b.mul e⟩
end Geometry017.Direct
end
end

/-! ### Branch017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField} {n : ℕ}

theorem square_model (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n) :
    ∃ z : K, Sole p n z ∧ z^2 ∈ polynomials x := by
  have h := sy.pow 2
  obtain ⟨a,ma,b,mb,e,t⟩ := reduce_quadratic sx sy m (2*n) le_rfl _ h.away
    (fun _ => h.ord.ge)
  let c : ℂ := 2⁻¹
  let z := y-c • b
  have bz := scale_order p c t
  have nz : z ≠ 0 := by
    intro v
    have ex : y = c • b := sub_eq_zero.mp v
    rw [← ex] at bz
    have := bz sy.nz
    have := sy.ord
    omega
  have oz : (valAt p).o z = -(n:ℤ) := by
    by_cases u : c • b = 0
    · simpa [z,u] using sy.ord
    have a := (valAt p).triangle sy.nz u nz
    have k := (valAt p).triangle nz (neg_ne_zero.mpr u)
      (by rw [sub_neg_eq_add];unfold z;rw [sub_add_cancel];exact sy.nz)
    rw [LocalOrder.neg,sub_neg_eq_add,show z+c • b = y from sub_add_cancel _ _] at k
    change min _ _ ≤ (valAt p).o z at a
    have := bz u
    have := sy.ord
    omega
  have ab : Away p b := by
    intro q ne
    obtain ⟨d,w⟩ := value_of_regular q (sx.away q ne)
    obtain ⟨_,u,_⟩ := poly_value w w mb
    exact u.reg
  refine ⟨z,⟨nz,oz,sy.away.subscale ab c⟩,?_⟩
  let A := polynomials x
  have k : constants C c ∈ A := A.algebraMap_mem c
  have eq : z^2 = a+(constants C c*b)^2 := by
    change (y-constants C c*b)^2 = _
    unfold c
    rw [map_inv₀,map_ofNat]
    linear_combination e
  rw [eq]
  exact A.add_mem ma (A.pow_mem (A.mul_mem k mb) 2)

lemma two_zeros (sx : Sole p 2 x) (q : Pt) (hq : 2 ≤ (valAt q).o x) :
    (valAt q).o x = 2 ∧ ∀ r, 0 < (valAt r).o x → r = q := by
  classical
  let T := (principalOnCurve C x).support
  have m : q ∈ T := Finsupp.mem_support_iff.mpr (show (valAt q).o x ≠ 0 by omega)
  have u : ∑ r ∈ T, zeros x r ≤ 2 := by
    apply (zeros_le_poles (C := C) x sx.nz).trans
    change ∑ r ∈ T, poles x r ≤ 2
    rw [Finset.sum_eq_single p]
    · simp [poles,sx.ord]
    · intro r _ e
      have k := sx.away r e sx.nz
      unfold poles
      omega
    intro hp
    have a := outside_order (f := x) (p := p) hp
    have := sx.ord
    omega
  have l := (Finset.single_le_sum (f := fun i => zeros x i) (fun _ _ => Nat.zero_le _) m).trans u
  constructor
  · unfold zeros at l
    omega
  intro r v
  by_contra e
  have b : r ∈ T := Finsupp.mem_support_iff.mpr (ne_of_gt v)
  have a : ({r,q} : Finset Pt) ⊆ T := Finset.insert_subset b (Finset.singleton_subset_iff.mpr m)
  have k := (Finset.sum_le_sum_of_subset (f := fun i => zeros x i) a).trans u
  rw [Finset.sum_insert (by simp [e]),Finset.sum_singleton] at k
  unfold zeros at k
  omega

theorem branch_order (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (big : 2 ≤ n) (sq : y^2 ∈ polynomials x) (q : Pt) (ne : q ≠ p)
    (hy : 0 < (valAt q).o y) {c : ℂ} (w : Value q x c) :
    (valAt q).o (x-constants C c) = 2 ∧ (valAt q).o y = 1 := by
  let z := x-constants C c
  have sz : Sole p 2 z := sx.shift_two c
  have ex : ∃ r : Pt, r ≠ p ∧ (valAt r).o y < (valAt r).o z := by
    by_contra! h
    have d : Sole p (n-2) (y/z) := by
      refine ⟨div_ne_zero sy.nz sz.nz,?_,fun r e _ => ?_⟩
      · rw [LocalOrder.divO _ sy.nz sz.nz,sy.ord,sz.ord];omega
      rw [LocalOrder.divO _ sy.nz sz.nz]
      exact sub_nonneg.mpr (h r e)
    have := m.1
    have := m.2 (n-2) (by omega) _ d
    omega
  obtain ⟨r,rp,h⟩ := ex
  have y0 := sy.away r rp sy.nz
  have v : Value r x c := ⟨sx.away r rp,fun _ => by change 1 ≤ (valAt r).o z;omega⟩
  obtain ⟨d,u,t⟩ := poly_value w v sq
  have k := u.unique ((value_zero (p := q) (x := y) (fun _ => hy)).pow 2)
  have l := t.modP
  rw [k,zero_pow (by decide : 2 ≠ 0),map_zero,sub_zero] at l
  have j := l (pow_ne_zero 2 sy.nz)
  rw [ord_power sy.nz] at j
  have b : 2 ≤ (valAt r).o z := by omega
  obtain ⟨e,only⟩ := two_zeros sz r b
  have a := only q (w.modP sz.nz)
  subst q
  exact ⟨e,by omega⟩
end Geometry017.Direct
end
end

/-! ### Double017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField} {n : ℕ}

lemma double_derivative (sx : Sole p 2 x) (D : Derivation ℂ K K)
    (reg : ∀ f, inStalk C p f → inStalk C p (D f)) :
    (valAt p).atLeast (D x) (-3) := by
  have o : (valAt p).o x⁻¹ = 2 := by rw [LocalOrder.invO _ sx.nz,sx.ord];norm_num
  have h := (regular_iff p D _ (inv_ne_zero sx.nz) (by omega : 0 < (valAt p).o x⁻¹)).mp reg
  rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul] at h
  intro nd
  have u := h (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero sx.nz)) nd))
  rw [LocalOrder.neg,LocalOrder.product _ (pow_ne_zero 2 (inv_ne_zero sx.nz)) nd,
    ord_power (inv_ne_zero sx.nz)] at u
  omega

lemma derivative_away (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (big : 2 ≤ n) (sq : y^2 ∈ polynomials x) (q : Pt) (ne : q ≠ p)
    (D : Derivation ℂ K K) (reg : ∀ f, inStalk C q f → inStalk C q (D f)) :
    (valAt q).atLeast (D x) ((valAt q).o y) := by
  have u := sx.away q ne
  by_cases h : 0 < (valAt q).o y
  · obtain ⟨c,w⟩ := value_of_regular q u
    obtain ⟨e,k⟩ := branch_order sx sy m big sq q ne h w
    have d := (regular_iff q D _ (shift_nonzero sx.moving_two c)
      (by rw [e];decide)).mp reg
    rw [map_sub,show D (constants C c) = 0 from D.map_algebraMap c,sub_zero,e] at d
    rw [k]
    exact d
  have a := (actual_mem (smooth_dvr C) q _).mp (reg x ((actual_mem (smooth_dvr C) q _).mpr u))
  exact fun nz => (le_of_not_gt h).trans (a nz)

theorem two_forms (sx : Sole p 2 x) (sy : Sole p n y) (m : FirstOdd p n)
    (big : 5 ≤ n) (sq : y^2 ∈ polynomials x) (q : Pt) :
    RegDiff C q (y⁻¹ • KaehlerDifferential.D ℂ K x) ∧
    RegDiff C q (x • y⁻¹ • KaehlerDifferential.D ℂ K x) := by
  obtain ⟨t,nt,ot⟩ := (valAt q).param
  obtain ⟨D,dt,reg⟩ := parameter_derivation q nt ot
  rw [reg_iff_derivative q nt ot D dt,reg_iff_derivative q nt ot D dt,
    D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential.map_smul,
    D.liftKaehlerDifferential_comp_D,smul_eq_mul,smul_eq_mul,
    actual_mem (smooth_dvr C),actual_mem (smooth_dvr C)]
  simp only [D.liftKaehlerDifferential.map_smul,D.liftKaehlerDifferential_comp_D,smul_eq_mul]
  by_cases h : q = p
  · subst q
    have a : (valAt p).atLeast (y⁻¹*D x) 2 := by
      intro nz
      have d := (mul_ne_zero_iff.mp nz).2
      rw [LocalOrder.product _ (inv_ne_zero sy.nz) d,LocalOrder.invO _ sy.nz,sy.ord]
      have := double_derivative sx D reg d
      omega
    exact ⟨fun z => le_trans (by decide : (0:ℤ) ≤ 2) (a z),
      (valAt p).mul (show (valAt p).atLeast x (-2) from fun _ => sx.ord.ge) a⟩
  have a : (valAt q).atLeast (y⁻¹*D x) 0 := by
    intro nz
    have d := (mul_ne_zero_iff.mp nz).2
    rw [LocalOrder.product _ (inv_ne_zero sy.nz) d,LocalOrder.invO _ sy.nz]
    have := derivative_away sx sy m (by omega) sq q h D reg d
    omega
  exact ⟨a,(valAt q).mul (sx.away q h) a⟩

theorem first_odd_le_three (g : genus C ≤ 1) (sx : Sole p 2 x) (sy : Sole p n y)
    (m : FirstOdd p n) : n ≤ 3 := by
  by_contra! h
  have big : 5 ≤ n := by have := m.1;omega
  obtain ⟨z,sz,sq⟩ := square_model sx sy m
  have both := two_forms sx sz m big sq
  have dx : KaehlerDifferential.D ℂ K x ≠ 0 := by
    obtain ⟨D,nd⟩ := derivation_exists C
    have o : 0 < (valAt p).o x⁻¹ := by rw [LocalOrder.invO _ sx.nz,sx.ord];norm_num
    have ne := positive_derivative p D nd (inv_ne_zero sx.nz) o
    intro e
    have v := D.liftKaehlerDifferential_comp_D x
    rw [e,map_zero] at v
    exact ne (by rw [Derivation.leibniz_inv,← v,smul_zero])
  obtain ⟨c,e⟩ := only_scalar_multiple C g (smul_ne_zero (inv_ne_zero sz.nz) dx)
    (fun q => (both q).1) x (fun q => (both q).2)
  exact sx.moving_two c e
end Geometry017.Direct
end
end

/-! ### GapDouble017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x : C.left.functionField}

lemma Away.obstruction_zero (h : Away p x) : obstructionMap p x = 0 := by
  rw [obstruction_kernel]
  refine ⟨x,fun q => ?_⟩
  by_cases e : q = p
  · subst q;simp [LocalOrder.atLeast]
  rw [atOne_away C p q e,zero_sub]
  intro k
  rw [LocalOrder.neg]
  exact h q e (neg_ne_zero.mp k)

theorem gap_of_orders (p : Pt) (h : ∀ n : ℕ, 2 ≤ n → ∃ y : K, Sole p n y) :
    gapRank p ≤ 1 := by
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  let L := obstructionMap p
  have o : (valAt p).o t⁻¹ = -1 := by rw [LocalOrder.invO _ nt,ot]
  have aux (n : ℕ) (f : K) (m : (valAt p).atLeast f (-(n:ℤ))) :
      ∃ a : ℂ, a • L t⁻¹ = L f := by
    induction n generalizing f with
    | zero =>
      refine ⟨0,?_⟩
      rw [zero_smul]
      symm
      apply (obstruction_kernel p _).mpr
      refine ⟨0,fun q => ?_⟩
      by_cases e : q = p
      · subst q;simpa using m
      simp [atOne_away C p q e,LocalOrder.atLeast]
    | succ n ih =>
      by_cases e : n = 0
      · subst n
        obtain ⟨a,k⟩ := cancel_lead p (inv_ne_zero nt) (f := f) (by rw [o];exact m)
        rw [o,neg_add_cancel] at k
        obtain ⟨b,u⟩ := ih _ (by simpa using k : (valAt p).atLeast (f-a • t⁻¹) (-((0:ℕ):ℤ)))
        rw [map_sub,L.map_smul] at u
        exact ⟨b+a,by rw [add_smul,u,sub_add_cancel]⟩
      obtain ⟨y,sy⟩ := h (n+1) (by omega)
      obtain ⟨a,k⟩ := cancel_lead p sy.nz (f := f) (by rw [sy.ord];exact m)
      rw [sy.ord,show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at k
      obtain ⟨b,u⟩ := ih _ k
      have z : L y = 0 := sy.away.obstruction_zero
      rw [map_sub,L.map_smul,z,smul_zero,sub_zero] at u
      exact ⟨b,u⟩
  apply rank_le_one (R := ℂ) (⟨L t⁻¹,t⁻¹,rfl⟩ : LinearMap.range L)
  rintro ⟨w,f,rfl⟩
  obtain ⟨a,e⟩ := aux (poles f p) f (fun _ => by unfold poles;omega)
  exact ⟨a,Subtype.ext e⟩

theorem triple_of_double (g : genus C ≤ 1) (sx : Sole p 2 x) : ∃ y : K, Sole p 3 y := by
  obtain ⟨n,m,y,sy⟩ := first_odd sx
  have l := first_odd_le_three g sx sy m
  have := m.1
  rcases (show n = 1 ∨ n = 3 by omega) with rfl|rfl
  · exact ⟨_,sy.pow 3⟩
  exact ⟨_,sy⟩

theorem gap_iff_double (g : genus C ≤ 1) (p : Pt) :
    gapRank p ≤ 1 ↔ ∃ x : K, Sole p 2 x := by
  constructor
  · intro k
    by_cases h : HasSimplePole C
    · obtain ⟨y,t⟩ := simple_everywhere h p
      have s : Sole p 1 y := ⟨t.nz,t.ord,fun q e _ => t.away q e⟩
      exact ⟨_,s.pow 2⟩
    exact small_gap_poles p k h 2 le_rfl
  rintro ⟨x,sx⟩
  obtain ⟨y,sy⟩ := triple_of_double g sx
  apply gap_of_orders
  intro n hn
  obtain ⟨z,_,hz⟩ := all_orders sx sy n hn
  exact ⟨_,hz⟩

theorem vector_double (g : genus C ≤ 1) (sx : Sole p 2 x) : Nonempty (VectorField C) := by
  obtain ⟨_,sy⟩ := triple_of_double g sx
  exact vector_of_two_three sx sy

end Geometry017.Direct
end
end

/-! ### Unbounded017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

/-- Forget one point in the dimension estimate, assuming every function
regular away from it is constant. -/
def exceptBound (v : Pt) (E : Pt → ℕ) (f : K) : Prop :=
  ∀ p, p ≠ v → (valAt p).atLeast f (-(E p:ℤ))

lemma except_sub {v : Pt} {E : Pt → ℕ} {f g : K} (h : exceptBound v E f)
    (k : exceptBound v E g) (a : ℂ) : exceptBound v E (f-a • g) := by
  intro p e
  rw [sub_eq_add_neg,← neg_smul]
  exact (valAt p).add (h p e) (scale_order p (-a) (k p e))

theorem except_span (v : Pt) (only : ∀ f : K, Away v f → ∃ c, constants C c = f)
    (s : Finset Pt) (vs : v ∉ s) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) :
    ∃ B : Finset K, B.card ≤ (∑ p ∈ s, E p) + 1 ∧
      ∀ f, exceptBound v E f → f ∈ Submodule.span ℂ (B : Set K) := by
  classical
  generalize hn : ∑ p ∈ s, E p = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases z : ∀ p, E p = 0
    · refine ⟨{1}, by simp, fun f hf => ?_⟩
      obtain ⟨c,rfl⟩ := only f (fun p np => by simpa [z] using hf p np)
      have m : (1:K) ∈ Submodule.span ℂ (({1} : Finset K) : Set K) :=
        Submodule.subset_span (by simp)
      have k := Submodule.smul_mem _ c m
      change constants C c * 1 ∈ _ at k
      rwa [mul_one] at k
    push Not at z
    obtain ⟨p,hp⟩ := z
    have mem : p ∈ s := Classical.byContradiction fun h => hp (out p h)
    have np : p ≠ v := fun e => vs (e ▸ mem)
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
    have smaller (f : K) (hf : exceptBound v E f)
        (u : (valAt p).atLeast f (-(E p:ℤ)+1)) : exceptBound v F f := by
      intro q nq
      by_cases e : q = p
      · subst q
        intro ne
        have := u ne
        simp only [F,if_true]
        omega
      simpa [F,e] using hf q nq
    by_cases ex : ∃ g : K, exceptBound v E g ∧ g ≠ 0 ∧ (valAt p).o g = -(E p:ℤ)
    · obtain ⟨g,hg,ng,og⟩ := ex
      refine ⟨insert g B, (Finset.card_insert_le _ _).trans (by omega), fun f hf => ?_⟩
      obtain ⟨a,r⟩ := cancel_lead p ng (f := f) (by rw [og]; exact hf p np)
      rw [og] at r
      let M := Submodule.span ℂ ((insert g B : Finset K) : Set K)
      have m : f-a • g ∈ M := (Submodule.span_mono (show (B : Set K) ⊆
          ((insert g B : Finset K) : Set K) from fun x hx => Finset.mem_insert_of_mem hx))
          (b _ (smaller _ (except_sub hf hg a) r))
      have k : g ∈ M := Submodule.subset_span (by simp)
      change f ∈ M
      simpa using M.add_mem m (M.smul_mem a k)
    refine ⟨B,by omega,fun f hf => b _ (smaller f hf ?_)⟩
    intro ne
    have a := hf p np ne
    have t : (valAt p).o f ≠ -(E p:ℤ) := fun e => ex ⟨f,hf,ne,e⟩
    omega

theorem except_count (v : Pt) (only : ∀ f : K, Away v f → ∃ c, constants C c = f) {ι : Type} [Fintype ι] (b : ι → K) (li : LinearIndependent ℂ b)
    (s : Finset Pt) (vs : v ∉ s) (E : Pt → ℕ) (out : ∀ p ∉ s, E p = 0) (ok : ∀ i, exceptBound v E (b i)) :
    Fintype.card ι ≤ (∑ p ∈ s, E p) + 1 := by
  classical
  obtain ⟨B,hB,m⟩ := except_span v only s vs E out
  let M := Submodule.span ℂ (B : Set K)
  let v : ι → M := fun i => ⟨b i,m _ (ok i)⟩
  have hl : LinearIndependent ℂ v := LinearIndependent.of_comp M.subtype li
  have le : Module.finrank ℂ M ≤ B.card := by
    simpa using (finrank_span_le_card (R := ℂ) (B : Set K))
  exact hl.fintype_card_le_finrank.trans (le.trans hB)
end Geometry017.Direct
end
end

/-! ### ExistPole017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

lemma strict_count (v : Pt) (only : ∀ f : K, Away v f → ∃ c, constants C c = f)
    {ι : Type} [Fintype ι] (f : K) (nf : f ≠ 0) (ofv : (valAt v).o f = -1)
    (b : ι → K) (nb : ∀ i, b i ≠ 0)
    (li : ∀ N : ℕ, LinearIndependent ℂ (fun i : Fin N × ι => f^i.1.val * b i.2)) :
    Fintype.card ι < ∑ p ∈ (principalOnCurve C f).support, poles f p := by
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
  have mv : v ∈ T := sub (Finsupp.mem_support_iff.mpr
    (show (valAt v).o f ≠ 0 by rw [ofv];decide))
  let F := fun p => if p = v then 0 else E p
  have le := except_count v only _ (li N) (T.erase v) (Finset.notMem_erase _ _) F
    (fun p m => by
      by_cases e : p = v
      · simp [F,e]
      simp [F,e,out p (fun u => m (Finset.mem_erase.mpr ⟨e,u⟩))])
    (fun i p ne => by simpa [F,ne] using ok i p)
  have sm : ∑ p ∈ T.erase v, F p = ∑ p ∈ T.erase v, E p :=
    Finset.sum_congr rfl (fun p m => if_neg (Finset.mem_erase.mp m).1)
  rw [sm] at le
  have big : N ≤ E v := by simp [E,poles,ofv]
  have step := Finset.sum_erase_add _ E mv
  have le' : N * Fintype.card ι + N ≤ (∑ p ∈ T, E p)+1 := by
    rw [Fintype.card_prod,Fintype.card_fin] at le
    omega
  have total : ∑ p ∈ S, poles f p = ∑ p ∈ T, poles f p := by
    apply Finset.sum_subset sub
    intro p _ h
    simp [poles,outside_order (f := f) (p := p) h]
  simp only [E,Finset.sum_add_distrib,← Finset.mul_sum,← total] at le'
  change Fintype.card ι < ∑ p ∈ S, poles f p
  by_contra! h
  have t := Nat.mul_le_mul_left N h
  have en : N = (∑ p ∈ T,B p)+2 := rfl
  omega

theorem some_pole (v : Pt) : ∃ n : ℕ, 0 < n ∧ ∃ f : K, Sole v n f := by
  classical
  by_contra! fail
  have only (f : K) (h : Away v f) : ∃ c, constants C c = f := by
    apply constant_of_all_stalks
    intro p
    apply (actual_mem (smooth_dvr C) p _).mpr
    by_cases e : p = v
    · subst p
      intro nz
      change 0 ≤ (valAt v).o f
      by_contra! lt
      exact fail (poles f v) (by unfold poles;omega) f ⟨nz,by unfold poles;omega,h⟩
    exact h p e
  obtain ⟨t,nt,ot⟩ := (valAt v).param
  let f := t⁻¹
  have nf : f ≠ 0 := inv_ne_zero nt
  have ofv : (valAt v).o f = -1 := by unfold f;rw [LocalOrder.invO _ nt,ot]
  let T := (principalOnCurve C f).support
  let S := T.filter (fun p => 0 < (valAt p).o f)
  let w := zeros f
  have wf (p) (m : p ∈ S) : (valAt p).o f = (w p:ℤ) :=
    (Int.toNat_of_nonneg (Finset.mem_filter.mp m).2.le).symm
  choose b nb own other using fun i : Slots S w =>
    jet_basis S w i.1.val i.1.property i.2.val
  have h := strict_count v only f nf ofv b nb (independent_powers S w f nf wf b nb own other)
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
  have k := zeros_le_poles (C := C) f⁻¹ (inv_ne_zero nf)
  have inv (p : ClosedPt C) : (valAt p).o f⁻¹ = -(valAt p).o f := LocalOrder.invO _ nf
  have ef : (principalOnCurve C f⁻¹).support = (principalOnCurve C f).support := by
    ext p
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    change (valAt p).o f⁻¹ ≠ 0 ↔ (valAt p).o f ≠ 0
    rw [inv,neg_ne_zero]
  rw [ef] at k
  simp only [zeros,poles,inv,neg_neg] at k
  exact (not_lt_of_ge k) h
end Geometry017.Direct
end
end

/-! ### Cofinite017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {x y : C.left.functionField}

lemma pole_shift {m : ℕ} (sx : Sole p m x) (hm : 0 < m) (c : ℂ) :
    Sole p m (x-constants C c) := by
  have mov : ∀ a, constants C a ≠ x := by
    intro a h
    have b := (value_scalar p a).reg
    rw [h] at b
    have := b sx.nz
    have := sx.ord
    omega
  have k (q : Pt) : min ((valAt q).o (x-constants C c)) 0 = min ((valAt q).o x) 0 :=
    common_poles mov c q
  refine ⟨shift_nonzero mov c,?_,fun q m _ => ?_⟩
  · have := k p
    have := sx.ord
    omega
  have := k q
  have := sx.away q m sx.nz
  omega

theorem residue_one_pole {m : ℕ} (sx : Sole p m x) (hm : 0 < m) : ∃ k : ℕ, ∃ y : K, Sole p (m*k+1) y := by
  classical
  obtain ⟨t,nt,ot⟩ := (valAt p).param
  suffices ∀ (s : Finset Pt) (f : K) (k : ℕ), f ≠ 0 → (valAt p).o f = -((m*k+1:ℕ):ℤ) →
      (∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast f 0) →
      ∃ k : ℕ, ∃ y : K, Sole p (m*k+1) y from
    this (principalOnCurve C t⁻¹).support t⁻¹ 0 (inv_ne_zero nt)
      (by rw [LocalOrder.invO _ nt,ot];norm_num)
      (fun q _ m _ => by rw [outside_order m])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f k n o h
    exact ⟨k,f,n,o,fun q ne => h q ne (by simp)⟩
  | @insert q s mq ih =>
    intro f k nf of' h
    by_cases e : q = p
    · subst q
      exact ih f k nf of' (fun r nr m => h r nr (by simp [nr,m]))
    obtain ⟨c,w⟩ := value_of_regular q (sx.away q e)
    let z := x-constants C c
    have sz := pole_shift sx hm c
    let n := poles f q
    have nz : z ≠ 0 := sz.nz
    apply ih (f*z^n) (k+n) (mul_ne_zero nf (pow_ne_zero n nz))
    · rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz,
        show (valAt p).o z = -(m:ℤ) from sz.ord,of']
      push_cast
      ring
    intro r nr mr _
    rw [LocalOrder.product _ nf (pow_ne_zero n nz),ord_power nz]
    by_cases t : r = q
    · subst r
      have vz : 1 ≤ (valAt q).o z := w.modP nz
      have l := mul_le_mul_of_nonneg_left vz (Int.natCast_nonneg n)
      unfold n poles at *
      omega
    exact add_nonneg (h r nr (by simp [t,mr]) nf)
      (mul_nonneg (by positivity) (sz.away r nr nz))

theorem eventual_poles (p : Pt) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ f : K, Sole p n f := by
  obtain ⟨m,hm,x,sx⟩ := some_pole p
  obtain ⟨k,y,sy⟩ := residue_one_pole sx hm
  refine ⟨m*(m*k+1),?_⟩
  intro n le
  let r := n % m
  let b := n / m
  have rb : r*k ≤ b := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      r*k*m = r*(m*k) := by ring
      _ ≤ m*(m*k+1) := Nat.mul_le_mul (Nat.mod_lt _ hm).le (Nat.le_succ _)
      _ ≤ n := le
  have e : (b-r*k)*m + r*(m*k+1) = n := by
    calc
      _ = r+(b-r*k+r*k)*m := by ring
      _ = n := by rw [Nat.sub_add_cancel rb,mul_comm b];exact Nat.mod_add_div n m
  exact ⟨_,by simpa only [e] using (sx.pow (b-r*k)).mul (sy.pow r)⟩

def PoleGaps (p : Pt) : Set ℕ := {n | ¬ ∃ f : K, Sole p n f}

end Geometry017.Direct
end
end

/-! ### GapBasis017 -/

section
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

end Geometry017.Direct
end
end

/-! ### Dimension017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

def poleSpace (p : Pt) (n : ℕ) : Submodule ℂ K where
  carrier := {f | Away p f ∧ (valAt p).atLeast f (-(n:ℤ))}
  zero_mem' := ⟨fun _ _ => by simp [LocalOrder.atLeast],by simp [LocalOrder.atLeast]⟩
  add_mem' := by
    rintro f g ⟨h,a⟩ ⟨k,b⟩
    exact ⟨fun q e => (valAt q).add (h q e) (k q e),(valAt p).add a b⟩
  smul_mem' := by
    rintro c f ⟨h,a⟩
    exact ⟨fun q e => scale_order q c (h q e),scale_order p c a⟩

open Classical in
def realized (p : Pt) (n : ℕ) := (Finset.range (n+1)).filter (fun i => i ∉ PoleGaps p)

lemma realized_exists (p : Pt) (n : ℕ) (i : realized p n) :
    ∃ x : poleSpace p n, Sole p i.val x.val := by
  classical
  obtain ⟨l,k⟩ := Finset.mem_filter.mp i.property
  obtain ⟨x,h⟩ := (Classical.byContradiction (fun t => k t) : ∃ x : K, Sole p i.val x)
  have := Finset.mem_range.mp l
  exact ⟨⟨x,h.away,fun _ => by rw [h.ord];omega⟩,h⟩

lemma nonpositive_away (p : Pt) (f : K) (nf : f ≠ 0) (h : Away p f) :
    (valAt p).o f ≤ 0 := by
  by_contra! pos
  obtain ⟨c,e⟩ := constant_of_all_stalks f (fun q => by
    apply (actual_mem (smooth_dvr C) q _).mpr
    by_cases k : q = p
    · subst q;exact fun _ => pos.le
    exact h q k)
  have a := scalar_positive p c (by rw [e];exact fun _ => pos)
  exact nf (by rw [← e,a,map_zero])

theorem pole_basis (p : Pt) (n : ℕ) :
    Nonempty (Module.Basis (realized p n) ℂ (poleSpace p n)) := by
  classical
  choose b hb using realized_exists p n
  have li : LinearIndependent ℂ b := by
    apply LinearIndependent.of_comp (poleSpace p n).subtype
    apply independent_by_order (C := C) _ (fun i => (hb i).nz)
    intro S h
    obtain ⟨i,m,l⟩ := Finset.exists_max_image S (fun j => j.val) h
    refine ⟨p,i,m,?_⟩
    intro j mj ne
    rw [(hb i).ord,(hb j).ord]
    have := l j mj
    have k : j.val ≠ i.val := fun e => ne (Subtype.ext e)
    omega
  let W := Submodule.span ℂ (Set.range b)
  have all (k : ℕ) (f : poleSpace p n) (eq : poles f.val p = k) : f ∈ W := by
    induction k using Nat.strong_induction_on generalizing f with
    | h k ih =>
      by_cases z : f.val = 0
      · rw [show f = 0 from Subtype.ext z];exact W.zero_mem
      have hf := f.property.1
      have le := f.property.2 z
      have v := nonpositive_away p f.val z hf
      unfold poles at eq
      have ord : (valAt p).o f.val = -(k:ℤ) := by omega
      have g : k ∈ realized p n := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),fun t => t ⟨f.val,z,ord,hf⟩⟩
      let i : realized p n := ⟨k,g⟩
      have s : Sole p k (b i).val := hb i
      obtain ⟨c,t⟩ := cancel_lead p s.nz (f := f.val) (fun _ => by rw [s.ord,ord])
      rw [s.ord] at t
      let r := f-c • b i
      have mr : r ∈ W := by
        by_cases a : r.val = 0
        · rw [show r = 0 from Subtype.ext a];exact W.zero_mem
        have e : -(k:ℤ)+1 ≤ (valAt p).o r.val := t a
        have u := nonpositive_away p _ a r.property.1
        exact ih (poles r.val p) (by unfold poles;omega) r rfl
      have w : b i ∈ W := Submodule.subset_span ⟨i,rfl⟩
      simpa [r] using W.add_mem mr (W.smul_mem c w)
  exact ⟨Module.Basis.mk li (fun f _ => all _ f rfl)⟩

end Geometry017.Direct
end
end

/-! ### DoubleBound017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem double_iff_dimension (p : Pt) :
    (∃ x : K, Sole p 2 x) ↔ 2 ≤ Module.finrank ℂ (poleSpace p 2) := by
  classical
  obtain ⟨b⟩ := pole_basis p 2
  rw [Module.finrank_eq_card_basis b,Fintype.card_coe]
  constructor
  · rintro ⟨x,h⟩
    have z : Sole p 0 (1:K) := ⟨one_ne_zero,by simp [LocalOrder.one],
      fun q _ _ => (valAt q).one.ge⟩
    have m : 0 ∈ realized p 2 := Finset.mem_filter.mpr
      ⟨by simp,fun g => g ⟨_,z⟩⟩
    have n : 2 ∈ realized p 2 := Finset.mem_filter.mpr
      ⟨by simp,fun g => g ⟨_,h⟩⟩
    have sub : ({0,2} : Finset ℕ) ⊆ realized p 2 :=
      Finset.insert_subset m (Finset.singleton_subset_iff.mpr n)
    simpa using Finset.card_le_card sub
  intro h
  by_contra no
  have sub : realized p 2 ⊆ ({0} : Finset ℕ) := by
    intro i hi
    obtain ⟨f,k⟩ := realized_exists p 2 ⟨i,hi⟩
    have e : Sole p i f.val := k
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Finset.mem_singleton]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rfl
    · exact (no ⟨_,e.pow 2⟩).elim
    exact (no ⟨_,e⟩).elim
  have a := Finset.card_le_card sub
  rw [Finset.card_singleton] at a
  omega

theorem gap_iff_dimension (g : genus C ≤ 1) (p : Pt) :
    gapRank p ≤ 1 ↔ 2 ≤ Module.finrank ℂ (poleSpace p 2) :=
  (gap_iff_double g p).trans (double_iff_dimension p)

def DoublePoleGoal : Prop :=
  ∀ (X : Model) [IsIntegral X.left] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom],
    genus X ≤ 1 → ∃ p : ClosedPt X, 2 ≤ Module.finrank ℂ (poleSpace p 2)

theorem double_goal_iff_gap : DoublePoleGoal ↔ GapGoal := by
  constructor
  · intro h X i pr sm g
    obtain ⟨p,k⟩ := h X g
    exact ⟨p,(gap_iff_dimension g p).mpr k⟩
  intro h X i pr sm g
  obtain ⟨p,k⟩ := h X g
  exact ⟨p,(gap_iff_dimension g p).mp k⟩

end Geometry017.Direct
end
end
