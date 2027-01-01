import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Trace.Basic
import DistanceCurves.Generic.PoleOrders

/-!
# Genus at most one gives a vector field

`vector_complete`: a smooth proper curve of genus at most one has a nonzero global vector field. The
Riemann-Roch theorem is not used. Let `x` have a single pole, at `p`, of order `m > 2`. Among the
functions whose only pole is at `p`, choose for each residue class modulo `m` one of smallest pole
order (`Apery`); they form a basis of the function field `K` over `ℂ(x)` (`Apery.basis_exists`). For the
dual basis `yᵢ` with respect to the trace, the differential `yᵢ dx` is regular away from `p`
(`dual_finite`), and also at `p` if the `i`-th pole order is larger than `m` (`dual_at_pole`,
`dual_global`). If no function had a single pole of order at most two at `p`, then `y₁ dx` and `y₂ dx`
would be two independent global differentials. So there is a function with a single pole of order two
(`double_everywhere`), and the previous modules give the vector field.
-/

set_option autoImplicit false

/-! ### ZOrder017 -/

section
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
end
end

/-! ### Apery017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

structure Apery (p : Pt) (m : ℕ) where
  b : Fin m → K
  w : Fin m → ℕ
  pole : ∀ i, Sole p (w i) (b i)
  rem : ∀ i, w i % m = i.val
  least : ∀ i n f, n % m = i.val → Sole p n f → w i ≤ n

theorem apery_exists (p : Pt) (m : ℕ) (hm : 0 < m) : Nonempty (Apery p m) := by
  classical
  obtain ⟨N,h⟩ := eventual_poles p
  have ex (i : Fin m) : ∃ n, n % m = i.val ∧ ∃ f : K, Sole p n f := by
    refine ⟨i.val + m*N,?_,h _ ?_⟩
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
    · exact le_trans (Nat.le_mul_of_pos_left _ hm) (Nat.le_add_left _ _)
  let w := fun i => Nat.find (ex i)
  choose b hb using fun i => (Nat.find_spec (ex i)).2
  exact ⟨⟨b,w,hb,fun i => (Nat.find_spec (ex i)).1,
    fun i n f r e => Nat.find_min' (ex i) ⟨r,f,e⟩⟩⟩

variable {p : ClosedPt C} {m : ℕ} {x : C.left.functionField}

theorem Apery.reduce (A : Apery p m) (sx : Sole p m x) (hm : 0 < m)
    (P : K → Prop) (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (scale : ∀ c : ℂ, ∀ f, P f → P (c • f))
    (shift : ∀ f, P f → P (x*f)) (base : ∀ i, P (A.b i))
    (f : K) (h : Away p f) : P f := by
  have pow (i : Fin m) (k : ℕ) : P (x^k*A.b i) := by
    induction k with
    | zero => simpa using base i
    | succ k ih => rw [pow_succ',mul_assoc];exact shift _ ih
  generalize e : poles f p = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases z : f = 0
    · rwa [z]
    have a := nonpositive_away p f z h
    unfold poles at e
    have o : (valAt p).o f = -(n:ℤ) := by omega
    let i : Fin m := ⟨n%m,Nat.mod_lt _ hm⟩
    have l := A.least i n f rfl ⟨z,o,h⟩
    let k := n/m - A.w i/m
    have eq : k*m+A.w i = n := by
      have j := Nat.mod_add_div (A.w i) m
      rw [A.rem i] at j
      change n % m + m * (A.w i / m) = A.w i at j
      unfold k
      rw [Nat.sub_mul,mul_comm (n/m),mul_comm (A.w i/m)]
      have u := Nat.mod_add_div n m
      omega
    let y := x^k * A.b i
    have sy : Sole p n y := by simpa only [eq] using (sx.pow k).mul (A.pole i)
    obtain ⟨c,t⟩ := cancel_lead p sy.nz (f := f) (fun _ => by rw [sy.ord,o])
    rw [sy.ord] at t
    have r := h.subscale sy.away c
    have pf : P (f-c • y) := by
      by_cases u : f-c • y = 0
      · rwa [u]
      have v := nonpositive_away p _ u r
      have b := t u
      exact ih (poles (f-c • y) p) (by unfold poles;omega) _ r rfl
    simpa using add _ _ pf (scale c y (pow i k))

abbrev baseField {F : Type} [Field F] [Algebra ℂ F] (x : F) :=
  IntermediateField.adjoin ℂ ({x} : Set F)

lemma base_mem {F : Type} [Field F] [Algebra ℂ F] (x : F) : x ∈ baseField x :=
  IntermediateField.subset_adjoin ℂ _ (by simp)

lemma base_order (sx : Sole p m x) (hm : 0 < m) (a : baseField x) (ha : a.val ≠ 0) :
    ∃ k : ℤ, (valAt p).o a.val = k * (m:ℤ) := by
  classical
  have sub : baseField x ≤ baseField x⁻¹ := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    simpa using (baseField y⁻¹).inv_mem (base_mem y⁻¹)
  have o : (valAt p).o x⁻¹ = (m:ℤ) := by rw [LocalOrder.invO _ sx.nz,sx.ord,neg_neg]
  have t (q : Pt) (e : q ∈ ({p} : Finset Pt)) : 0 < (valAt q).o x⁻¹ := by
    rw [Finset.mem_singleton.mp e,o];omega
  obtain ⟨k,h⟩ := rational_orders _ (Finset.singleton_nonempty p) (inv_ne_zero sx.nz) t ha
    (sub a.property)
  exact ⟨k,by rw [← o];exact h p (by simp)⟩

theorem Apery.distinct (A : Apery p m) (sx : Sole p m x) (hm : 0 < m)
    (i j : Fin m) (a b : baseField x) (ha : a.val ≠ 0) (hb : b.val ≠ 0)
    (e : (valAt p).o (a.val * A.b i) = (valAt p).o (b.val * A.b j)) : i = j := by
  obtain ⟨k,hk⟩ := base_order sx hm a ha
  obtain ⟨l,hl⟩ := base_order sx hm b hb
  rw [LocalOrder.product _ ha (A.pole i).nz,LocalOrder.product _ hb (A.pole j).nz,
    hk,hl,(A.pole i).ord,(A.pole j).ord] at e
  have d : (A.w i:ℤ) - A.w j = (k-l)*m := by rw [sub_mul];omega
  have v : (m:ℤ) ∣ (A.w i:ℤ) - A.w j := ⟨k-l,by rw [mul_comm];exact d⟩
  have r := Int.ModEq.symm (Int.modEq_iff_dvd.mpr v)
  change (A.w i:ℤ) % m = (A.w j:ℤ) % m at r
  have u : A.w i % m = A.w j % m := by exact_mod_cast r
  rw [A.rem,A.rem] at u
  exact Fin.ext u

theorem Apery.minimum (A : Apery p m) (sx : Sole p m x) (hm : 0 < m)
    (c : Fin m → baseField x) (i : Fin m) (ni : (c i).val ≠ 0) :
    (∑ j, (c j).val * A.b j) ≠ 0 ∧
      (valAt p).o (∑ j, (c j).val * A.b j) ≤ (valAt p).o ((c i).val * A.b i) := by
  classical
  let S := Finset.univ.filter (fun j => (c j).val ≠ 0)
  let v := fun j => (valAt p).o ((c j).val * A.b j)
  have mi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩
  obtain ⟨j,mj,u⟩ := Finset.exists_min_image S v ⟨i,mi⟩
  have nj := (Finset.mem_filter.mp mj).2
  have win := ord_winner p (fun k => (c k).val * A.b k) j (mul_ne_zero nj (A.pole j).nz)
    (fun k h ne => lt_of_le_of_ne (u k (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(mul_ne_zero_iff.mp h).1⟩))
        (fun e => ne (A.distinct sx hm k j _ _ (mul_ne_zero_iff.mp h).1 nj e.symm)))
  exact ⟨win.1,win.2.le.trans (u i mi)⟩

lemma clear_away (sx : Sole p m x) (hm : 0 < m) (f : K) :
    ∃ d : baseField x, d.val ≠ 0 ∧ Away p (d.val*f) := by
  classical
  suffices ∀ (s : Finset Pt) (z : K), (∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast z 0) →
      ∃ d : baseField x, d.val ≠ 0 ∧ Away p (d.val*z) from
    this (principalOnCurve C f).support f (fun _ _ h _ => by rw [outside_order h])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z h
    exact ⟨1,one_ne_zero,by simpa using (show Away p z from fun q ne => h q ne (by simp))⟩
  | @insert q s mq ih =>
    intro z h
    by_cases e : q = p
    · subst q
      exact ih z (fun r nr m => h r nr (by simp [nr,m]))
    obtain ⟨c,k⟩ := value_of_regular q (sx.away q e)
    let y := x-constants C c
    have sy : Sole p m y := pole_shift sx hm c
    let n := poles z q
    have my : y ∈ baseField x := (baseField x).sub_mem (base_mem x) ((baseField x).algebraMap_mem c)
    have t (r : Pt) (nr : r ≠ p) (mr : r ∉ s) : (valAt r).atLeast (z*y^n) 0 := by
      intro nf
      have a := (mul_ne_zero_iff.mp nf).1
      rw [LocalOrder.product _ a (pow_ne_zero n sy.nz),ord_power sy.nz]
      by_cases u : r = q
      · subst r
        have vz : 1 ≤ (valAt q).o y := k.modP sy.nz
        have l := mul_le_mul_of_nonneg_left vz (Int.natCast_nonneg n)
        unfold n poles at *
        omega
      exact add_nonneg (h r nr (by simp [u,mr]) a)
        (mul_nonneg (by positivity) (sy.away r nr sy.nz))
    obtain ⟨d,nd,u⟩ := ih _ t
    exact ⟨⟨d.val*y^n,(baseField x).mul_mem d.property (pow_mem my _)⟩,
      mul_ne_zero nd (pow_ne_zero n sy.nz),by
        change Away p (d.val*y^n*z)
        rwa [mul_assoc,mul_comm (y^n)]⟩

theorem Apery.basis_exists (A : Apery p m) (sx : Sole p m x) (hm : 0 < m) :
    ∃ B : Module.Basis (Fin m) (baseField x) K, ∀ i, B i = A.b i := by
  classical
  have li : LinearIndependent (baseField x) A.b := by
    rw [Fintype.linearIndependent_iff]
    intro c eq i
    by_contra n
    exact (A.minimum sx hm c i (fun h => n (Subtype.ext h))).1 eq
  let V := Submodule.span (baseField x) (Set.range A.b)
  have sp : ⊤ ≤ V := by
    intro f _
    obtain ⟨d,nd,h⟩ := clear_away sx hm f
    have k := A.reduce sx hm (fun g => g ∈ V) V.zero_mem (fun _ _ => V.add_mem)
      (fun c g u => V.smul_mem (⟨constants C c,(baseField x).algebraMap_mem c⟩ : baseField x) u)
      (fun g u => V.smul_mem (⟨x,base_mem x⟩ : baseField x) u)
      (fun i => Submodule.subset_span ⟨i,rfl⟩) _ h
    have hd : d ≠ 0 := fun e => nd (by rw [e];rfl)
    have u := V.smul_mem d⁻¹ (show d • f ∈ V from k)
    rwa [inv_smul_smul₀ hd] at u
  exact ⟨Module.Basis.mk li sp,fun i => Module.Basis.mk_apply _ _ i⟩

end Geometry017.Direct
end
end

/-! ### Trace017 -/

section
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

variable {p : ClosedPt C} {m : ℕ} {x : C.left.functionField}

lemma apery_coord (A : Apery p m) (sx : Sole p m x) (hm : 0 < m)
    (B : Module.Basis (Fin m) (baseField x) K) (hB : ∀ i, B i = A.b i)
    (i : Fin m) (f : K) (h : Away p f) : Away p ((B.coord i f).val) := by
  have sc (a : baseField x) (ha : Away p a.val) (u : K)
      (hu : Away p (B.coord i u).val) : Away p (B.coord i (a • u)).val := by
    rw [map_smul,smul_eq_mul]
    intro q ne
    change (valAt q).atLeast (a.val * _) 0
    simpa using (valAt q).mul (ha q ne) (hu q ne)
  have scalar (c : ℂ) : Away p (constants C c) := fun q _ => (value_scalar q c).reg
  refine A.reduce sx hm (fun u => Away p (B.coord i u).val) ?_ ?_ ?_ ?_ ?_ f h
  · rw [map_zero]
    exact fun _ _ n => (n rfl).elim
  · intro u v hu hv
    rw [map_add]
    exact fun q ne => (valAt q).add (hu q ne) (hv q ne)
  · exact fun c => sc ⟨constants C c,(baseField x).algebraMap_mem c⟩ (scalar c)
  · exact sc ⟨x,base_mem x⟩ sx.away
  · intro j
    rw [← hB,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    split
    · have u := scalar 1
      rw [map_one] at u
      exact u
    · exact fun _ _ n => (n rfl).elim

theorem dual_at_pole (A : Apery p m) (sx : Sole p m x) (hm : 0 < m)
    (B : Module.Basis (Fin m) (baseField x) K) (hB : ∀ i, B i = A.b i)
    (i : Fin m) :
    ∃ y : K, y ≠ 0 ∧ (A.w i : ℤ) ≤ (valAt p).o y ∧
      ∀ f : K, Algebra.trace (baseField x) K (y*f) = B.repr f i := by
  let : Module.Finite (baseField x) K := Module.Finite.of_basis B
  let T := (Algebra.traceForm (baseField x) K).toDual
    (traceForm_nondegenerate (baseField x) K)
  obtain ⟨y,hy⟩ := T.surjective (B.coord i)
  have h (f : K) : Algebra.trace (baseField x) K (y*f) = B.repr f i :=
    DFunLike.congr_fun hy f
  have ny : y ≠ 0 := by
    intro e
    have l := h (B i)
    simp [e] at l
  refine ⟨y,ny,?_,h⟩
  have k := h y⁻¹
  rw [mul_inv_cancel₀ ny] at k
  have tr := Algebra.trace_algebraMap (R := baseField x) (S := K) 1
  rw [map_one,Module.finrank_eq_card_basis B,Fintype.card_fin,nsmul_one] at tr
  have e : (B.repr y⁻¹ i).val = constants C (m:ℂ) := by
    rw [← k,tr,map_natCast]
    exact map_natCast (algebraMap (baseField x) K) m
  have nm : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have nz := (map_ne_zero_iff _ (constants C).injective).mpr nm
  have u := (A.minimum sx hm (B.repr y⁻¹) i (by rw [e];exact nz)).2
  have sum : ∑ j, (B.repr y⁻¹ j).val * A.b j = y⁻¹ := by
    simp_rw [← hB]
    exact B.sum_repr _
  rw [sum,LocalOrder.invO _ ny,e,LocalOrder.product _ nz (A.pole i).nz,
    (A.pole i).ord,show (valAt p).o (constants C (m:ℂ)) = 0 from scalar_value p _ nm] at u
  omega

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

structure FibreData (x : K) (m : ℕ) where
  S : Finset Pt
  w : Pt → ℕ
  pos : ∀ q ∈ S, 0 < w q
  size : Fintype.card (Slots S w) = m
  orders : ∀ a : baseField x, a.val ≠ 0 → ∃ k : ℤ, ∀ q ∈ S,
    (valAt q).o a.val = k * w q

variable {p : ClosedPt C} {m : ℕ} {x : C.left.functionField}

lemma fibre_data (sx : Sole p m x) (hm : 0 < m) (c : ℂ)
    (q : Pt) (hq : Value q x c) :
    ∃ F : FibreData x m, q ∈ F.S ∧ ∀ r : Pt,
      (r ∈ F.S ↔ 0 < (valAt r).o (x-constants C c)) ∧
      (r ∈ F.S → (valAt r).o (x-constants C c) = (F.w r:ℤ)) := by
  classical
  let f := x-constants C c
  have sf : Sole p m f := pole_shift sx hm c
  have nf := sf.nz
  let T := (principalOnCurve C f).support
  let S := T.filter (fun r => 0 < (valAt r).o f)
  let w := zeros f
  have mem (r : Pt) : r ∈ S ↔ 0 < (valAt r).o f := by
    refine ⟨fun u => (Finset.mem_filter.mp u).2,fun u => Finset.mem_filter.mpr ⟨?_,u⟩⟩
    exact Finsupp.mem_support_iff.mpr u.ne'
  have mq := (mem q).mpr (hq.modP nf)
  have wf (r) (h : r ∈ S) : (valAt r).o f = (w r:ℤ) :=
    (Int.toNat_of_nonneg ((mem r).mp h).le).symm
  have pos (r) (h : r ∈ S) := (mem r).mp h
  have sub : baseField x ≤ baseField f := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy,show x = f+constants C c from (sub_add_cancel _ _).symm]
    exact (baseField f).add_mem (base_mem f) ((baseField f).algebraMap_mem c)
  have size : Fintype.card (Slots S w) = m := by
    have e : Fintype.card (Slots S w) = ∑ r ∈ T, w r := by
      simp only [Slots,Fintype.card_sigma,Fintype.card_fin]
      rw [show ∑ i : S, w i.val = ∑ r ∈ S, w r from Finset.sum_attach S w]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ u
      have z := mt (mem r).mpr u
      unfold w zeros
      omega
    have eq : ∑ r ∈ T, w r = ∑ r ∈ T, poles f r := by
      have d := principal_degree C f nf
      have j (r : Pt) : principalOnCurve C f r = (w r:ℤ) - poles f r := by
        change (valAt r).o f = _
        unfold w zeros poles
        omega
      simp_rw [j] at d
      rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,sub_eq_zero] at d
      exact_mod_cast d
    rw [e,eq,Finset.sum_eq_single p]
    · unfold poles
      rw [sf.ord];omega
    · intro r _ ne
      have v := sf.away r ne nf
      unfold poles
      omega
    · intro h
      have v := outside_order h
      rw [sf.ord] at v
      omega
  refine ⟨⟨S,w,fun r h => by have v := pos r h;rw [wf r h] at v;omega,size,?_⟩,
    mq,fun r => ⟨mem r,wf r⟩⟩
  intro a ha
  obtain ⟨k,hk⟩ := rational_orders S ⟨q,mq⟩ nf pos ha (sub a.property)
  exact ⟨k,fun r h => by rw [hk r h,wf r h]⟩

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {m : ℕ} {x : C.left.functionField}

lemma fin_heq {a b : ℕ} (hab : a = b) (i : Fin a) (j : Fin b) (h : i.val = j.val) : HEq i j := by
  subst b
  exact heq_of_eq (Fin.ext h)

abbrev FibreData.I (F : FibreData x m) := Slots F.S F.w

theorem fibre_min (F : FibreData x m) (b : F.I → K) (nb : ∀ i, b i ≠ 0)
    (own : ∀ i, (valAt i.1.val).o (b i) = (i.2.val:ℤ))
    (other : ∀ i q, q ∈ F.S → q ≠ i.1.val → (F.w q:ℤ) ≤ (valAt q).o (b i))
    (a : F.I → baseField x) (l : F.I) (nl : (a l).val ≠ 0) :
    let f := ∑ j, (a j).val * b j
    f ≠ 0 ∧ ((∀ r ∈ F.S, (valAt r).atLeast f 0) →
      (valAt l.1.val).atLeast f (l.2.val+1) →
      ∀ r ∈ F.S, (valAt r).atLeast (a l).val 1) := by
  classical
  intro f
  have ex (i : F.I) : ∃ k : ℤ, (a i).val ≠ 0 →
      ∀ r ∈ F.S, (valAt r).o (a i).val = k * F.w r := by
    by_cases u : (a i).val = 0
    · exact ⟨0,fun n => (n u).elim⟩
    obtain ⟨k,h⟩ := F.orders _ u
    exact ⟨k,fun _ => h⟩
  choose k hk using ex
  let S := Finset.univ.filter (fun j => (a j).val ≠ 0)
  have ml : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nl⟩
  obtain ⟨d,md,low⟩ := Finset.exists_min_image S k ⟨l,ml⟩
  let T := S.filter (fun j => k j = k d ∧ (k l = k d → j.1 = l.1))
  have nt : T.Nonempty := by
    by_cases u : k l = k d
    · exact ⟨l,Finset.mem_filter.mpr ⟨ml,u,fun _ => rfl⟩⟩
    exact ⟨d,Finset.mem_filter.mpr ⟨md,rfl,fun e => (u e).elim⟩⟩
  obtain ⟨i,mi,mn⟩ := Finset.exists_min_image T (fun j => j.2.val) nt
  obtain ⟨m1,eq,pr⟩ := Finset.mem_filter.mp mi
  have ni := (Finset.mem_filter.mp m1).2
  let p := i.1.val
  have hp : p ∈ F.S := i.1.property
  have ij : (i.2.val:ℤ) < F.w p := Int.ofNat_lt.mpr i.2.isLt
  let u := fun j => (a j).val * b j
  have oi : (valAt p).o (u i) = k d * F.w p + i.2.val := by
    unfold u
    rw [LocalOrder.product _ ni (nb i),hk i ni p hp,eq,
      show (valAt p).o (b i) = _ from own i]
  have win : f ≠ 0 ∧ (valAt p).o f = (valAt p).o (u i) := by
    refine ord_winner p u i (mul_ne_zero ni (nb i)) ?_
    intro j nj ne
    have n := (mul_ne_zero_iff.mp nj).1
    have mj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩
    have le := low j mj
    have mul := mul_le_mul_of_nonneg_right le (Int.natCast_nonneg (F.w p))
    rw [oi,show u j = (a j).val * b j from rfl,LocalOrder.product _ n (nb j),hk j n p hp]
    by_cases pp : p = j.1.val
    · rw [show (valAt p).o (b j) = (j.2.val:ℤ) from pp.symm ▸ own j]
      rcases le.eq_or_lt with same|lt
      · have e : j.1 = i.1 := Subtype.ext pp.symm
        have h := mn j (Finset.mem_filter.mpr ⟨mj,same.symm,fun t => e.trans (pr t)⟩)
        have nn : i.2.val ≠ j.2.val := by
          intro r
          apply ne
          apply Sigma.ext e
          exact fin_heq (by rw [e]) j.2 i.2 r.symm
        omega
      have v := mul_le_mul_of_nonneg_right (show k d + 1 ≤ k j by omega) (Int.natCast_nonneg (F.w p))
      rw [add_mul,one_mul] at v
      omega
    have v := other j p hp pp
    omega
  refine ⟨win.1,?_⟩
  intro reg more r mr _
  have h := reg p hp win.1
  rw [win.2,oi] at h
  have kd : 0 ≤ k d := by
    by_contra! a
    have v := mul_le_mul_of_nonneg_right (show k d ≤ -1 by omega) (Int.natCast_nonneg (F.w p))
    rw [neg_one_mul] at v
    omega
  have kl : 0 < k l := by
    have le := low l ml
    by_contra! a
    have t : k l = k d := by omega
    have v := mn l (Finset.mem_filter.mpr ⟨ml,t,fun _ => rfl⟩)
    have more' := more win.1
    rw [show (valAt l.1.val).o f = (valAt p).o f from congrArg (fun z : F.S => (valAt z.val).o f) (pr t).symm,win.2,oi,show k d = 0 by omega,zero_mul] at more'
    omega
  rw [hk l nl r mr]
  exact Int.mul_pos kl (Int.ofNat_lt.mpr (F.pos r mr))

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {m : ℕ} {x : C.left.functionField}

theorem fibre_trace (F : FibreData x m) (B : Module.Basis (Fin m) (baseField x) K)
    (g : K) (c : F.S → ℂ) (hg : ∀ r : F.S, Value r.val g (c r)) (q : F.S) :
    Value q.val (Algebra.trace (baseField x) K g).val (∑ i : F.I, c i.1) := by
  classical
  choose b nb own other using fun i : F.I =>
    jet_basis F.S F.w i.1.val i.1.property i.2.val
  have li : LinearIndependent (baseField x) b := by
    rw [Fintype.linearIndependent_iff]
    intro a e i
    by_contra ne
    exact (fibre_min F b nb own other a i (fun u => ne (Subtype.ext u))).1 e
  let : Nonempty F.I := ⟨⟨q,⟨0,F.pos _ q.property⟩⟩⟩
  have card : Fintype.card F.I = Module.finrank (baseField x) K := by
    rw [Module.finrank_eq_card_basis B,Fintype.card_fin];exact F.size
  let D := basisOfLinearIndependentOfCardEqFinrank li card
  have hD : ∀ i, D i = b i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li card)
  have diag (i : F.I) :
      Value q.val (D.repr (g * D i) i).val (c i.1) := by
    let d : baseField x := ⟨constants C (c i.1),(baseField x).algebraMap_mem _⟩
    let z := (g-d.val)*b i
    have reg (r : Pt) (mr : r ∈ F.S) : (valAt r).atLeast z 0 := by
      refine (valAt r).mul (((hg ⟨r,mr⟩).sub (value_scalar r (c i.1))).reg)
        (show (valAt r).atLeast (b i) 0 from ?_)
      intro _
      by_cases e : r = i.1.val
      · subst r;rw [own i];omega
      exact (Int.natCast_nonneg _).trans (other i r mr e)
    have hi : (valAt i.1.val).atLeast z (i.2.val+1) := by
      rw [add_comm]
      exact (valAt i.1.val).mul (hg i.1).modP (fun _ => (own i).ge)
    have hz : (valAt q.val).atLeast (D.repr z i).val 1 := by
      intro n
      have h := (fibre_min F b nb own other (D.repr z) i n).2
      have e : ∑ j, (D.repr z j).val * b j = z := by
        simp_rw [← hD];exact D.sum_repr _
      rw [e] at h
      exact h reg hi _ q.property n
    have e : D.repr z i = D.repr (g*D i) i - d := by
      change D.repr ((g-d.val)*b i) i = _
      rw [← hD,sub_mul,show d.val * D i = d • D i from rfl]
      simp
    rw [e] at hz
    have v := (value_zero hz).add (value_scalar q.val (c i.1))
    change Value _ ((_ - constants C (c i.1)) + _) _ at v
    simpa using v
  have tsum (s : Finset F.I) :
      Value q.val (∑ i ∈ s, D.repr (g * D i) i).val (∑ i ∈ s, c i.1) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact value_zero (fun n => (n rfl).elim)
    | @insert i s ni ih =>
      rw [Finset.sum_insert ni,Finset.sum_insert ni]
      exact (diag i).add ih
  rw [Algebra.trace_eq_matrix_trace D]
  simp only [Matrix.trace,Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
  exact tsum _

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {m : ℕ} {x : C.left.functionField}

lemma clear_preserving (sx : Sole p m x) (hm : 0 < m) (r₀ : Pt) (c₀ : ℂ)
    (v : Value r₀ x c₀) (f : K) (reg : ∀ q, Value q x c₀ → (valAt q).atLeast f 0) :
    ∃ d : baseField x, d.val ≠ 0 ∧ (valAt r₀).o d.val = 0 ∧ Away p (d.val*f) := by
  classical
  suffices ∀ (s : Finset Pt), (∀ q ∈ s, ¬ Value q x c₀) → ∀ (z : K), (∀ q : Pt, q ≠ p → q ∉ s → (valAt q).atLeast z 0) →
      ∃ d : baseField x, d.val ≠ 0 ∧ (valAt r₀).o d.val = 0 ∧ Away p (d.val*z) from
    this ((principalOnCurve C f).support.filter (fun q => ¬ Value q x c₀))
      (fun _ j => (Finset.mem_filter.mp j).2) f (by
        intro q _ h
        by_cases u : Value q x c₀
        · exact reg q u
        exact fun _ => by rw [outside_order (f := f) (fun e => h (Finset.mem_filter.mpr ⟨e,u⟩))])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro avoid z h
    exact ⟨1,one_ne_zero,by simpa using scalar_value r₀ 1 one_ne_zero,by simpa using (show Away p z from fun q ne => h q ne (by simp))⟩
  | @insert q s mq ih =>
    intro avoid z h
    specialize ih (fun r mr => avoid r (Finset.mem_insert_of_mem mr))
    by_cases e : q = p
    · subst q
      exact ih z (fun r nr m => h r nr (by simp [nr,m]))
    obtain ⟨c,k⟩ := value_of_regular q (sx.away q e)
    let y := x-constants C c
    have sy : Sole p m y := pole_shift sx hm c
    have ne : c₀ ≠ c := fun e => avoid q (Finset.mem_insert_self _ _) (e.symm ▸ k)
    have oy : (valAt r₀).o y = 0 := ((v.sub (value_scalar r₀ c)).unit (sub_ne_zero.mpr ne)).2
    let n := poles z q
    have my : y ∈ baseField x := (baseField x).sub_mem (base_mem x) ((baseField x).algebraMap_mem c)
    have t (r : Pt) (nr : r ≠ p) (mr : r ∉ s) : (valAt r).atLeast (z*y^n) 0 := by
      intro nf
      have a := (mul_ne_zero_iff.mp nf).1
      rw [LocalOrder.product _ a (pow_ne_zero n sy.nz),ord_power sy.nz]
      by_cases u : r = q
      · subst r
        have vz : 1 ≤ (valAt q).o y := k.modP sy.nz
        have l := mul_le_mul_of_nonneg_left vz (Int.natCast_nonneg n)
        unfold n poles at *
        omega
      exact add_nonneg (h r nr (by simp [u,mr]) a)
        (mul_nonneg (by positivity) (sy.away r nr sy.nz))
    obtain ⟨d,nd,od,u⟩ := ih _ t
    exact ⟨⟨d.val*y^n,(baseField x).mul_mem d.property (pow_mem my _)⟩,
      mul_ne_zero nd (pow_ne_zero n sy.nz),by
        change (valAt r₀).o (d.val*y^n) = 0
        rw [LocalOrder.product _ nd (pow_ne_zero _ sy.nz),ord_power sy.nz,oy,od,mul_zero,zero_add],by
        change Away p (d.val*y^n*z)
        rwa [mul_assoc,mul_comm (y^n)]⟩

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {m : ℕ} {x : C.left.functionField}

lemma trace_test (F : FibreData x m) (B : Module.Basis (Fin m) (baseField x) K)
    (q : Pt) (mq : q ∈ F.S) (u : K) (nu : u ≠ 0) (ou : (valAt q).o u ≤ 0) :
    ∃ z : K, (∀ r ∈ F.S, (valAt r).atLeast z 0) ∧
      ¬ (valAt q).atLeast (Algebra.trace (baseField x) K (u*z)).val 1 := by
  classical
  let w := fun r : Pt => ((valAt r).o u).toNat + 1
  obtain ⟨g,ng,og,other⟩ := jet_basis F.S w q mq 0
  simp only [Nat.cast_zero] at og
  refine ⟨u⁻¹*g,?_,?_⟩
  · intro r mr _
    rw [LocalOrder.product _ (inv_ne_zero nu) ng,LocalOrder.invO _ nu]
    by_cases e : r = q
    · subst r;omega
    have v := other r mr e
    unfold w at v
    omega
  rw [← mul_assoc,mul_inv_cancel₀ nu,one_mul]
  obtain ⟨a,ha⟩ := value_of_regular q (x := g) (fun _ => og.ge)
  have na : a ≠ 0 := by
    intro e
    subst a
    have h := ha.modP
    rw [map_zero,sub_zero] at h
    have := h ng
    omega
  let Q : F.S := ⟨q,mq⟩
  let c := fun r : F.S => if r = Q then a else 0
  have hg (r : F.S) : Value r.val g (c r) := by
    unfold c
    split
    · rename_i e;subst r;exact ha
    · rename_i e
      apply value_zero
      intro _
      have v := other _ r.property (fun t => e (Subtype.ext t))
      unfold w at v
      omega
  have v := fibre_trace F B g c hg Q
  have count : (∑ i : F.I, c i.1) = (F.w q:ℂ)*a := by
    unfold FibreData.I Slots
    rw [Fintype.sum_sigma]
    simp [c, Q]
  rw [count] at v
  intro h
  exact (mul_ne_zero (show (F.w q:ℂ) ≠ 0 by exact_mod_cast (F.pos q mq).ne') na)
    (v.unique (value_zero h))

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {m : ℕ} {x y : C.left.functionField}

theorem dual_finite (sx : Sole p m x) (hm : 0 < m)
    (B : Module.Basis (Fin m) (baseField x) K) (ny : y ≠ 0)
    (h : ∀ f, Away p f → Away p (Algebra.trace (baseField x) K (y*f)).val)
    (q : Pt) (ne : q ≠ p) (c : ℂ) (v : Value q x c) :
    1 ≤ (valAt q).o y + (valAt q).o (x-constants C c) := by
  classical
  let t : baseField x := ⟨x-constants C c,
    (baseField x).sub_mem (base_mem x) ((baseField x).algebraMap_mem _)⟩
  have nt : t.val ≠ 0 := (pole_shift sx hm c).nz
  obtain ⟨F,mq,k⟩ := fibre_data sx hm c q v
  by_contra! e
  have bad : (valAt q).o (y*t.val) ≤ 0 := by
    rw [LocalOrder.product _ ny nt]
    exact Int.le_of_lt_add_one e
  obtain ⟨z,hz,u⟩ := trace_test F B q mq _ (mul_ne_zero ny nt) bad
  obtain ⟨d,nd,od,reg⟩ := clear_preserving sx hm q c v z
    (fun r w => hz r ((k r).1.mpr (w.modP nt)))
  let T := Algebra.trace (baseField x) K
  have tr : (valAt q).atLeast (T (y*z)).val 0 := by
    have j : (valAt q).atLeast (T (y*(d.val*z))).val 0 := h _ reg q ne
    rw [show y*(d.val*z) = d • (y*z) from mul_left_comm _ _ _,map_smul,smul_eq_mul] at j
    intro n
    have a : 0 ≤ (valAt q).o (d.val*(T (y*z)).val) := j (mul_ne_zero nd n)
    rwa [LocalOrder.product _ nd n,od,zero_add] at a
  apply u
  rw [show y*t.val*z = t • (y*z) from by change _ = t.val*(y*z);ring,map_smul,smul_eq_mul]
  exact (valAt q).mul v.modP tr

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C
variable {p : ClosedPt C} {m : ℕ} {x y : C.left.functionField}

theorem dual_global (A : Apery p m) (sx : Sole p m x) (hm : 0 < m)
    (B : Module.Basis (Fin m) (baseField x) K) (hB : ∀ i, B i = A.b i)
    (i : Fin m) (hi : m < A.w i) :
    ∃ y : K, y ≠ 0 ∧ (∀ q, RegDiff C q (y • KaehlerDifferential.D ℂ K x)) ∧
      ∀ f : K, Algebra.trace (baseField x) K (y*f) = B.repr f i := by
  obtain ⟨z,nz,oz,hz⟩ := dual_at_pole A sx hm B hB i
  refine ⟨z,nz,?_,hz⟩
  intro q
  obtain ⟨t,nt,ot⟩ := (valAt q).param
  obtain ⟨D,dt,reg⟩ := parameter_derivation q nt ot
  rw [reg_iff_derivative q nt ot D dt,D.liftKaehlerDifferential.map_smul,
    D.liftKaehlerDifferential_comp_D,smul_eq_mul,actual_mem (smooth_dvr C)]
  intro n
  have nd := (mul_ne_zero_iff.mp n).2
  change 0 ≤ (valAt q).o (z * D x)
  rw [LocalOrder.product _ nz nd]
  by_cases e : q = p
  · subst q
    have o : (valAt p).o x⁻¹ = (m:ℤ) := by rw [LocalOrder.invO _ sx.nz,sx.ord,neg_neg]
    have h := (regular_iff p D _ (inv_ne_zero sx.nz) (by omega : 0 < (valAt p).o x⁻¹)).mp reg
    rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul] at h
    have u := h (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero sx.nz)) nd))
    rw [LocalOrder.neg,LocalOrder.product _ (pow_ne_zero 2 (inv_ne_zero sx.nz)) nd,
      ord_power (inv_ne_zero sx.nz)] at u
    omega
  obtain ⟨c,v⟩ := value_of_regular q (sx.away q e)
  have h := dual_finite sx hm B nz (fun f hf => by
    rw [hz];exact apery_coord A sx hm B hB i f hf) q e c v
  have u := (pole_shift sx hm c).nz
  have d := (regular_iff q D _ u (v.modP u)).mp reg
  rw [map_sub,show D (constants C c) = 0 from D.map_algebraMap c,sub_zero] at d
  have := d nd
  omega

end Geometry017.Direct

end
noncomputable section
namespace Geometry017.Direct
open AlgebraicGeometry CategoryTheory
attribute [local instance] scalarField zeroChar
variable {C : Model} [IsIntegral C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
local notation "K" => C.left.functionField
local notation "Pt" => ClosedPt C

theorem double_everywhere (g : genus C ≤ 1) (p : Pt) : ∃ x : K, Sole p 2 x := by
  classical
  obtain ⟨N,h⟩ := eventual_poles p
  let m := N+3
  have big : 2 < m := by unfold m;omega
  have hm : 0 < m := by omega
  obtain ⟨x,sx⟩ := h m (by omega)
  obtain ⟨A⟩ := apery_exists p m hm
  obtain ⟨B,hB⟩ := A.basis_exists sx hm
  by_contra no
  let i : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨2,big⟩
  have large (l : Fin m) (a : l.val = 1 ∨ l.val = 2) : m < A.w l := by
    have e := A.rem l
    by_contra! le
    rcases le.eq_or_lt with eq|lt
    · rw [eq,Nat.mod_self] at e;omega
    rw [Nat.mod_eq_of_lt lt] at e
    have u := A.pole l
    rw [e] at u
    apply no
    rcases a with t|t
    · rw [t] at u;exact ⟨_,u.pow 2⟩
    rw [t] at u;exact ⟨_,u⟩
  obtain ⟨y,ny,ry,ty⟩ := dual_global A sx hm B hB i (large i (.inl rfl))
  obtain ⟨z,nz,rz,tz⟩ := dual_global A sx hm B hB j (large j (.inr rfl))
  have dx : KaehlerDifferential.D ℂ K x ≠ 0 := by
    obtain ⟨D,nd⟩ := derivation_exists C
    have o : 0 < (valAt p).o x⁻¹ := by rw [LocalOrder.invO _ sx.nz,sx.ord];omega
    have ne := positive_derivative p D nd (inv_ne_zero sx.nz) o
    intro e
    have v := D.liftKaehlerDifferential_comp_D x
    rw [e,map_zero] at v
    exact ne (by rw [Derivation.leibniz_inv,← v,smul_zero])
  obtain ⟨c,e⟩ := only_scalar_multiple C g (smul_ne_zero ny dx) ry (z/y)
    (fun q => by rw [smul_smul,div_mul_cancel₀ _ ny];exact rz q)
  let d : baseField x := ⟨constants C c,(baseField x).algebraMap_mem c⟩
  have eq : z * B j = d • (y * B j) := by
    change _ = constants C c * (y * B j)
    rw [e,← mul_assoc,div_mul_cancel₀ _ ny]
  have v := tz (B j)
  rw [eq,map_smul,ty] at v
  have ij : i ≠ j := fun t => by have := congrArg Fin.val t;change 1 = (2:ℕ) at this;omega
  simp [ij] at v

theorem double_complete : DoublePoleGoal := by
  intro X i pr sm g
  have := noeth_of_proper X
  obtain ⟨x,_,h⟩ := (isClosed_univ : IsClosed (Set.univ : Set X.left)).exists_closed_singleton
    Set.univ_nonempty
  exact ⟨⟨x,h⟩,(double_iff_dimension _).mp (double_everywhere g _)⟩

theorem vector_complete : VectorGoal := vector_gap (double_goal_iff_gap.mp double_complete)

theorem signed_complete (m : ℕ) (a : Fin m → ℝ)
    (hm : 8 ≤ m) (ha : Function.Injective a)
    (C : Model) [IsIntegral C.left] (r : Fin m → C.left.functionField)
    (model : PresentsCurve C r)
    (lift : ∃ x q : C.left.functionField, ∀ i, r i ^ 2 = (x - constants C (a i))^2 + q)
    (g : genus C ≤ 1) : Signed (fun i => constants C (a i)) r := by
  exact signed_of_vector vector_complete m a hm ha C r model lift g

end Geometry017.Direct
end
end
