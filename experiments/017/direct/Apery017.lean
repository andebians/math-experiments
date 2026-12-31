import ZOrder017
set_option autoImplicit false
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
