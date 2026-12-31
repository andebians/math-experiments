import LocalOrder
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct.LocalOrder
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}
variable (L : LocalOrder K)

omit [Algebra ℂ K] [CharZero K] in
lemma divO {f g : K} (nf : f ≠ 0) (ng : g ≠ 0) : L.o (f/g) = L.o f - L.o g := by
  have e := L.product (div_ne_zero nf ng) ng
  rw [div_mul_cancel₀ f ng] at e
  omega

omit [Algebra ℂ K] [CharZero K] in
lemma invO {f : K} (nf : f ≠ 0) : L.o f⁻¹ = -L.o f := by
  simpa [L.one] using L.divO one_ne_zero nf

omit [Algebra ℂ K] [CharZero K] in
lemma parameter_pow {t : K} (nt : t ≠ 0) (ot : L.o t = 1) (n : ℕ) :
    L.o (t^n) = (n:ℤ) := by
  induction n with
  | zero => simp [L.one]
  | succ n ih => rw [pow_succ,L.product (pow_ne_zero n nt) nt,ot,ih]; omega

theorem no_positive (nz : D ≠ 0)
    (pres : ∀ g, L.atLeast g 0 → L.atLeast (D g) 0)
    (res : ∀ g, L.atLeast g 0 → ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1)
    (cn : ∀ n : ℕ, n ≠ 0 → L.o (n:K) = 0)
    (f : K) (nf : f ≠ 0) (df : D f = 0) (pos : 0 < L.o f) : False := by
  obtain ⟨t,nt,ot⟩ := L.param
  obtain ⟨n,hn⟩ : ∃ n : ℕ, L.o f = (n:ℤ)+1 := ⟨(L.o f-1).toNat,by omega⟩
  let u := f/t^(n+1)
  have nu : u ≠ 0 := div_ne_zero nf (pow_ne_zero _ nt)
  have ou : L.o u = 0 := by
    rw [show u = f/t^(n+1) from rfl,L.divO nf (pow_ne_zero _ nt),L.parameter_pow nt ot]
    omega
  have identity : D t * (((n+1:ℕ):K)*u) = -(t*D u) := by
    have e : t^(n+1)*u = f := mul_div_cancel₀ _ (pow_ne_zero _ nt)
    have d : D (t^(n+1)*u) = 0 := by rw [e,df]
    rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,
        nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ] at d
    apply mul_left_cancel₀ (pow_ne_zero n nt)
    linear_combination d
  have lift (k : ℕ) : ∀ g, L.atLeast g 0 → L.atLeast (D g) k := by
    induction k with
    | zero => simpa using pres
    | succ k ih =>
      have dt : L.atLeast (D t) ((k:ℤ)+1) := by
        intro e
        have a := L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih u (fun _ => ou.ge))
        have ne : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h := L.product e (mul_ne_zero ne nu)
        rw [identity,L.neg,L.product ne nu,cn _ (Nat.succ_ne_zero n),ou] at h
        have q : t*D u ≠ 0 := by
          intro z
          exact mul_ne_zero e (mul_ne_zero ne nu) (by rw [identity,z,neg_zero])
        have := a q
        omega
      intro g hg
      obtain ⟨c,hc⟩ := res g hg
      let b := (g-algebraMap ℂ K c)/t
      have hb : L.atLeast b 0 := by
        intro nb
        have e : g-algebraMap ℂ K c ≠ 0 := fun z => nb (by simp [b,z])
        rw [show b = (g-algebraMap ℂ K c)/t from rfl,L.divO e nt,ot]
        exact sub_nonneg.mpr (hc e)
      have dg : D g = t*D b + b*D t := by
        have eb : t*b = g-algebraMap ℂ K c := mul_div_cancel₀ _ nt
        have h := congrArg D eb
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,D.map_algebraMap,sub_zero] at h
        exact h.symm
      rw [dg,Nat.cast_succ]
      apply L.add
      · simpa only [add_comm (1:ℤ)] using L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih b hb)
      · simpa only [zero_add] using L.mul hb dt
  have van (g : K) (hg : L.atLeast g 0) : D g = 0 := by
    by_contra h
    have := lift ((L.o (D g)).toNat+1) g hg h
    omega
  apply nz
  apply Derivation.ext
  intro g
  change D g = 0
  by_cases h : L.atLeast g 0
  · exact van g h
  unfold atLeast at h
  push Not at h
  have v := van g⁻¹ (fun _ => by rw [L.invO h.1];omega)
  simpa [Derivation.leibniz_inv,h.1] using v
end Geometry017.Direct.LocalOrder
