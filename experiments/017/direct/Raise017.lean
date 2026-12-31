import Chart017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct.LocalOrder
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}
variable (L : LocalOrder K)

lemma raise_bound
    (res : ∀ g, L.atLeast g 0 → ∃ c : ℂ, L.atLeast (g-algebraMap ℂ K c) 1)
    (cn : ∀ n : ℕ, n ≠ 0 → L.o (n:K) = 0)
    (f : K) (nf : f ≠ 0) (pos : 0 < L.o f) (k : ℤ)
    (df : L.atLeast (D f) (L.o f + k))
    (ih : ∀ g, L.atLeast g 0 → L.atLeast (D g) k) :
    ∀ g, L.atLeast g 0 → L.atLeast (D g) (k+1) := by
  obtain ⟨t,nt,ot⟩ := L.param
  obtain ⟨n,hn⟩ : ∃ n : ℕ, L.o f = (n:ℤ)+1 := ⟨(L.o f-1).toNat,by omega⟩
  let u := f/t^(n+1)
  have nu : u ≠ 0 := div_ne_zero nf (pow_ne_zero _ nt)
  have ou : L.o u = 0 := by
    rw [show u = f/t^(n+1) from rfl,L.divO nf (pow_ne_zero _ nt),L.parameter_pow nt ot]
    omega
  have identity : D t * (((n+1:ℕ):K)*u) = D f/t^n + -(t*D u) := by
    have e : t^(n+1)*u = f := mul_div_cancel₀ _ (pow_ne_zero _ nt)
    have y := congrArg D e
    rw [Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,
        nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ] at y
    apply mul_left_cancel₀ (pow_ne_zero n nt)
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero n nt)]
    linear_combination y
  have dt : L.atLeast (D t) (k+1) := by
    intro e
    have a : L.atLeast (D f/t^n) (k+1) := by
      intro nz
      have b : D f ≠ 0 := fun z => nz (by rw [z,zero_div])
      rw [L.divO b (pow_ne_zero n nt),L.parameter_pow nt ot]
      have := df b
      omega
    have b : L.atLeast (-(t*D u)) (k+1) := by
      intro nz
      rw [L.neg,add_comm]
      exact L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih u (fun _ => ou.ge)) (neg_ne_zero.mp nz)
    have c := L.add a b
    rw [← identity] at c
    have ne : ((n+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have z := c (mul_ne_zero e (mul_ne_zero ne nu))
    rw [L.product e (mul_ne_zero ne nu),L.product ne nu,cn _ (Nat.succ_ne_zero n),ou] at z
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
  rw [dg]
  apply L.add
  · simpa only [add_comm (1:ℤ)] using L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih b hb)
  · simpa only [zero_add] using L.mul hb dt
end Geometry017.Direct.LocalOrder
