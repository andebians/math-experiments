import Orders
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

structure Series (R : Orders D) (S : Finset K) where
  t : R.Pt → K
  nt : ∀ p, t p ≠ 0
  s : Finset R.Pt
  d : ℕ
  pos : 0 < d
  deg : ∑ p ∈ s, R.ord (t p) p = (d:ℤ)
  outside : ∀ p ∉ s, R.ord (t p) p = 0
  n : R.Pt → K → ℕ
  value : ∀ p f, f ∈ S → R.ord (t p*f) p = 2*(n p f:ℤ)
  base : ∀ p, ∃ f ∈ S, t p*f = 1
  total : ∀ f ∈ S, 2*(∑ p ∈ s, n p f) = d

namespace Orders
variable (R : Orders D)
lemma scaled_even {f : K} (hf : f ≠ 0) (sq : Scaled D f) (p : R.Pt) :
    ∃ z : ℤ, R.ord f p = 2*z := by
  obtain ⟨c,r,dc,nc,h⟩ := sq
  have nr : r ≠ 0 := fun e => mul_ne_zero nc hf (by rw [h,e]; simp)
  refine ⟨R.ord r p,?_⟩
  have k := R.mul nc hf p
  rw [h,R.ord_pow nr,R.const dc nc] at k
  push_cast at k
  omega

theorem build (S : Finset K) (one : (1:K) ∈ S)
    (nz : ∀ f ∈ S, f ≠ 0) (sq : ∀ f ∈ S, Scaled D f)
    (mov : ∃ f ∈ S, D f ≠ 0) : Nonempty (Series R S) := by
  classical
  choose u hu low using fun p : R.Pt =>
    Finset.exists_min_image S (fun f => R.ord f p) ⟨1,one⟩
  let t := fun p => (u p)⁻¹
  have nt (p) : t p ≠ 0 := inv_ne_zero (nz _ (hu p))
  have inv (p) : R.ord (t p) p + R.ord (u p) p = 0 := by
    rw [← R.mul (nt p) (nz _ (hu p))]
    simp [t,inv_mul_cancel₀ (nz _ (hu p)),R.const D.map_one_eq_zero one_ne_zero]
  have oneOrd (p) := R.const D.map_one_eq_zero one_ne_zero p
  have nn (p) : 0 ≤ R.ord (t p) p := by
    have := low p 1 one
    have := inv p
    have := oneOrd p
    omega
  let s := S.biUnion fun f => (R.ord f).support
  have sub (f) (hf : f ∈ S) : (R.ord f).support ⊆ s :=
    fun _ hp => Finset.mem_biUnion.mpr ⟨f,hf,hp⟩
  have out (p) (h : p ∉ s) : R.ord (t p) p = 0 := by
    have z : R.ord (u p) p = 0 := by
      by_contra e
      exact h (sub _ (hu p) (Finsupp.mem_support_iff.mpr e))
    have := inv p
    omega
  let d := (∑ p ∈ s, R.ord (t p) p).toNat
  have deg : ∑ p ∈ s, R.ord (t p) p = (d:ℤ) :=
    (Int.toNat_of_nonneg (Finset.sum_nonneg (fun p _ => nn p))).symm
  have pos : 0 < d := by
    obtain ⟨f,hf,df⟩ := mov
    obtain ⟨p,hp⟩ := R.pole f df
    have k := low p f hf
    have e := inv p
    have m : p ∈ s := sub f hf (Finsupp.mem_support_iff.mpr (ne_of_lt hp))
    have b := Finset.single_le_sum (f := fun q => R.ord (t q) q) (fun q _ => nn q) m
    omega
  let n := fun p f => (R.ord (t p*f) p).toNat / 2
  have val (p f) (h : f ∈ S) : R.ord (t p*f) p = 2*(n p f:ℤ) := by
    obtain ⟨z,hz⟩ := R.scaled_even (nz f h) (sq f h) p
    obtain ⟨w,hw⟩ := R.scaled_even (nz _ (hu p)) (sq _ (hu p)) p
    have := inv p
    have := low p f h
    unfold n
    rw [R.mul (nt p) (nz f h)]
    omega
  refine ⟨⟨t,nt,s,d,pos,deg,out,n,val,fun p =>
    ⟨u p,hu p,inv_mul_cancel₀ (nz _ (hu p))⟩,?_⟩⟩
  intro f hf
  have k : 2*(∑ p ∈ s, (n p f:ℤ)) = (d:ℤ) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ p ∈ s, (R.ord (t p) p + R.ord f p) :=
        Finset.sum_congr rfl (fun p _ => (val p f hf).symm.trans (R.mul (nt p) (nz f hf) p))
      _ = _ := by rw [Finset.sum_add_distrib,deg,R.degree_on (nz f hf) (sub f hf),add_zero]
  exact_mod_cast k
end Orders
end Geometry017.Direct
