import BuildPlane
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

/-- An additive discrete order, extended arbitrarily at zero. -/
structure LocalOrder (K : Type) [Field K] where
  o : K → ℤ
  product : ∀ {f g}, f ≠ 0 → g ≠ 0 → o (f*g) = o f + o g
  triangle : ∀ {f g}, f ≠ 0 → g ≠ 0 → f-g ≠ 0 → min (o f) (o g) ≤ o (f-g)
  param : ∃ t, t ≠ 0 ∧ o t = 1

namespace LocalOrder
variable (L : LocalOrder K)
omit [Algebra ℂ K] in
lemma one : L.o 1 = 0 := by
  have h := L.product one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega
omit [Algebra ℂ K] in
lemma neg (f : K) : L.o (-f) = L.o f := by
  by_cases e : f = 0
  · simp [e]
  have k := L.product (neg_ne_zero.mpr e) (neg_ne_zero.mpr e)
  rw [neg_mul_neg,L.product e e] at k
  omega

def atLeast (f : K) (n : ℤ) := f ≠ 0 → n ≤ L.o f
lemma add {f g : K} {n : ℤ} (a : L.atLeast f n) (b : L.atLeast g n) :
    L.atLeast (f+g) n := by
  by_cases u : f = 0
  · simpa [u] using b
  by_cases v : g = 0
  · simpa [v] using a
  intro h
  have e := L.triangle u (neg_ne_zero.mpr v) (by simpa using h)
  rw [L.neg,sub_neg_eq_add] at e
  exact (le_min (a u) (b v)).trans e

omit [Algebra ℂ K] in
lemma mul {f g : K} {m n : ℤ} (a : L.atLeast f m) (b : L.atLeast g n) :
    L.atLeast (f*g) (m+n) := by
  intro h
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp h
  rw [L.product u v]
  exact add_le_add (a u) (b v)

lemma lose_one (pres : ∀ f, L.atLeast f 0 → L.atLeast (D f) 0)
    (n : ℕ) (f : K) (h : L.atLeast f n) : L.atLeast (D f) ((n:ℤ)-1) := by
  induction n generalizing f with
  | zero =>
    intro e
    have := pres f h e
    omega
  | succ n ih =>
    by_cases hf : f = 0
    · simp [hf,atLeast]
    obtain ⟨t,nt,ot⟩ := L.param
    let g := f/t
    have eg : t*g = f := mul_div_cancel₀ f nt
    have ng : g ≠ 0 := div_ne_zero hf nt
    have hg : L.atLeast g n := by
      intro _
      have k := L.product nt ng
      rw [eg,ot] at k
      have := h hf
      omega
    rw [← eg,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    apply L.add
    · have k := L.mul (show L.atLeast t 1 from fun _ => ot.ge) (ih g hg)
      convert k using 1
      omega
    · have k := L.mul hg (pres t (fun _ => by omega))
      convert k using 1
      omega
end LocalOrder
end Geometry017.Direct
