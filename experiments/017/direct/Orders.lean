import General
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

/-- Divisor facts needed from a proper curve with a regular vector field.
Orders at zero are ignored. -/
structure Orders (D : Derivation ℂ K K) where
  Pt : Type
  ord : K → Pt →₀ ℤ
  mul : ∀ {f g}, f ≠ 0 → g ≠ 0 → ∀ p, ord (f*g) p = ord f p + ord g p
  sub : ∀ {f g}, f ≠ 0 → g ≠ 0 → f-g ≠ 0 → ∀ p, min (ord f p) (ord g p) ≤ ord (f-g) p
  neg : ∀ f p, ord (-f) p = ord f p
  const : ∀ {f}, D f = 0 → f ≠ 0 → ∀ p, ord f p = 0
  regular : ∀ {f}, f ≠ 0 → D f ≠ 0 → ∀ p, 0 ≤ ord f p →
    max 0 (ord f p - 1) ≤ ord (D f) p
  degree : ∀ f, f ≠ 0 → ∑ p ∈ (ord f).support, ord f p = 0
  pole : ∀ f, D f ≠ 0 → ∃ p, ord f p < 0

namespace Orders
variable (R : Orders D)
def place (p : R.Pt) : Place D where
  V f n := f ≠ 0 → (n:ℤ) ≤ R.ord f p
  mono := by intro f i j h l e; exact le_trans (by exact_mod_cast l) (h e)
  mul := by
    intro f g i j h k e
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp e
    rw [R.mul u v,Nat.cast_add]
    exact add_le_add (h u) (k v)
  sub := by
    intro f g i h k e
    by_cases u : f = 0
    · subst f
      rw [zero_sub,R.neg]
      exact k (by intro t; simp [t] at e)
    by_cases v : g = 0
    · subst g; rw [sub_zero]; exact h u
    exact (le_min (h u) (k v)).trans (R.sub u v e p)
  constant := by intro f h e; simp [R.const h e]
  diff := by
    intro f n h e
    have u : f ≠ 0 := by intro t; simp [t] at e
    have j := h u
    push_cast at j
    have k := R.regular u e p (by omega)
    omega

lemma ord_pow {f : K} (hf : f ≠ 0) (k : ℕ) (p : R.Pt) :
    R.ord (f^k) p = (k:ℤ)*R.ord f p := by
  induction k with
  | zero => simp [R.const (D.map_one_eq_zero) one_ne_zero]
  | succ k ih => rw [pow_succ,R.mul (pow_ne_zero _ hf) hf,ih]; push_cast; ring

lemma degree_on {f : K} (hf : f ≠ 0) {s : Finset R.Pt} (h : (R.ord f).support ⊆ s) :
    ∑ p ∈ s, R.ord f p = 0 := by
  rw [← Finset.sum_subset h (f := fun p => R.ord f p) (by
    intro p _ hp; simpa using hp)]
  exact R.degree f hf

lemma budget (t : R.Pt → K) (nt : ∀ p, t p ≠ 0) (s : Finset R.Pt)
    (outside : ∀ p ∉ s, R.ord (t p) p = 0)
    (d : ℕ) (deg : ∑ p ∈ s, R.ord (t p) p = (d:ℤ))
    (f : K) (k : ℕ) (n : R.Pt → ℕ) (hf : f ≠ 0)
    (h : ∀ p, (R.place p).V (t p ^ k*f) (n p)) :
    ∑ p ∈ s, n p ≤ k*d := by
  classical
  let u := s ∪ (R.ord f).support
  have sub : s ⊆ u := Finset.subset_union_left
  have a : ∑ p ∈ u, R.ord (t p) p = (d:ℤ) := by
    rw [← Finset.sum_subset sub (f := fun p => R.ord (t p) p) (fun p _ => outside p),deg]
  have b := R.degree_on hf (s := u) Finset.subset_union_right
  have c : (∑ p ∈ u, (n p:ℤ)) ≤ ∑ p ∈ u, ((k:ℤ)*R.ord (t p) p + R.ord f p) := by
    apply Finset.sum_le_sum
    intro p _
    have z := h p (mul_ne_zero (pow_ne_zero k (nt p)) hf)
    rw [R.mul (pow_ne_zero k (nt p)) hf,R.ord_pow (nt p)] at z
    exact z
  rw [Finset.sum_add_distrib,← Finset.mul_sum,a,b,add_zero] at c
  exact (Finset.sum_le_sum_of_subset sub).trans (by exact_mod_cast c)
end Orders
end Geometry017.Direct
