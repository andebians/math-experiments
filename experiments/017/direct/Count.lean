import Contact
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

/-- All places, with a finite set containing the contacts being counted.
The budget applies only to sections regular at *every* place. -/
structure System (D : Derivation ℂ K K) where
  Pt : Type
  P : Pt → Place D
  t : Pt → K
  s : Finset Pt
  d : ℕ
  pos : 0 < d
  budget : ∀ (f : K) (k : ℕ) (n : Pt → ℕ), f ≠ 0 →
    (∀ p, (P p).V ((t p)^k*f) (n p)) → ∑ p ∈ s, n p ≤ k*d

structure Plane (D : Derivation ℂ K K) (x v : K) (a : Fin 8 → K) extends System D where
  n : Pt → Fin 8 → ℕ
  inf : Pt → ℕ
  hx : ∀ p, (P p).V (t p*x) 0
  ht : ∀ p, (P p).V (t p) (2*inf p)
  hf : ∀ p i, (P p).V (t p*line x v (a i)) (2*n p i)
  total : ∀ i, 2*(∑ p ∈ s, n p i) = d
  totalInf : 2*(∑ p ∈ s, inf p) = d
  support : ∀ p,
    (∃ i j, i ≠ j ∧ inf p + ∑ k, n p k = n p i + n p j) ∨
    (∃ i, inf p + ∑ k, n p k = n p i + inf p)

theorem disc_zero {x v : K} {a : Fin 8 → K} (ha : ∀ i, D (a i) = 0)
    (inj : Function.Injective a) (B : Plane D x v a) : disc D x v = 0 := by
  by_contra ne
  have bound := B.budget _ 4 (fun p => B.inf p + ∑ i, B.n p i) ne (by
    intro p
    rcases B.support p with ⟨i,j,h,eq⟩ | ⟨i,eq⟩
    · rw [eq]
      exact finite_bound (B.P p) (ha i) (ha j) (inj.ne h)
        ((B.P p).mono (B.ht p) (Nat.zero_le _)) (B.hx p) (B.hf p i) (B.hf p j)
    · rw [eq]
      exact infinity_bound (B.P p) (ha i) (B.ht p) (B.hx p) (B.hf p i))
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := B.s)] at bound
  have total : 2*(∑ i, ∑ p ∈ B.s, B.n p i) = 8*B.d := by
    rw [Finset.mul_sum]
    simp [B.total]
  have := B.totalInf
  have := B.pos
  omega

/-- Five disjoint even fibres force the derivative to vanish. -/
structure Pencil (D : Derivation ℂ K K) (y : K) (b : Fin 5 → K) extends System D where
  n : Pt → Fin 5 → ℕ
  ht : ∀ p, (P p).V (t p) 0
  hf : ∀ p i, (P p).V (t p*(y-b i)) (2*n p i)
  total : ∀ i, 2*(∑ p ∈ s, n p i) = d
  support : ∀ p, ∃ i, ∑ k, n p k = n p i

theorem five {y : K} {b : Fin 5 → K} (hb : ∀ i, D (b i) = 0)
    (B : Pencil D y b) : D y = 0 := by
  by_contra ne
  have bound := B.budget _ 2 (fun p => ∑ i, B.n p i) ne (by
    intro p
    obtain ⟨i,h⟩ := B.support p
    have t := oneJet (B.P p) (B.hf p i) (j := 0) (B.ht p)
    simpa only [h,map_sub,hb,sub_zero,Nat.add_zero] using t)
  rw [Finset.sum_comm] at bound
  have total : 2*(∑ i, ∑ p ∈ B.s, B.n p i) = 5*B.d := by
    rw [Finset.mul_sum]
    simp [B.total]
  have := B.pos
  omega
end Geometry017.Direct
