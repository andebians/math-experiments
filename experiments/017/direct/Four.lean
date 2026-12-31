import Count
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

structure Fibres (D : Derivation ℂ K K) (y : K) (s₀ : Finset K) extends System D where
  n : Pt → K → ℕ
  inf : Pt → ℕ
  ht : ∀ p, (P p).V (t p) (2*inf p)
  hy : ∀ p, (P p).V (t p*y) 0
  hf : ∀ p b, b ∈ s₀ → (P p).V (t p*(y-b)) (2*n p b)
  total : ∀ b ∈ s₀, 2*(∑ p ∈ s, n p b) = d
  totalInf : 2*(∑ p ∈ s, inf p) = d
  disjoint : ∀ p b c, b ∈ s₀ → c ∈ s₀ → n p b ≠ 0 → n p c ≠ 0 → b = c

theorem four {y : K} {S : Finset K} (hb : ∀ b ∈ S, D b = 0) (card : 4 ≤ S.card)
    (B : Fibres D y S) : D y = 0 := by
  classical
  by_contra ne
  have bound := B.budget _ 2 (fun p => (∑ b ∈ S, B.n p b) + B.inf p) ne (by
    intro p
    by_cases h : ∃ b ∈ S, B.n p b ≠ 0
    · obtain ⟨b,m,h⟩ := h
      have e : ∑ c ∈ S, B.n p c = B.n p b :=
        Finset.sum_eq_single_of_mem b m fun c mc neq =>
          Classical.byContradiction fun hc => neq (B.disjoint p c b mc m hc h)
      rw [e]
      simpa only [map_sub,hb b m,sub_zero] using oneJet (B.P p) (B.hf p b m) (B.ht p)
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact oneJet (B.P p) (i := 0) (B.hy p) (B.ht p))
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := B.s)] at bound
  have total : 2*(∑ b ∈ S, ∑ p ∈ B.s, B.n p b) = S.card*B.d := by
    rw [Finset.mul_sum,Finset.sum_congr rfl B.total]
    simp
  have := B.totalInf
  have := B.pos
  have := Nat.mul_le_mul_right B.d card
  omega

def Scaled (D : Derivation ℂ K K) (f : K) : Prop := ∃ c r, D c = 0 ∧ c ≠ 0 ∧ c*f = r^2

def FibreInput (D : Derivation ℂ K K) : Prop :=
  ∀ y : K, D y ≠ 0 → ∀ S : Finset K, (∀ b ∈ S, D b = 0) →
    (∀ b ∈ S, Scaled D (y-b)) → Nonempty (Fibres D y S)

lemma few (I : FibreInput D) {y : K} (dy : D y ≠ 0) (S : Finset K)
    (hb : ∀ b ∈ S, D b = 0) (sq : ∀ b ∈ S, Scaled D (y-b)) : S.card < 4 := by
  obtain ⟨B⟩ := I y dy S hb sq
  exact lt_of_not_ge (fun h => dy (four hb h B))
end Geometry017.Direct
