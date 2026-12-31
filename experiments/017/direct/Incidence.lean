import Sections017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}
variable {t x v a b : K} {i : ℕ} (P : Place D)
lemma pairV (da : D a = 0) (db : D b = 0) (ne : a ≠ b)
    (h : P.V (t*line x v a) i) (k : P.V (t*line x v b) i) :
    P.V (t*(2*x-a-b)) i := by
  apply unscale P (a := b-a) (by rw [map_sub,da,db,sub_self]) (sub_ne_zero.mpr ne.symm)
  convert P.sub h k using 1
  unfold line
  ring

lemma pairX [CharZero K] (da : D a = 0) (db : D b = 0) (ne : a ≠ b)
    (h : P.V (t*line x v a) i) (k : P.V (t*line x v b) i) (ht : P.V t i) :
    P.V (t*x) i := by
  apply unscale P (a := 2) (by rw [show (2:K) = 1+1 by ring,map_add];simp) two_ne_zero
  convert plusV P (pairV P da db ne h k) (scale P (a := a+b)
    (by rw [map_add,da,db,add_zero]) ht) using 1
  ring

lemma allV (da : D a = 0) (db : D b = 0) (h : P.V (t*line x v a) i)
    (ht : P.V t i) (hx : P.V (t*x) i) : P.V (t*line x v b) i := by
  have two : D 2 = 0 := by rw [show (2:K) = 1+1 by ring,map_add];simp
  have u := scale P (a := 2*(a-b)) (by simp [Derivation.leibniz,two,da,db]) hx
  have w := scale P (a := b^2-a^2) (by simp [pow_two,Derivation.leibniz,da,db]) ht
  convert plusV P (plusV P h u) w using 1
  unfold line
  ring

lemma pack (n : Fin 8 → ℕ) (m : ℕ)
    (pair : ∀ i j, i ≠ j → n i ≠ 0 → n j ≠ 0 →
      m = 0 ∧ ∀ k, k ≠ i → k ≠ j → n k = 0) :
    (∃ i j, i ≠ j ∧ m + ∑ k, n k = n i + n j) ∨ (∃ i, m + ∑ k, n k = n i + m) := by
  by_cases h : ∃ i, n i ≠ 0
  · obtain ⟨i,hi⟩ := h
    by_cases g : ∃ j, j ≠ i ∧ n j ≠ 0
    · obtain ⟨j,ne,hj⟩ := g
      obtain ⟨z,l⟩ := pair i j ne.symm hi hj
      refine Or.inl ⟨i,j,ne.symm,?_⟩
      have e : ∑ k, n k = ∑ k ∈ ({i,j} : Finset _), n k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        exact l k (by intro u; simp [u] at hk) (by intro u; simp [u] at hk)
      rw [z,e,zero_add,Finset.sum_pair ne.symm]
    · refine Or.inr ⟨i,?_⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne =>
        Classical.byContradiction fun e => g ⟨j,ne,e⟩),Nat.add_comm]
  · push Not at h
    exact Or.inr ⟨0,by simp [h]⟩
end Geometry017.Direct
