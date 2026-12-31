import Four
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] {D : Derivation ℂ K K}

lemma many (I : FibreInput D) (y : K) (b c r : Fin 8 → K)
    (hb : ∀ i, D (b i) = 0) (hc : ∀ i, D (c i) = 0)
    (ib : Function.Injective b) (ic : Function.Injective c)
    (eq : ∀ i, c i*(y-b i) = r i^2) : D y = 0 := by
  classical
  by_contra dy
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have small := few I dy (s.image b) (by
    intro v m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact hb i) (by
    intro v m
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact ⟨c i,r i,hc i,(Finset.mem_filter.mp h).2,eq i⟩)
  rw [Finset.card_image_of_injective s ib] at small
  by_cases e : ∃ i, c i = 0
  · obtain ⟨i,hi⟩ := e
    have sub : Finset.univ.erase i ⊆ s := by
      intro j h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k =>
        (Finset.mem_erase.mp h).1 (ic (k.trans hi.symm))⟩
    have h := Finset.card_le_card sub
    simp at h
    omega
  · have h : s = Finset.univ := by ext i; simp [s,show c i ≠ 0 from fun u => e ⟨i,u⟩]
    simp [h] at small

lemma fixed (I : FibreInput D) (x v : K) (a r : Fin 8 → K)
    (dx : D x = 0) (ha : ∀ i, D (a i) = 0) (ia : Function.Injective a)
    (eq : ∀ i, r i^2 = line x v (a i)) : D v = 0 := by
  classical
  by_contra dv
  let s := Finset.univ.image a
  let f := fun b : K => -((x-b)^2)
  have small := few I dv (s.image f) (by
    intro b m
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    simp [f,pow_two,Derivation.leibniz,dx,ha]) (by
    intro b m
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨1,r i,by simp,one_ne_zero,by rw [eq]; unfold line f; ring⟩)
  have h := Finset.card_le_mul_card_image (f := f) s 2 (by
    intro b m
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp m
    apply le_trans _ (Finset.card_le_two (a := u) (b := 2*x-u))
    apply Finset.card_le_card
    intro w hw
    have e := (Finset.mem_filter.mp hw).2
    simp only [f,neg_inj,sq_eq_sq_iff_eq_or_eq_neg] at e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases e with e | e
    · left; linear_combination -e
    · right; linear_combination -e)
  have card : s.card = 8 := by simp [s,Finset.card_image_of_injective _ ia]
  omega
end Geometry017.Direct
