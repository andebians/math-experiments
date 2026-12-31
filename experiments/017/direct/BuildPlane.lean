import Incidence
import BuildFibres
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}

theorem Orders.plane (R : Orders D) : PlaneInput D := by
  classical
  intro x v dx a r inj da eq nz
  let f := fun i => line x v (a i)
  let T := insert (1:K) (Finset.univ.image f)
  have casesT (g : K) : g ∈ T ↔ g = 1 ∨ ∃ i, f i = g := by simp [T]
  have one : (1:K) ∈ T := (casesT _).mpr (.inl rfl)
  have mem (i) : line x v (a i) ∈ T := (casesT _).mpr (.inr ⟨i,rfl⟩)
  have ne : a 0 ≠ a 1 := inj.ne (by decide)
  have mov : ∃ g ∈ T, D g ≠ 0 := by
    by_contra! h
    have h₀ := h _ (mem 0)
    have h₁ := h _ (mem 1)
    rw [dline D _ _ _ (da 0)] at h₀
    rw [dline D _ _ _ (da 1)] at h₁
    apply mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ne)) dx
    linear_combination h₁ - h₀
  obtain ⟨B⟩ := R.build T one (by
    intro g h
    rcases (casesT g).mp h with rfl|⟨i,rfl⟩
    · exact one_ne_zero
    exact nz i) (by
    intro g h
    rcases (casesT g).mp h with rfl|⟨i,rfl⟩
    · exact oneScaled
    exact sqScaled (eq i)) mov
  have ht (p) : (R.place p).V (B.t p) (2*B.n p 1) := by simpa using B.ok p one
  have hx (p) : (R.place p).V (B.t p*x) 0 :=
    pairX (R.place p) (da 0) (da 1) ne
      ((R.place p).mono (B.ok p (mem 0)) (Nat.zero_le _))
      ((R.place p).mono (B.ok p (mem 1)) (Nat.zero_le _))
      ((R.place p).mono (ht p) (Nat.zero_le _))
  refine ⟨{ toSystem := B.sys, n := fun p i => B.n p (f i), inf := fun p => B.n p 1,
            ht := ht, hx := hx, hf := fun p i => B.ok p (mem i),
            total := fun i => B.total _ (mem i), totalInf := B.total _ one,
            support := ?_ }⟩
  intro p
  apply pack
  intro i j hij hi hj
  have u := B.posV p (mem i) hi
  have w := B.posV p (mem j) hj
  have nt : ¬ (R.place p).V (B.t p) 1 := by
    intro t
    have y := pairX (R.place p) (da i) (da j) (inj.ne hij) u w t
    apply B.noBase p
    intro g h
    rcases (casesT g).mp h with rfl|⟨l,rfl⟩
    · simpa using t
    exact allV (R.place p) (da i) (da l) u t y
  constructor
  · by_contra e
    exact nt (by simpa using B.posV p one e)
  intro k ki kj
  by_contra ek
  have z := B.posV p (mem k) ek
  apply nt
  apply unscale (R.place p) (a := a k-a j) (by rw [map_sub,da,da,sub_self])
    (sub_ne_zero.mpr (inj.ne kj))
  convert (R.place p).sub (pairV (R.place p) (da i) (da j) (inj.ne hij) u w)
    (pairV (R.place p) (da i) (da k) (inj.ne (Ne.symm ki)) u z) using 1
  ring

theorem Orders.axis (R : Orders D) (nz : D ≠ 0) {m : ℕ} (hm : 8 ≤ m)
    (x v : K) (a r : Fin m → K) (ha : ∀ i, D (a i) = 0) (ia : Function.Injective a)
    (gen : IntermediateField.adjoin ℂ (Set.range r) = ⊤)
    (eq : ∀ i, r i^2 = (x-a i)^2 + v) : v = 0 :=
  axis_general nz R.fibres R.plane hm x v a r ha ia gen eq
end Geometry017.Direct
