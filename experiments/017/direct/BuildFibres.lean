import Sections017
set_option autoImplicit false
noncomputable section
namespace Geometry017.Direct
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {D : Derivation ℂ K K}

theorem Orders.fibres (R : Orders D) : FibreInput D := by
  classical
  intro y dy S hb sq
  have ny : y ≠ 0 := fun h => dy (by simp [h])
  let T := insert (1:K) (if S = ∅ then {y^2} else S.image (fun b => y-b))
  have casesT (f : K) : f ∈ T ↔ f = 1 ∨ (S = ∅ ∧ f = y^2) ∨ ∃ b ∈ S, y-b = f := by
    by_cases h : S = ∅ <;> simp [T,h]
  have one : (1:K) ∈ T := (casesT _).mpr (.inl rfl)
  have mem (b) (m : b ∈ S) : y-b ∈ T := (casesT _).mpr (.inr (.inr ⟨b,m,rfl⟩))
  have db (b) (m : b ∈ S) : D (y-b) ≠ 0 := by rw [map_sub,hb b m,sub_zero]; exact dy
  have mov : ∃ f ∈ T, D f ≠ 0 := by
    rcases S.eq_empty_or_nonempty with h|⟨b,m⟩
    · exact ⟨y^2,(casesT _).mpr (.inr (.inl ⟨h,rfl⟩)),fun e => dy (dr_zero e)⟩
    exact ⟨_,mem b m,db b m⟩
  obtain ⟨B⟩ := R.build T one (by
    intro f h
    rcases (casesT f).mp h with rfl|⟨_,rfl⟩|⟨b,m,rfl⟩
    · exact one_ne_zero
    · exact pow_ne_zero 2 ny
    · exact fun e => db b m (by rw [e,map_zero])) (by
    intro f h
    rcases (casesT f).mp h with rfl|⟨_,rfl⟩|⟨b,m,rfl⟩
    · exact oneScaled
    · exact sqScaled rfl
    · exact sq b m) mov
  have ht (p) : (R.place p).V (B.t p) (2*B.n p 1) := by simpa using B.ok p one
  have hy (p) : (R.place p).V (B.t p*y) 0 := by
    rcases S.eq_empty_or_nonempty with h|⟨b,m⟩
    · have k := B.ok p ((casesT (y^2)).mpr (.inr (.inl ⟨h,rfl⟩)))
      have u := k (mul_ne_zero (B.nt p) (pow_ne_zero 2 ny))
      have v := ht p (B.nt p)
      rw [R.mul (B.nt p) (pow_ne_zero 2 ny), R.ord_pow ny] at u
      push_cast at u
      intro _
      rw [R.mul (B.nt p) ny]
      omega
    · have e := plusV (R.place p) ((R.place p).mono (B.ok p (mem b m)) (Nat.zero_le _))
        (scale (R.place p) (hb b m) ((R.place p).mono (ht p) (Nat.zero_le _)))
      convert e using 1
      ring
  refine ⟨{ toSystem := B.sys, n := fun p b => B.n p (y-b), inf := fun p => B.n p 1,
            ht := ht, hy := hy, hf := fun p b m => B.ok p (mem b m),
            total := fun b m => B.total _ (mem b m), totalInf := B.total _ one,
            disjoint := ?_ }⟩
  intro p b c mb mc eb ec
  by_contra ne
  have h := B.posV p (mem b mb) eb
  have k := B.posV p (mem c mc) ec
  have t : (R.place p).V (B.t p) 1 := by
    apply unscale (R.place p) (a := c-b) (by rw [map_sub,hb c mc,hb b mb,sub_self])
      (sub_ne_zero.mpr (Ne.symm ne))
    convert (R.place p).sub h k using 1
    ring
  apply B.noBase p
  intro f mf
  rcases (casesT f).mp mf with rfl|⟨e,_⟩|⟨a,ma,rfl⟩
  · simpa using t
  · simp [e] at mb
  · convert plusV (R.place p) h (scale (R.place p) (a := b-a)
      (by rw [map_sub,hb b mb,hb a ma,sub_self]) t) using 1
    ring
end Geometry017.Direct
