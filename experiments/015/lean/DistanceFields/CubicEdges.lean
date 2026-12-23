import DistanceFields.IntegerCubic

/-! The exact length list at the specialization z = 1 and the cardinality lower bounds. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open Dixon Matrix

theorem min_size (S : Set (Fin 2 → ℝ)) (hs : S.Finite) :
    6 ≤ defect S + S.ncard := by
  have h := finrank_quadFun_le hs.toFinset
  rw [finrank_quadFun,hs.coe_toFinset,← Set.ncard_eq_toFinset_card S hs] at h
  norm_num at h
  exact h

theorem edge_values {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : y^2 = k 1*x^2+d 1) (hp : P 1 (x^2) = 0) :
    {s : ℝ | ∃ u ∈ side x y (3/4), ∃ v ∈ rect (5/x) (12/y), s = sqDist u v} =
      ({1,16,36,49,64} : Set ℝ) := by
  have h : x^2 + (5/x)^2 + (12/y)^2 = 26 := by
    unfold P at hp
    rw [← hs] at hp
    norm_num at hp
    field_simp
    linear_combination hp
  have ax (i : Bool) : sqDist ![x,0] (pt (5/x) (12/y) (i,true)) = 26 - sg i * 10 := by
    simp only [sqDist,Fin.sum_univ_two,pt,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp at h ⊢
    ring_nf
    simp only [sg_sq]
    linear_combination h
  have corner (a b : Bool) :
      sqDist (pt (3/4*x) y (a,b)) (pt (5/x) (12/y) (true,true)) =
        65/2 - sg a*15/2 - sg b*24 := by
    rw [sqDist_pt]
    simp only [show sg true = 1 by rfl,one_mul]
    have e : (sg a*(3/4*x) - 5/x)^2 + (sg b*y - 12/y)^2 =
        ((3/4)^2*x^2+y^2) + (5/x)^2 + (12/y)^2 - sg a*15/2 - sg b*24 := by
      field_simp
      ring_nf
      simp only [sg_sq]
      ring
    rw [e]
    unfold k d at hs
    linear_combination h + hs
  ext s
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have e := lengths (z := 1) hx hy hs hp (u := u) (v := v) (by simpa using hu) (by simpa using hv)
    norm_num at e ⊢
    tauto
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨_,Or.inr ⟨(true,true),rfl⟩,_,⟨(true,true),rfl⟩,by rw [corner]; norm_num [sg]⟩
    · exact ⟨_,Or.inl rfl,_,⟨(true,true),rfl⟩,by rw [ax]; norm_num [sg]⟩
    · exact ⟨_,Or.inl rfl,_,⟨(false,true),rfl⟩,by rw [ax]; norm_num [sg]⟩
    · exact ⟨_,Or.inr ⟨(true,false),rfl⟩,_,⟨(true,true),rfl⟩,by rw [corner]; norm_num [sg]⟩
    · exact ⟨_,Or.inr ⟨(false,false),rfl⟩,_,⟨(true,true),rfl⟩,by rw [corner]; norm_num [sg]⟩
end DistanceFields.IntegerCubic
