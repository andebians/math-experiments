import DistanceFields.IntegerCubic

/-! The optional sixth point in Theorem 5. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open IntermediateField Dixon Matrix

/-- Reflecting the axial point permutes the distances to the rectangles. -/
private theorem flip_dist (x a b : ℝ) (i j : Bool) :
    sqDist ![-x, 0] (pt a b (i, j)) = sqDist ![x, 0] (pt a b (!i, j)) := by
  cases i <;> simp [sqDist, Fin.sum_univ_two, pt, sg] <;> ring

/-- The opposite axial point can be added without changing the defect, the field or the set of
cross-distances. -/
theorem enlarge {x y c a b : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hB : affineSpan ℝ (rect a b) = ⊤)
    (cross : ∀ u ∈ side x y c, ∀ v ∈ rect a b, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l : ℝ) ^ 2)
    (hK : x ^ 2 ∈ distField (side x y c) (rect a b))
    (nb : distField (side x y c) (rect a b) ≠ ⊥) :
    ![-x, 0] ∉ side x y c ∧ defect (insert ![-x, 0] (side x y c)) = 1 ∧
      distField (insert ![-x, 0] (side x y c)) (rect a b) = distField (side x y c) (rect a b) ∧
      ∀ u ∈ insert ![-x, 0] (side x y c), ∀ v ∈ rect a b,
        ∃ l : ℕ, 0 < l ∧ sqDist u v = (l : ℝ) ^ 2 := by
  have cr : ∀ u ∈ insert ![-x, 0] (side x y c), ∀ v ∈ rect a b,
      ∃ l : ℕ, 0 < l ∧ sqDist u v = (l : ℝ) ^ 2 := by
    rintro u (rfl | hu) v hv
    · obtain ⟨⟨i, j⟩, rfl⟩ := hv
      rw [flip_dist]; exact cross _ (Set.mem_insert _ _) _ ⟨_, rfl⟩
    · exact cross u hu v hv
  have gen (p q) (hp : p ∈ side x y c ∪ rect a b) (hq : q ∈ side x y c ∪ rect a b) :
      sqDist p q ∈ distField (side x y c) (rect a b) := subset_adjoin _ _ ⟨p, hp, q, hq, rfl⟩
  have new (q) (hq : q ∈ insert ![-x, 0] (side x y c) ∪ rect a b) :
      sqDist ![-x, 0] q ∈ distField (side x y c) (rect a b) := by
    rcases hq with (rfl | rfl | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩
    · simp [sqDist]
    · have e : sqDist ![-x, 0] ![x, 0] = 4 * x ^ 2 := by
        simp [sqDist, Fin.sum_univ_two]; ring
      rw [e]; exact mul_mem (by norm_num) hK
    · rw [flip_dist]
      exact gen _ _ (Or.inl (Set.mem_insert _ _)) (Or.inl (Or.inr ⟨_, rfl⟩))
    · rw [flip_dist]
      exact gen _ _ (Or.inl (Set.mem_insert _ _)) (Or.inr ⟨_, rfl⟩)
  have eq : distField (insert ![-x, 0] (side x y c)) (rect a b) =
      distField (side x y c) (rect a b) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨p, hp, q, hq, rfl⟩
      rcases hp with (rfl | hp) | hp
      · exact new q hq
      all_goals
        rcases hq with (rfl | hq) | hq
        · rw [sqDist_comm]
          exact new _ (by first | exact Or.inl (Or.inr hp) | exact Or.inr hp)
        · exact gen _ _ (by first | exact Or.inl hp | exact Or.inr hp) (Or.inl hq)
        · exact gen _ _ (by first | exact Or.inl hp | exact Or.inr hp) (Or.inr hq)
    · apply adjoin_le_iff.mpr
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact subset_adjoin _ _ ⟨p, hp.imp_left Or.inr, q, hq.imp_left Or.inr, rfl⟩
  refine ⟨?_, ?_, eq, cr⟩
  · rintro (h | ⟨⟨i, j⟩, h⟩)
    · have := congrFun h 0
      simp at this
      exact hx (by linarith)
    · have e : sg j * y = 0 := congrFun h 1
      cases j <;> simp [sg, hy] at e
  · have sp : affineSpan ℝ (insert ![-x, 0] (side x y c)) = ⊤ :=
      top_unique ((spans hx hy hc).symm.le.trans (affineSpan_mono ℝ (Set.subset_insert _ _)))
    have ub := defect_mono (Set.subset_insert ![-x, 0] (side x y c))
    rw [rank_five hx hy hc] at ub
    have ne : defect (insert ![-x, 0] (side x y c)) ≠ 0 := fun h => nb (eq ▸
      defect_zero _ _ sp hB (fun u hu v hv => by
        obtain ⟨l, -, hl⟩ := cr u hu v hv
        exact ⟨(l : ℚ) ^ 2, by push_cast; exact hl⟩) (Or.inl h))
    omega
end DistanceFields.IntegerCubic
