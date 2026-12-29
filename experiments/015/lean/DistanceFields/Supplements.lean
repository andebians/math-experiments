import DistanceFields.CubicInfinite
import DistanceFields.CubicEdges
import DistanceFields.PlanarSharp

/-! The small example of Theorem 5 with its exact set of lengths, and the finite example of degree
four for Theorem 6. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open IntermediateField Dixon Matrix

/-- One cubic configuration whose set of cross-distances is exactly `{1, 4, 6, 7, 8}`. -/
theorem example_exact :
    ∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
      Module.finrank ℚ (distField A B) = 3 ∧
      {l : ℝ | ∃ u ∈ A, ∃ v ∈ B, l = Real.sqrt (sqDist u v)} = {1, 4, 6, 7, 8} := by
  obtain ⟨t, ⟨ht, _⟩, hp⟩ := root_one
  have hs : 0 < k 1 * t + d 1 := by norm_num [k, d]; linarith
  let x := Real.sqrt t
  let y := Real.sqrt (k 1 * t + d 1)
  have hx : x ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hy : y ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have ex : x ^ 2 = t := Real.sq_sqrt (by linarith)
  have ey : y ^ 2 = k 1 * t + d 1 := Real.sq_sqrt hs.le
  have hc : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have ha : 5 / x ≠ 0 := div_ne_zero (by norm_num) hx
  have hb : 12 / y ≠ 0 := div_ne_zero (by norm_num) hy
  refine ⟨side x y (3 / 4), rect (5 / x) (12 / y), (Set.finite_range _).insert _,
    Set.finite_range _, side_card hx hy hc, rect_card ha hb, spans hx hy hc, rect_span ha hb,
    rank_five hx hy hc, rank_rectangle ha hb, ?_, ?_⟩
  · have htF : t ∈ ℚ⟮t⟯ := mem_adjoin_simple_self _ _
    have n (q : ℚ) : (q : ℝ) ∈ ℚ⟮t⟯ := IntermediateField.algebraMap_mem _ q
    have h1 : y ^ 2 ∈ ℚ⟮x ^ 2⟯ := by
      have e : y ^ 2 = ((7 / 16 : ℚ) : ℝ) * t + ((13 / 2 : ℚ) : ℝ) := by
        rw [ey]; norm_num [k, d]
      rw [e, ex]; exact add_mem (mul_mem (n _) htF) (n _)
    have h2 : (3 / 4 : ℝ) ∈ ℚ⟮x ^ 2⟯ := by rw [ex]; simpa using n (3 / 4)
    have h3 : (12 : ℝ) ∈ ℚ⟮x ^ 2⟯ := by rw [ex]; exact n 12
    rw [field_eq hx hy h1 h2 h3, ex]
    exact degree_at_one hp
  · have h := edge_values hx hy (by rw [ey, ex]) (by rw [ex]; exact hp)
    have root (n : ℕ) : Real.sqrt ((n : ℝ) ^ 2) = n := Real.sqrt_sq (Nat.cast_nonneg n)
    have r1 : Real.sqrt 1 = 1 := Real.sqrt_one
    have r4 : Real.sqrt 16 = 4 := by simpa [show ((4 : ℝ)) ^ 2 = 16 by norm_num] using root 4
    have r6 : Real.sqrt 36 = 6 := by simpa [show ((6 : ℝ)) ^ 2 = 36 by norm_num] using root 6
    have r7 : Real.sqrt 49 = 7 := by simpa [show ((7 : ℝ)) ^ 2 = 49 by norm_num] using root 7
    have r8 : Real.sqrt 64 = 8 := by simpa [show ((8 : ℝ)) ^ 2 = 64 by norm_num] using root 8
    have im : {l : ℝ | ∃ u ∈ side x y (3 / 4), ∃ v ∈ rect (5 / x) (12 / y),
        l = Real.sqrt (sqDist u v)} = Real.sqrt '' {s : ℝ | ∃ u ∈ side x y (3 / 4),
          ∃ v ∈ rect (5 / x) (12 / y), s = sqDist u v} := by
      ext l; constructor
      · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
    rw [im, h]
    simp only [Set.image_insert_eq, Set.image_singleton, r1, r4, r6, r7, r8]
end DistanceFields.IntegerCubic

namespace DistanceFields.Planar
open IntermediateField Module Matrix

/-- Every spanning subset of the infinite example with at least five points still attains degree
four. -/
theorem sharp_subset {S : Set P} (hS : S ⊆ strip) (sp : affineSpan ℝ S = ⊤) (five : Fin 5 ↪ S) :
    distField S anchors = adjoin ℚ ({u, v} : Set ℝ) ∧ finrank ℚ (distField S anchors) = 4 := by
  obtain ⟨fd, ub, _⟩ := bound S anchors sp span_anchors five fun a ha b hb => edges a (hS ha) b hb
  have full := sharp.2.2.2.2.1
  have mem (x y) (hx : x ∈ anchors) (hy : y ∈ anchors) : sqDist x y ∈ distField S anchors :=
    subset_adjoin _ _ ⟨_, Or.inr hx, _, Or.inr hy, rfl⟩
  have hu : u ∈ distField S anchors := by
    rw [show u = (7 - sqDist p q) / 2 by
      simp [p, q, sqDist, Fin.sum_univ_two]; linear_combination u2 / 2]
    exact div_mem (sub_mem (by norm_num) (mem _ _ (by simp [anchors]) (by simp [anchors])))
      (by norm_num)
  have hv : v ∈ distField S anchors := by
    rw [show v = (12 - sqDist p r) / 2 by
      simp [p, r, sqDist, Fin.sum_univ_two]; linear_combination v2 / 2]
    exact div_mem (sub_mem (by norm_num) (mem _ _ (by simp [anchors]) (by simp [anchors])))
      (by norm_num)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ub (degree_lower hu hv)⟩
  · rw [← full]
    apply adjoin_le_iff.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact subset_adjoin _ _ ⟨x, hx.imp_left (@hS x), y, hy.imp_left (@hS y), rfl⟩
  · apply adjoin_le_iff.mpr
    rintro x (rfl | hx)
    · exact hu
    · rw [Set.mem_singleton_iff.mp hx]; exact hv

theorem anchors_card : anchors.ncard = 3 := by
  have pq : p ≠ q := fun h => by have := congrFun h 0; norm_num [p, q] at this
  have pr : p ≠ r := fun h => by have := congrFun h 0; norm_num [p, r] at this
  have qr : q ≠ r := fun h => by have := congrFun h 0; norm_num [q, r] at this
  exact Set.ncard_eq_three.mpr ⟨p, q, r, pq, pr, qr, rfl⟩

/-- **Sharpness of Theorem 6 for finite sets**: five points against three with degree four. -/
theorem sharp_finite :
    ∃ A B : Set P, A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 3 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧
      (∀ a ∈ A, ∀ b ∈ B, ∃ z : ℚ, sqDist a b = z) ∧
      distField A B = adjoin ℚ {Real.sqrt 5, Real.sqrt 7} ∧ finrank ℚ (distField A B) = 4 := by
  let f : Fin 4 → P := fun i => axis (i.val : ℚ)
  have inj : Function.Injective f := by
    intro i j h
    have h0 : ((i.val : ℚ) : ℝ) = ((j.val : ℚ) : ℝ) := congrFun h 0
    exact Fin.ext (by exact_mod_cast h0)
  have out : extra ∉ Set.range f := by
    rintro ⟨i, h⟩
    have h1 : (0 : ℝ) = -2 / D := congrFun h 1
    exact div_ne_zero (by norm_num) dne h1.symm
  let A : Set P := insert extra (Set.range f)
  have fin : A.Finite := (Set.finite_range f).insert _
  have card : A.ncard = 5 := by
    rw [Set.ncard_insert_of_notMem out (Set.finite_range _), Set.ncard_range_of_injective inj]
    simp
  have sub : A ⊆ strip := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have sp : affineSpan ℝ A = ⊤ := by
    apply affineSpan_eq_top_of_affFun
    intro g hg h
    obtain ⟨c, b, e⟩ := aff_form hg
    have e₀ := h (f 0) (Or.inr ⟨0, rfl⟩)
    have e₁ := h (f 1) (Or.inr ⟨1, rfl⟩)
    have e₂ := h extra (Or.inl rfl)
    simp [e, f, axis, extra, dotProduct, Fin.sum_univ_two] at e₀ e₁ e₂
    have b0 : b 0 = 0 := by linarith
    have b1 : b 1 = 0 := by simpa [e₀, b0, dne] using e₂
    ext x
    simp [e, dotProduct, Fin.sum_univ_two, e₀, b0, b1]
  have five : Nonempty (Fin 5 ↪ A) := by
    have : Fintype A := fin.fintype
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, card]
  obtain ⟨five⟩ := five
  obtain ⟨h1, h2⟩ := sharp_subset sub sp five
  exact ⟨A, anchors, fin, by simp [anchors], card, anchors_card, sp, span_anchors,
    fun a ha b hb => edges a (sub ha) b hb, h1, h2⟩
end DistanceFields.Planar
