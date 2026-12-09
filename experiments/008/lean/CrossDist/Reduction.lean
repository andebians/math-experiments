/-
Reduction of the counting theorems of the note to (i) the announced statement and (ii) the
classification of the irreducible closed subsets of a distance variety that do not dominate a
positive-dimensional variety of general type.

Part (ii) is proved in the note by conventional means (Sections 2 to 5) and is NOT formalised.
In this file it appears as the explicit hypothesis `hclass`.  What is machine-checked here is
only the implication

    announced statement  +  hclass   ==>   numerical bound.
-/
import CrossDist.DistanceVariety
import CrossDist.Counting

set_option autoImplicit false

open UniformBombieriLang UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

namespace CrossDist

variable {n : ℕ} (a b : Fin n → ℝ)

/-- **Reduction for the plane.**  Let `G` be a set of points of the plane (in the note: the
union of the lines and circles to which the set of anchors is adapted).  Assume the announced
statement, and assume `hclass`: whenever an irreducible closed subset `Z` of the distance variety
that does not dominate a positive-dimensional variety of general type contains the distance
vectors of two different points at rational distance from all anchors, these points lie in `G`.
Then at most `ack 23 (σ + 1)` points at rational distance from all anchors lie outside `G`. -/
theorem bound_of_classification (hst : UniformBombieriLang.UniformPoints.PointBounds.Lang) {σ : ℕ} (hn : n ≤ σ)
    (hσ : 4 ≤ σ) (i₀ i₁ i₂ : Fin n)
    (h : (a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) ≠ 0)
    (G : Set (ℝ × ℝ))
    (hclass : ∀ Z : Set (Fin n → ℂ),
      Irred (distSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))) Z → (∀ e, ¬ Dominates e Z) →
      ∀ P ∈ ratDistPoints a b, ∀ Q ∈ ratDistPoints a b,
        distVec a b P ∈ Z → distVec a b Q ∈ Z → P ≠ Q → P ∈ G) :
    (ratDistPoints a b \ G).encard ≤ (ack 23 (σ + 1) : ℕ) := by
  obtain ⟨𝒵, hcard, hcov, hZ⟩ := cover_of_ratDistPoints a b hst hn hσ i₀ i₁ i₂ h
  have hpiece : ∀ Z ∈ 𝒵, ratDistPoints a b ∩ distVec a b ⁻¹' Z ⊆ G ∨
      (ratDistPoints a b ∩ distVec a b ⁻¹' Z).encard ≤ (1 : ℕ) := by
    intro Z hZm
    by_cases hsub : ratDistPoints a b ∩ distVec a b ⁻¹' Z ⊆ G
    · exact Or.inl hsub
    · right
      have hss : (ratDistPoints a b ∩ distVec a b ⁻¹' Z).Subsingleton := by
        intro P hP Q hQ
        by_contra hne
        apply hsub
        intro R hR
        by_cases hRP : R = P
        · rw [hRP]
          exact hclass Z (hZ Z hZm).1 (hZ Z hZm).2 P hP.1 Q hQ.1 hP.2 hQ.2 hne
        · exact hclass Z (hZ Z hZm).1 (hZ Z hZm).2 R hR.1 P hP.1 hR.2 hP.2 hRP
      have := Set.encard_le_one_iff_subsingleton.mpr hss
      exact_mod_cast this
  have key := exceptional_le (ratDistPoints a b) (distVec a b) 𝒵 (ack 23 (σ + 1)) 1 hcard hcov G
    hpiece
  simpa using key

/-- **Reduction for a line or circle.**  Assume the announced statement, and assume `hclass`: an
irreducible closed subset of the part of the distance variety over the line or circle
`c₃ (x ^ 2 + y ^ 2) + c₁ x + c₂ y + c₀ = 0` that does not dominate a positive-dimensional variety
of general type contains the distance vector of at most one point (in the note: because all
components of this curve have genus at least two).  Then the line or circle contains at most
`ack 23 (σ + 1)` points at rational distance from all anchors. -/
theorem bound_on_curve_of_classification (hst : UniformBombieriLang.UniformPoints.PointBounds.Lang) {σ : ℕ}
    (hn : n ≤ σ) (hσ : 4 ≤ σ) (i₀ i₁ i₂ : Fin n)
    (h : (a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ)
    (hclass : ∀ Z : Set (Fin n → ℂ),
      Irred (curveSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
        (c₀ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ)) Z → (∀ e, ¬ Dominates e Z) →
      ∀ P ∈ ratDistPoints a b, ∀ Q ∈ ratDistPoints a b,
        distVec a b P ∈ Z → distVec a b Q ∈ Z → P = Q) :
    (ratDistPoints a b ∩ onCurve c₀ c₁ c₂ c₃).encard ≤ (ack 23 (σ + 1) : ℕ) := by
  obtain ⟨𝒵, hcard, hcov, hZ⟩ := cover_on_curve a b hst hn hσ i₀ i₁ i₂ h c₀ c₁ c₂ c₃
  have hpiece : ∀ Z ∈ 𝒵,
      (ratDistPoints a b ∩ onCurve c₀ c₁ c₂ c₃) ∩ distVec a b ⁻¹' Z ⊆ (∅ : Set (ℝ × ℝ)) ∨
      ((ratDistPoints a b ∩ onCurve c₀ c₁ c₂ c₃) ∩ distVec a b ⁻¹' Z).encard ≤ (1 : ℕ) := by
    intro Z hZm
    right
    have hss : ((ratDistPoints a b ∩ onCurve c₀ c₁ c₂ c₃) ∩ distVec a b ⁻¹' Z).Subsingleton := by
      intro P hP Q hQ
      exact hclass Z (hZ Z hZm).1 (hZ Z hZm).2 P hP.1.1 Q hQ.1.1 hP.2 hQ.2
    have := Set.encard_le_one_iff_subsingleton.mpr hss
    exact_mod_cast this
  have key := exceptional_le (ratDistPoints a b ∩ onCurve c₀ c₁ c₂ c₃) (distVec a b) 𝒵
    (ack 23 (σ + 1)) 1 hcard hcov ∅ hpiece
  simpa using key

/-- The case of eight anchors used in the note: at most `ack 23 9` exceptional points. -/
theorem eight_anchors (hst : UniformBombieriLang.UniformPoints.PointBounds.Lang) (a b : Fin 8 → ℝ) (i₀ i₁ i₂ : Fin 8)
    (h : (a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) ≠ 0)
    (G : Set (ℝ × ℝ))
    (hclass : ∀ Z : Set (Fin 8 → ℂ),
      Irred (distSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))) Z → (∀ e, ¬ Dominates e Z) →
      ∀ P ∈ ratDistPoints a b, ∀ Q ∈ ratDistPoints a b,
        distVec a b P ∈ Z → distVec a b Q ∈ Z → P ≠ Q → P ∈ G) :
    (ratDistPoints a b \ G).encard ≤ (ack 23 9 : ℕ) :=
  bound_of_classification a b hst (le_refl 8) (by norm_num) i₀ i₁ i₂ h G hclass

end CrossDist
