/-
Counting lemmas used to pass from a cover by few subvarieties to a bound on the number of
exceptional points, and the numerical inequalities used in the classification of curves of
genus at most one (Sections 4 and 5 of the note).
-/
import CrossDist.DistanceVariety

set_option autoImplicit false

namespace CrossDist

/-- A union of finitely many sets with at most `m` elements each. -/
theorem encard_biUnion_le {ι α : Type*} {s : Set ι} (hs : s.Finite) (t : ι → Set α) (m : ℕ)
    (ht : ∀ i ∈ s, (t i).encard ≤ m) : (⋃ i ∈ s, t i).encard ≤ s.encard * m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha _ ih =>
    rw [Set.biUnion_insert, Set.encard_insert_of_notMem ha]
    calc (t a ∪ ⋃ i ∈ s, t i).encard
        ≤ (t a).encard + (⋃ i ∈ s, t i).encard := Set.encard_union_le _ _
      _ ≤ m + s.encard * m :=
          add_le_add (ht a (Set.mem_insert _ _))
            (ih fun i hi => ht i (Set.mem_insert_of_mem _ hi))
      _ = (s.encard + 1) * m := by ring

/-- **Counting principle.**  Let the images `f P` of the points `P ∈ U` be covered by at most
`L` sets `Z`, and suppose that for every `Z` either all points of `U` mapped into `Z` lie in a
set `G`, or at most `m` points of `U` are mapped into `Z`.  Then at most `L * m` points of `U`
lie outside `G`. -/
theorem exceptional_le {α β : Type*} (U : Set α) (f : α → β) (𝒵 : Set (Set β)) (L m : ℕ)
    (hL : 𝒵.encard ≤ L) (hcov : ∀ P ∈ U, ∃ Z ∈ 𝒵, f P ∈ Z) (G : Set α)
    (hpiece : ∀ Z ∈ 𝒵, U ∩ f ⁻¹' Z ⊆ G ∨ (U ∩ f ⁻¹' Z).encard ≤ m) :
    (U \ G).encard ≤ (L * m : ℕ) := by
  classical
  have hfin : 𝒵.Finite := Set.finite_of_encard_le_coe hL
  let t : Set β → Set α := fun Z => if U ∩ f ⁻¹' Z ⊆ G then ∅ else U ∩ f ⁻¹' Z
  have hsub : U \ G ⊆ ⋃ Z ∈ 𝒵, t Z := by
    intro P hP
    obtain ⟨Z, hZ, hPZ⟩ := hcov P hP.1
    refine Set.mem_iUnion₂.mpr ⟨Z, hZ, ?_⟩
    have hnot : ¬ U ∩ f ⁻¹' Z ⊆ G := fun hsubG => hP.2 (hsubG ⟨hP.1, hPZ⟩)
    simp only [t, if_neg hnot]
    exact ⟨hP.1, hPZ⟩
  have ht : ∀ Z ∈ 𝒵, (t Z).encard ≤ m := by
    intro Z hZ
    by_cases hc : U ∩ f ⁻¹' Z ⊆ G
    · simp [t, hc]
    · simp only [t, if_neg hc]
      exact (hpiece Z hZ).resolve_left hc
  calc (U \ G).encard ≤ (⋃ Z ∈ 𝒵, t Z).encard := Set.encard_le_encard hsub
    _ ≤ 𝒵.encard * m := encard_biUnion_le hfin t m ht
    _ ≤ (L : ℕ∞) * m := mul_le_mul_left hL _
    _ = ((L * m : ℕ) : ℕ∞) := by push_cast; rfl

/-- **Crude degree bound** (proof of Proposition 4.5 of the note: eight anchors and the point at
infinity).  Nine multiplicities `m i` with `∑ m i ≥ 5 d` and `∑ m i (m i - 1) ≤ 2 (d - 1)^2`
force `d < 3`. -/
theorem degree_lt_three (d : ℝ) (m : Fin 9 → ℝ) (hram : 5 * d ≤ ∑ i, m i)
    (hgen : ∑ i, m i * (m i - 1) ≤ 2 * (d - 1) ^ 2) : d < 3 := by
  by_contra hcon
  have hd3 : 3 ≤ d := not_lt.mp hcon
  have cs : (∑ i, m i) ^ 2 ≤ 9 * ∑ i, m i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 9 => (1 : ℝ)) m
    simpa using h
  have hsplit : ∑ i, m i * (m i - 1) = ∑ i, m i ^ 2 - ∑ i, m i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hgen
  have h1 : 0 ≤ (∑ i, m i) - 5 * d := sub_nonneg.mpr hram
  have h2 : 0 ≤ (∑ i, m i) + 5 * d - 9 := by linarith
  have h3 := mul_nonneg h1 h2
  nlinarith [h3, cs, hgen, mul_nonneg (sub_nonneg.mpr hd3) (sub_nonneg.mpr hd3)]

/-- The same bound for natural numbers: the degree is at most `2`. -/
theorem degree_le_two (d : ℕ) (m : Fin 9 → ℕ) (hram : 5 * d ≤ ∑ i, m i)
    (hgen : (∑ i, (m i : ℝ) * ((m i : ℝ) - 1)) ≤ 2 * ((d : ℝ) - 1) ^ 2) : d ≤ 2 := by
  have h := degree_lt_three (d : ℝ) (fun i => (m i : ℝ)) (by exact_mod_cast hram) hgen
  have : d < 3 := by exact_mod_cast h
  omega

/-- **Fibre count for degree two** (end of the proof of Proposition 4.5).  For a curve of
genus `g` with `s` exceptional points, `4 g + s ≤ 4`, the nine special fibres cannot be
accommodated: at most `2 + 2 g` are ramified, at most `s` contain an exceptional point, and at
most `1 - g` pass through a singular point. -/
theorem no_degree_two (g s : ℤ) (hg : 0 ≤ g) (h : 4 * g + s ≤ 4) :
    (2 + 2 * g) + s + (1 - g) < 9 := by
  omega

/-- **Collinear anchors** (Proposition 5.2 of the note).  The inequality
`(n + 1) d / 2 - s ≤ 4 d - 4 + 4 g` obtained from the dual curve is impossible for `n = 8`,
`d > 0` and `4 g + s ≤ 4`. -/
theorem no_curve_collinear (d g s : ℝ) (hd : 0 < d) (h : 4 * g + s ≤ 4)
    (hineq : 9 * d / 2 - s ≤ 4 * d - 4 + 4 * g) : False := by
  linarith

end CrossDist
