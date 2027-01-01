/-
Classification of the graphs of Möbius transformations with at most four points in `Σ`
(Lemma 4.6 and Proposition 4.7 of the note).

Main statements (namespace `CrossDist`):

* `three_fixes_of_oddSet`: for `n ≥ 7` pairwise different anchors, a Möbius transformation `M`
  whose set `Σ` has at most four elements satisfies `M a_i = conj a_i` for three indices
  (Lemma 4.6);
* `exists_lineOrCircle_of_three_fixes`: a Möbius transformation with `M a_i = conj a_i` for
  three different anchors is `M_Γ` for a line or circle `Γ` of the real plane
  (Proposition 4.7(i), (ii));
* `moebius_classification`: for `n ≥ 7` pairwise different anchors, `|Σ| ≤ 4` holds for the graph
  of `M` if and only if `M = M_Γ` for a line or circle `Γ` to which the anchors are adapted.

This file imports Mathlib, `CrossDist/Moebius.lean` and `CrossDist/RealCircles.lean` only.
-/
import CrossDist.RealCircles

set_option autoImplicit false

open Polynomial
open scoped ComplexConjugate OnePoint

namespace CrossDist

private theorem mobCount_ordP1_infty (p q : ℂ[X]) :
    ordP1 p q ∞ = (q.natDegree : ℤ) - p.natDegree := rfl

private theorem mobCount_ordP1_coe (p q : ℂ[X]) (c : ℂ) :
    ordP1 p q (c : OnePoint ℂ) = (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c := rfl

private theorem mobCount_rootMultiplicity_C_mul {c : ℂ} (hc : c ≠ 0) (p : ℂ[X]) (x : ℂ) :
    (C c * p).rootMultiplicity x = p.rootMultiplicity x := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hp), rootMultiplicity_C, zero_add]

/-- Multiplying numerator and denominator by the same non-zero constant does not change the
orders. -/
private theorem mobCount_ordP1_C_mul {c : ℂ} (hc : c ≠ 0) (p q : ℂ[X]) (x : OnePoint ℂ) :
    ordP1 (C c * p) (C c * q) x = ordP1 p q x := by
  induction x using OnePoint.rec with
  | infty => rw [mobCount_ordP1_infty, mobCount_ordP1_infty, natDegree_C_mul hc, natDegree_C_mul hc]
  | coe z =>
    rw [mobCount_ordP1_coe, mobCount_ordP1_coe, mobCount_rootMultiplicity_C_mul hc,
      mobCount_rootMultiplicity_C_mul hc]

private theorem mobCount_eval_linear (u v x : ℂ) : (C u * X + C v).eval x = u * x + v := by
  simp

/-- The second factor of `numF` is not the zero polynomial. -/
private theorem mobCount_linear_ne_zero (M : Mob) (b : ℂ) :
    C (M.α - b * M.γ) * X + C (M.β - b * M.δ) ≠ 0 := by
  intro h
  have h1 : M.α - b * M.γ = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 1) h
    simpa using this
  have h0 : M.β - b * M.δ = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simpa using this
  exact M.det_ne_zero (by linear_combination M.δ * h1 - M.γ * h0)

section count_aux

variable {n : ℕ} (a : Fin n → ℂ)

private theorem mobCount_numF_ne_zero (M : Mob) (i : Fin n) : numF a M i ≠ 0 :=
  mul_ne_zero (X_sub_C_ne_zero _) (mobCount_linear_ne_zero M _)

/-- (A) An anchor which is neither fixed nor the pole of `M` is a point of odd order. -/
private theorem mobCount_coe_mem_oddSet (M : Mob) (i : Fin n) (hfix : ¬ Fixes a M i)
    (hden : M.γ * a i + M.δ ≠ 0) : ((a i : ℂ) : OnePoint ℂ) ∈ oddSet a M := by
  refine ⟨i, ?_⟩
  have h1 : (numF a M i).rootMultiplicity (a i) = 1 := by
    rw [numF, rootMultiplicity_mul (mobCount_numF_ne_zero a M i), rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero]
    rw [IsRoot.def, mobCount_eval_linear]
    intro h0
    apply hfix
    unfold Fixes
    linear_combination h0
  have h2 : (denF M).rootMultiplicity (a i) = 0 := by
    apply rootMultiplicity_eq_zero
    rw [IsRoot.def, denF, mobCount_eval_linear]
    exact hden
  rw [mobCount_ordP1_coe, h1, h2]
  exact ⟨0, by norm_num⟩

/-- (B) If `γ ≠ 0`, the point at infinity has odd order for `f_i` unless `α = conj a_i γ`. -/
private theorem mobCount_infty_mem_oddSet_of (M : Mob) (hγ : M.γ ≠ 0) (i : Fin n)
    (hi : M.α - conj (a i) * M.γ ≠ 0) : (∞ : OnePoint ℂ) ∈ oddSet a M := by
  refine ⟨i, ?_⟩
  have h1 : (numF a M i).natDegree = 2 := by
    rw [numF, natDegree_mul (X_sub_C_ne_zero _) (mobCount_linear_ne_zero M _), natDegree_X_sub_C,
      natDegree_linear hi]
  have h2 : (denF M).natDegree = 1 := by rw [denF, natDegree_linear hγ]
  rw [mobCount_ordP1_infty, h1, h2]
  exact ⟨-1, by norm_num⟩

/-- (B) If `γ ≠ 0` and there are at least two anchors, the point at infinity has odd order. -/
private theorem mobCount_infty_mem_oddSet (hn : 2 ≤ n) (ha : Function.Injective a) (M : Mob)
    (hγ : M.γ ≠ 0) : (∞ : OnePoint ℂ) ∈ oddSet a M := by
  by_cases h0 : M.α - conj (a ⟨0, by omega⟩) * M.γ = 0
  · apply mobCount_infty_mem_oddSet_of a M hγ ⟨1, by omega⟩
    intro h1
    have h2 : conj (a ⟨0, by omega⟩) = conj (a ⟨1, by omega⟩) :=
      mul_right_cancel₀ hγ (by linear_combination h1 - h0)
    have h3 := ha ((starRingEnd ℂ).injective h2)
    simp [Fin.ext_iff] at h3
  · exact mobCount_infty_mem_oddSet_of a M hγ _ h0

end count_aux

/-- A polynomial of degree at most two with three different roots is zero. -/
private theorem mobCount_quad_three_roots {u v w p₁ p₂ p₃ : ℂ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃)
    (h23 : p₂ ≠ p₃) (h1 : u * p₁ ^ 2 + v * p₁ + w = 0) (h2 : u * p₂ ^ 2 + v * p₂ + w = 0)
    (h3 : u * p₃ ^ 2 + v * p₃ + w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have e1 : u * (p₁ + p₂) + v = 0 := by
    have : (p₁ - p₂) * (u * (p₁ + p₂) + v) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have e2 : u * (p₁ + p₃) + v = 0 := by
    have : (p₁ - p₃) * (u * (p₁ + p₃) + v) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have hu : u = 0 := by
    have : (p₂ - p₃) * u = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
  have hv : v = 0 := by linear_combination e1 - (p₁ + p₂) * hu
  have hw : w = 0 := by linear_combination h1 - p₁ ^ 2 * hu - p₁ * hv
  exact ⟨hu, hv, hw⟩

/-- Two invertible matrices whose Möbius transformations agree at three different points are
proportional. (The values `q₁`, `q₂`, `q₃` are arbitrary; the equations are those of `Fixes`,
without division.) -/
private theorem mobCount_proportional_of_three (M M' : Mob) {p₁ p₂ p₃ q₁ q₂ q₃ : ℂ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h1 : M.α * p₁ + M.β = q₁ * (M.γ * p₁ + M.δ))
    (h2 : M.α * p₂ + M.β = q₂ * (M.γ * p₂ + M.δ))
    (h3 : M.α * p₃ + M.β = q₃ * (M.γ * p₃ + M.δ))
    (h1' : M'.α * p₁ + M'.β = q₁ * (M'.γ * p₁ + M'.δ))
    (h2' : M'.α * p₂ + M'.β = q₂ * (M'.γ * p₂ + M'.δ))
    (h3' : M'.α * p₃ + M'.β = q₃ * (M'.γ * p₃ + M'.δ)) :
    M.Proportional M' := by
  obtain ⟨hA, hB, hC⟩ := mobCount_quad_three_roots (u := M.α * M'.γ - M'.α * M.γ)
    (v := M.α * M'.δ + M.β * M'.γ - M'.α * M.δ - M'.β * M.γ) (w := M.β * M'.δ - M'.β * M.δ)
    h12 h13 h23
    (by linear_combination (M'.γ * p₁ + M'.δ) * h1 - (M.γ * p₁ + M.δ) * h1')
    (by linear_combination (M'.γ * p₂ + M'.δ) * h2 - (M.γ * p₂ + M.δ) * h2')
    (by linear_combination (M'.γ * p₃ + M'.δ) * h3 - (M.γ * p₃ + M.δ) * h3')
  by_cases hγ : M.γ = 0
  · have hαδ : M.α * M.δ ≠ 0 := by
      have := M.det_ne_zero
      rwa [hγ, mul_zero, sub_zero] at this
    have hα : M.α ≠ 0 := left_ne_zero_of_mul hαδ
    have hδ : M.δ ≠ 0 := right_ne_zero_of_mul hαδ
    have hγ' : M'.γ = 0 := by
      have : M.α * M'.γ = 0 := by linear_combination hA + M'.α * hγ
      exact (mul_eq_zero.mp this).resolve_left hα
    have hδ' : M'.δ ≠ 0 := by
      intro h0
      exact M'.det_ne_zero (by rw [hγ', h0]; ring)
    refine ⟨M'.δ / M.δ, div_ne_zero hδ' hδ, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hδ]
      linear_combination -hB + M.β * hγ' - M'.β * hγ
    · rw [div_mul_eq_mul_div, eq_div_iff hδ]
      linear_combination -hC
    · rw [hγ, hγ', mul_zero]
    · rw [div_mul_cancel₀ _ hδ]
  · have hx : M.γ * M'.δ - M'.γ * M.δ = 0 := by
      have h1 : (M.α * M.δ - M.β * M.γ) * (M.γ * M'.δ - M'.γ * M.δ) = 0 := by
        linear_combination M.δ * M.γ * hB - M.δ * M.δ * hA - M.γ * M.γ * hC
      exact (mul_eq_zero.mp h1).resolve_left M.det_ne_zero
    have hy : M.γ * M'.β - M'.γ * M.β = 0 := by
      have h1 : M.γ * (M.γ * M'.β - M'.γ * M.β) = 0 := by
        linear_combination M.α * hx - M.γ * hB + M.δ * hA
      exact (mul_eq_zero.mp h1).resolve_left hγ
    have hγ' : M'.γ ≠ 0 := by
      intro h0
      have hα' : M'.α = 0 := by
        have : M.γ * M'.α = 0 := by linear_combination -hA + M.α * h0
        exact (mul_eq_zero.mp this).resolve_left hγ
      exact M'.det_ne_zero (by rw [hα', h0]; ring)
    refine ⟨M'.γ / M.γ, div_ne_zero hγ' hγ, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hγ]
      linear_combination -hA
    · rw [div_mul_eq_mul_div, eq_div_iff hγ]
      linear_combination hy
    · rw [div_mul_cancel₀ _ hγ]
    · rw [div_mul_eq_mul_div, eq_div_iff hγ]
      linear_combination hx

/-- For `|l| = 1` there is `c ≠ 0` with `conj c * l = c` (a square root of `l` would do). -/
private theorem mobCount_exists_conj_mul_eq {l : ℂ} (h : l * conj l = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ conj c * l = c := by
  by_cases h1 : 1 + l = 0
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    have hl : l = -1 := by linear_combination h1
    rw [hl, Complex.conj_I]
    ring
  · refine ⟨1 + l, h1, ?_⟩
    rw [map_add, map_one]
    linear_combination h

section count

variable {n : ℕ} (a : Fin n → ℂ)

/-- The set `Σ` only depends on the Möbius transformation, not on the matrix. -/
theorem oddSet_eq_of_proportional {M N : Mob} (h : M.Proportional N) : oddSet a M = oddSet a N := by
  obtain ⟨c, hc, hα, hβ, hγ, hδ⟩ := h
  have hnum : ∀ i, numF a N i = C c * numF a M i := by
    intro i
    simp only [numF, hα, hβ, hγ, hδ, map_sub, map_mul]
    ring
  have hden : denF N = C c * denF M := by
    simp only [denF, hγ, hδ, map_mul]
    ring
  ext x
  simp only [oddSet, Set.mem_ofPred_eq, hnum, hden, mobCount_ordP1_C_mul hc]

/-- **Lemma 4.6 of the note.**  If `n ≥ 7` and at most four points of the projective line have
odd order for one of the functions `f_i` on the graph of `M`, then `M a_i = conj a_i` for at
least three anchors. -/
theorem three_fixes_of_oddSet (hn : 7 ≤ n) (ha : Function.Injective a) (M : Mob)
    (h : (oddSet a M).encard ≤ 4) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Fixes a M i ∧ Fixes a M j ∧ Fixes a M k := by
  classical
  have hγ_of : ∀ z : ℂ, M.γ * z + M.δ = 0 → M.γ ≠ 0 := by
    intro z hz h0
    have hδ : M.δ = 0 := by rw [h0, zero_mul, zero_add] at hz; exact hz
    exact M.det_ne_zero (by rw [h0, hδ]; ring)
  -- an injective map from the indices into the projective line: the anchor `a i`, or the point
  -- at infinity if `a i` is the pole of `M`
  set φ : Fin n → OnePoint ℂ :=
    fun i => if M.γ * a i + M.δ = 0 then ∞ else ((a i : ℂ) : OnePoint ℂ) with hφ
  have hφinj : Function.Injective φ := by
    intro i j hij
    simp only [hφ] at hij
    split_ifs at hij with h1 h2 h2
    · exact ha (mul_left_cancel₀ (hγ_of _ h1) (by linear_combination h1 - h2))
    · exact absurd hij (OnePoint.infty_ne_coe _)
    · exact absurd hij (OnePoint.coe_ne_infty _)
    · exact ha (OnePoint.coe_injective hij)
  set Fx : Finset (Fin n) := Finset.univ.filter (fun i => Fixes a M i) with hFx
  -- it maps the indices which are not fixed into the set of the points of odd order
  have hsub : ((Fxᶜ.image φ : Finset (OnePoint ℂ)) : Set (OnePoint ℂ)) ⊆ oddSet a M := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : ¬ Fixes a M i := by simpa [hFx] using hi
    simp only [hφ]
    split_ifs with h1
    · exact mobCount_infty_mem_oddSet a (by omega) ha M (hγ_of _ h1)
    · exact mobCount_coe_mem_oddSet a M i hi' h1
  have hcard := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hφinj, Finset.card_compl,
    Fintype.card_fin] at hcard
  have hcard' : n - Fx.card ≤ 4 := by exact_mod_cast hcard
  have h3 : 2 < Fx.card := by omega
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp h3
  exact ⟨i, j, k, hij, hik, hjk, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
    (Finset.mem_filter.mp hk).2⟩

/-- **Proposition 4.7(i) of the note.**  A Möbius transformation with `M a = conj a` at three
different points is `M_Γ` for the line or circle `Γ` through these points. -/
theorem exists_lineOrCircle_of_three_fixes (ha : Function.Injective a) (M : Mob) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : Fixes a M i) (hj : Fixes a M j)
    (hk : Fixes a M k) :
    ∃ Γ : LineOrCircle, M.Proportional Γ.toMob ∧
      a i ∈ Γ.carrier ∧ a j ∈ Γ.carrier ∧ a k ∈ Γ.carrier := by
  unfold Fixes at hi hj hk
  -- the conjugate matrix `M'` satisfies the same three equations
  have hdet' : -conj M.δ * -conj M.α - conj M.β * conj M.γ ≠ 0 := by
    intro h0
    apply M.det_ne_zero
    have h1 := congrArg conj h0
    simp only [map_sub, map_mul, map_neg, Complex.conj_conj, map_zero] at h1
    linear_combination h1
  have hconj : ∀ p : ℂ, M.α * p + M.β = conj p * (M.γ * p + M.δ) →
      -conj M.δ * p + conj M.β = conj p * (conj M.γ * p + -conj M.α) := by
    intro p hp
    have h1 := congrArg conj hp
    simp only [map_add, map_mul, Complex.conj_conj] at h1
    linear_combination h1
  -- hence `M' = l M`
  obtain ⟨l, -, hlα, hlβ, hlγ, hlδ⟩ := mobCount_proportional_of_three M
    ⟨-conj M.δ, conj M.β, conj M.γ, -conj M.α, hdet'⟩ (ha.ne hij) (ha.ne hik) (ha.ne hjk)
    hi hj hk (hconj _ hi) (hconj _ hj) (hconj _ hk)
  change -conj M.δ = l * M.α at hlα
  change conj M.β = l * M.β at hlβ
  change conj M.γ = l * M.γ at hlγ
  change -conj M.α = l * M.δ at hlδ
  -- `|l| = 1`
  have hll : l * conj l = 1 := by
    have hα : (l * conj l - 1) * M.α = 0 := by
      have h1 := congrArg conj hlδ
      simp only [map_neg, map_mul, Complex.conj_conj] at h1
      linear_combination h1 - conj l * hlα
    have hβ : (l * conj l - 1) * M.β = 0 := by
      have h1 := congrArg conj hlβ
      simp only [map_mul, Complex.conj_conj] at h1
      linear_combination -h1 - conj l * hlβ
    have h1 : (l * conj l - 1) * (M.α * M.δ - M.β * M.γ) = 0 := by
      linear_combination M.δ * hα - M.γ * hβ
    have h2 := (mul_eq_zero.mp h1).resolve_right M.det_ne_zero
    linear_combination h2
  -- normalise: `c M` has the shape of `LineOrCircle.toMob`
  obtain ⟨c, hc, hcl⟩ := mobCount_exists_conj_mul_eq hll
  obtain ⟨c₃, hc3⟩ : ∃ r : ℝ, (r : ℂ) = c * M.γ :=
    ⟨_, Complex.conj_eq_iff_re.mp (by rw [map_mul, hlγ]; linear_combination M.γ * hcl)⟩
  obtain ⟨c₀, hc0⟩ : ∃ r : ℝ, (r : ℂ) = -(c * M.β) :=
    ⟨_, Complex.conj_eq_iff_re.mp (by
      rw [map_neg, map_mul, hlβ]; linear_combination -M.β * hcl)⟩
  obtain ⟨B, hBdef, hB⟩ : ∃ B : ℂ, B = c * M.δ ∧ conj B = -(c * M.α) :=
    ⟨_, rfl, by rw [map_mul]; linear_combination -conj c * hlα - M.α * hcl⟩
  -- the equation `M p = conj p` is the equation of the line or circle
  have key : ∀ p : ℂ, M.α * p + M.β = conj p * (M.γ * p + M.δ) →
      c₃ * Complex.normSq p + 2 * (conj B * p).re + c₀ = 0 := by
    intro p hp
    have h1 : ((c₃ * Complex.normSq p + 2 * (conj B * p).re + c₀ : ℝ) : ℂ) = 0 := by
      have h2 : ((2 * (conj B * p).re : ℝ) : ℂ) = conj B * p + B * conj p := by
        rw [← Complex.add_conj, map_mul, Complex.conj_conj]
      rw [Complex.ofReal_add, Complex.ofReal_add, h2, Complex.ofReal_mul, hc3, hc0,
        ← Complex.mul_conj, hB, hBdef]
      linear_combination -c * hp
    exact_mod_cast h1
  -- non-degeneracy
  have hnd : c₃ * c₀ < Complex.normSq B := by
    refine lt_of_le_of_ne ?_ ?_
    · have h1 := Complex.normSq_nonneg ((c₃ : ℂ) * a i + B)
      have h2 : Complex.normSq ((c₃ : ℂ) * a i + B) =
          c₃ * (c₃ * Complex.normSq (a i) + 2 * (conj B * a i).re + c₀)
            + Complex.normSq B - c₃ * c₀ := by
        rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc (c₃ : ℂ),
          Complex.re_ofReal_mul, mul_comm (a i)]
        ring
      rw [key _ hi] at h2
      linarith
    · intro heq
      have h1 : ((c₃ * c₀ : ℝ) : ℂ) = (Complex.normSq B : ℂ) := by rw [heq]
      rw [Complex.ofReal_mul, hc3, hc0, ← Complex.mul_conj, hB, hBdef] at h1
      have h2 : c * c * (M.α * M.δ - M.β * M.γ) = 0 := by linear_combination h1
      exact M.det_ne_zero ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc hc))
  refine ⟨⟨c₃, c₀, B, hnd⟩, ⟨c, hc, ?_, ?_, ?_, ?_⟩, key _ hi, key _ hj, key _ hk⟩
  · change -conj B = c * M.α
    rw [hB]; ring
  · change -(c₀ : ℂ) = c * M.β
    rw [hc0]; ring
  · exact hc3
  · exact hBdef

end count

/-- **Lemma 4.6 and Proposition 4.7 of the note, combined.**  Let `a` be `n ≥ 7` pairwise
different points of the plane.  For the graph `w = M z` of a Möbius transformation the functions
`f_i = (z - a_i) (w - conj a_i)` have odd order at no more than four points if and only if the
graph is the complexification of a line or circle to which the set of anchors is adapted. -/
theorem moebius_classification {n : ℕ} (a : Fin n → ℂ) (hn : 7 ≤ n) (ha : Function.Injective a)
    (M : Mob) :
    (oddSet a M).encard ≤ 4 ↔
      ∃ Γ : LineOrCircle, M.Proportional Γ.toMob ∧ Γ.Adapted (Set.range a) := by
  constructor
  · intro h
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := three_fixes_of_oddSet a hn ha M h
    obtain ⟨Γ, hΓ, -⟩ := exists_lineOrCircle_of_three_fixes a ha M hij hik hjk hi hj hk
    refine ⟨Γ, hΓ, ?_⟩
    rw [← oddSet_toMob_encard_le_four_iff, ← oddSet_eq_of_proportional a hΓ]
    exact h
  · rintro ⟨Γ, hΓ, hA⟩
    rw [oddSet_eq_of_proportional a hΓ]
    exact (oddSet_toMob_encard_le_four_iff a Γ).mpr hA

end CrossDist

