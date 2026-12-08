/-
The distance variety of finitely many points of the plane.

For anchors `(u i, v i)`, `i : Fin n`, the set `distSet u v ⊆ ℂ^n` consists of all vectors `r`
for which some point `(x, y)` of the complex plane satisfies
`r i ^ 2 = (x - u i) ^ 2 + (y - v i) ^ 2` for all `i`.  If three of the anchors are not collinear,
then `x` and `y` are polynomials of degree `2` in `r` (trilateration), and `distSet u v` is the
common zero set of `n` polynomials of degree at most `4`.  The same holds for the part
`curveSet u v c₀ c₁ c₂ c₃` of the distance variety lying over the line or circle
`c₃ (x² + y²) + c₁ x + c₂ y + c₀ = 0`, with one more equation of degree at most `4`.
-/
import CrossDist.Instantiate

set_option autoImplicit false

open MvPolynomial
open UniformBombieriLang UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

namespace CrossDist

variable {n : ℕ}

/-- The complex distance vectors of the anchors `(u i, v i)`. -/
def distSet (u v : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {r | ∃ x y : ℂ, ∀ i, r i ^ 2 = (x - u i) ^ 2 + (y - v i) ^ 2}

section equations

variable (u v : Fin n → ℂ) (i₀ i₁ i₂ : Fin n)

/-- Twice the signed area of the triangle formed by the anchors `i₀`, `i₁`, `i₂`. -/
def area2 : ℂ := (u i₀ - u i₁) * (v i₀ - v i₂) - (v i₀ - v i₁) * (u i₀ - u i₂)

/-- `r i₀ ^ 2 - r j ^ 2` minus its constant term. -/
noncomputable def polS (j : Fin n) : MvPolynomial (Fin n) ℂ :=
  X i₀ ^ 2 - X j ^ 2 - C (u i₀ ^ 2 + v i₀ ^ 2 - u j ^ 2 - v j ^ 2)

/-- The first coordinate of the point, as a polynomial in the distances. -/
noncomputable def polX : MvPolynomial (Fin n) ℂ :=
  C ((2 * area2 u v i₀ i₁ i₂)⁻¹) *
    (C (v i₀ - v i₁) * polS u v i₀ i₂ - C (v i₀ - v i₂) * polS u v i₀ i₁)

/-- The second coordinate of the point, as a polynomial in the distances. -/
noncomputable def polY : MvPolynomial (Fin n) ℂ :=
  C ((2 * area2 u v i₀ i₁ i₂)⁻¹) *
    (C (u i₀ - u i₂) * polS u v i₀ i₁ - C (u i₀ - u i₁) * polS u v i₀ i₂)

/-- The equation of the distance variety belonging to the anchor `i`. -/
noncomputable def polEq (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  X i ^ 2 - ((polX u v i₀ i₁ i₂ - C (u i)) ^ 2 + (polY u v i₀ i₁ i₂ - C (v i)) ^ 2)

theorem totalDegree_C_mul_le (a : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem totalDegree_polS_le (j : Fin n) : (polS u v i₀ j).totalDegree ≤ 2 := by
  unfold polS
  refine (totalDegree_sub_C_le _ _).trans ?_
  refine (totalDegree_sub _ _).trans ?_
  simp [totalDegree_X_pow]

theorem totalDegree_polX_le : (polX u v i₀ i₁ i₂).totalDegree ≤ 2 := by
  unfold polX
  refine (totalDegree_C_mul_le _ _).trans ?_
  refine (totalDegree_sub _ _).trans ?_
  exact max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_polS_le u v i₀ i₂))
    ((totalDegree_C_mul_le _ _).trans (totalDegree_polS_le u v i₀ i₁))

theorem totalDegree_polY_le : (polY u v i₀ i₁ i₂).totalDegree ≤ 2 := by
  unfold polY
  refine (totalDegree_C_mul_le _ _).trans ?_
  refine (totalDegree_sub _ _).trans ?_
  exact max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_polS_le u v i₀ i₁))
    ((totalDegree_C_mul_le _ _).trans (totalDegree_polS_le u v i₀ i₂))

theorem totalDegree_sq_sub_C_le (p : MvPolynomial (Fin n) ℂ) (c : ℂ) (hp : p.totalDegree ≤ 2) :
    ((p - C c) ^ 2).totalDegree ≤ 4 := by
  refine (totalDegree_pow _ _).trans ?_
  have := (totalDegree_sub_C_le p c).trans hp
  omega

theorem totalDegree_polEq_le (i : Fin n) : (polEq u v i₀ i₁ i₂ i).totalDegree ≤ 4 := by
  unfold polEq
  refine (totalDegree_sub _ _).trans ?_
  refine max_le ?_ ?_
  · simp [totalDegree_X_pow]
  · refine (totalDegree_add _ _).trans ?_
    exact max_le (totalDegree_sq_sub_C_le _ _ (totalDegree_polX_le u v i₀ i₁ i₂))
      (totalDegree_sq_sub_C_le _ _ (totalDegree_polY_le u v i₀ i₁ i₂))

theorem eval_polS (r : Fin n → ℂ) (j : Fin n) :
    eval r (polS u v i₀ j) = r i₀ ^ 2 - r j ^ 2 - (u i₀ ^ 2 + v i₀ ^ 2 - u j ^ 2 - v j ^ 2) := by
  simp [polS]

theorem eval_polEq (r : Fin n → ℂ) (i : Fin n) :
    eval r (polEq u v i₀ i₁ i₂ i) = r i ^ 2 -
      ((eval r (polX u v i₀ i₁ i₂) - u i) ^ 2 + (eval r (polY u v i₀ i₁ i₂) - v i) ^ 2) := by
  simp [polEq]

/-- Trilateration: on the distance variety the point is recovered from the distances. -/
theorem eval_polX_polY (h : area2 u v i₀ i₁ i₂ ≠ 0) (r : Fin n → ℂ) (x y : ℂ)
    (hxy : ∀ i, r i ^ 2 = (x - u i) ^ 2 + (y - v i) ^ 2) :
    eval r (polX u v i₀ i₁ i₂) = x ∧ eval r (polY u v i₀ i₁ i₂) = y := by
  have h2 : (2 * area2 u v i₀ i₁ i₂) ≠ 0 := mul_ne_zero two_ne_zero h
  constructor
  · simp only [polX, map_mul, map_sub, eval_C, eval_polS]
    rw [hxy i₀, hxy i₁, hxy i₂, inv_mul_eq_iff_eq_mul₀ h2]
    unfold area2
    ring
  · simp only [polY, map_mul, map_sub, eval_C, eval_polS]
    rw [hxy i₀, hxy i₁, hxy i₂, inv_mul_eq_iff_eq_mul₀ h2]
    unfold area2
    ring

theorem mem_distSet_iff (h : area2 u v i₀ i₁ i₂ ≠ 0) (r : Fin n → ℂ) :
    r ∈ distSet u v ↔ ∀ i, eval r (polEq u v i₀ i₁ i₂ i) = 0 := by
  constructor
  · rintro ⟨x, y, hxy⟩ i
    obtain ⟨hx, hy⟩ := eval_polX_polY u v i₀ i₁ i₂ h r x y hxy
    rw [eval_polEq, hx, hy, hxy i, sub_self]
  · intro hr
    refine ⟨eval r (polX u v i₀ i₁ i₂), eval r (polY u v i₀ i₁ i₂), fun i => ?_⟩
    have := hr i
    rw [eval_polEq] at this
    exact sub_eq_zero.mp this

/-- If three anchors are not collinear, the distance variety is the common zero set of
polynomials of degree at most `4`. -/
theorem distSet_cutOut (h : area2 u v i₀ i₁ i₂ ≠ 0) : CutOutInWeight 4 (distSet u v) := by
  refine ⟨Set.range (polEq u v i₀ i₁ i₂), ?_, ?_⟩
  · rintro A ⟨i, rfl⟩
    exact totalDegree_polEq_le u v i₀ i₁ i₂ i
  · ext r
    rw [mem_distSet_iff u v i₀ i₁ i₂ h]
    simp

/-- The part of the distance variety lying over the curve
`c₃ (x ^ 2 + y ^ 2) + c₁ x + c₂ y + c₀ = 0` (a line if `c₃ = 0`, a circle otherwise). -/
def curveSet (c₀ c₁ c₂ c₃ : ℂ) : Set (Fin n → ℂ) :=
  {r | ∃ x y : ℂ, (∀ i, r i ^ 2 = (x - u i) ^ 2 + (y - v i) ^ 2) ∧
    c₃ * (x ^ 2 + y ^ 2) + c₁ * x + c₂ * y + c₀ = 0}

/-- The equation of the line or circle, as a polynomial in the distances. -/
noncomputable def polCurve (c₀ c₁ c₂ c₃ : ℂ) : MvPolynomial (Fin n) ℂ :=
  C c₃ * (polX u v i₀ i₁ i₂ ^ 2 + polY u v i₀ i₁ i₂ ^ 2) + C c₁ * polX u v i₀ i₁ i₂ +
    C c₂ * polY u v i₀ i₁ i₂ + C c₀

theorem totalDegree_polCurve_le (c₀ c₁ c₂ c₃ : ℂ) :
    (polCurve u v i₀ i₁ i₂ c₀ c₁ c₂ c₃).totalDegree ≤ 4 := by
  unfold polCurve
  have hX := totalDegree_polX_le u v i₀ i₁ i₂
  have hY := totalDegree_polY_le u v i₀ i₁ i₂
  have hX2 : (polX u v i₀ i₁ i₂ ^ 2).totalDegree ≤ 4 := (totalDegree_pow _ _).trans (by omega)
  have hY2 : (polY u v i₀ i₁ i₂ ^ 2).totalDegree ≤ 4 := (totalDegree_pow _ _).trans (by omega)
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (max_le hX2 hY2))
    · exact (totalDegree_C_mul_le _ _).trans (hX.trans (by norm_num))
  · exact (totalDegree_C_mul_le _ _).trans (hY.trans (by norm_num))

theorem eval_polCurve (c₀ c₁ c₂ c₃ : ℂ) (r : Fin n → ℂ) :
    eval r (polCurve u v i₀ i₁ i₂ c₀ c₁ c₂ c₃) =
      c₃ * (eval r (polX u v i₀ i₁ i₂) ^ 2 + eval r (polY u v i₀ i₁ i₂) ^ 2) +
        c₁ * eval r (polX u v i₀ i₁ i₂) + c₂ * eval r (polY u v i₀ i₁ i₂) + c₀ := by
  simp [polCurve]

theorem mem_curveSet_iff (h : area2 u v i₀ i₁ i₂ ≠ 0) (c₀ c₁ c₂ c₃ : ℂ) (r : Fin n → ℂ) :
    r ∈ curveSet u v c₀ c₁ c₂ c₃ ↔
      eval r (polCurve u v i₀ i₁ i₂ c₀ c₁ c₂ c₃) = 0 ∧ ∀ i, eval r (polEq u v i₀ i₁ i₂ i) = 0 := by
  constructor
  · rintro ⟨x, y, hxy, hc⟩
    obtain ⟨hx, hy⟩ := eval_polX_polY u v i₀ i₁ i₂ h r x y hxy
    refine ⟨?_, (mem_distSet_iff u v i₀ i₁ i₂ h r).mp ⟨x, y, hxy⟩⟩
    rw [eval_polCurve, hx, hy]
    exact hc
  · rintro ⟨hc, hr⟩
    refine ⟨eval r (polX u v i₀ i₁ i₂), eval r (polY u v i₀ i₁ i₂), fun i => ?_, ?_⟩
    · have := hr i
      rw [eval_polEq] at this
      exact sub_eq_zero.mp this
    · rw [eval_polCurve] at hc
      exact hc

/-- If three anchors are not collinear, the part of the distance variety over a line or circle is
the common zero set of polynomials of degree at most `4`. -/
theorem curveSet_cutOut (h : area2 u v i₀ i₁ i₂ ≠ 0) (c₀ c₁ c₂ c₃ : ℂ) :
    CutOutInWeight 4 (curveSet u v c₀ c₁ c₂ c₃) := by
  refine ⟨insert (polCurve u v i₀ i₁ i₂ c₀ c₁ c₂ c₃) (Set.range (polEq u v i₀ i₁ i₂)), ?_, ?_⟩
  · rintro A (rfl | ⟨i, rfl⟩)
    · exact totalDegree_polCurve_le u v i₀ i₁ i₂ c₀ c₁ c₂ c₃
    · exact totalDegree_polEq_le u v i₀ i₁ i₂ i
  · ext r
    rw [mem_curveSet_iff u v i₀ i₁ i₂ h]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_insert, Set.forall_mem_range]

end equations

theorem cutOutInWeight_mono {N δ δ' : ℕ} {X : Set (Fin N → ℂ)} (h : CutOutInWeight δ X)
    (hδ : δ ≤ δ') : CutOutInWeight δ' X := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨T, fun A hA => (hT A hA).trans hδ, rfl⟩

section real

variable (a b : Fin n → ℝ)

/-- The vector of Euclidean distances from the real point `P` to the anchors `(a i, b i)`. -/
noncomputable def distVec (P : ℝ × ℝ) : Fin n → ℂ :=
  fun i => ((Real.sqrt ((P.1 - a i) ^ 2 + (P.2 - b i) ^ 2) : ℝ) : ℂ)

/-- The points of the real plane at rational distance from every anchor. -/
def ratDistPoints : Set (ℝ × ℝ) :=
  {P | ∀ i, ∃ q : ℚ, Real.sqrt ((P.1 - a i) ^ 2 + (P.2 - b i) ^ 2) = (q : ℝ)}

theorem distVec_mem_distSet (P : ℝ × ℝ) :
    distVec a b P ∈ distSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) := by
  refine ⟨(P.1 : ℂ), (P.2 : ℂ), fun i => ?_⟩
  have h0 : (0 : ℝ) ≤ (P.1 - a i) ^ 2 + (P.2 - b i) ^ 2 := by positivity
  simp only [distVec]
  rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
  push_cast
  ring

theorem distVec_mem_ratPoints {P : ℝ × ℝ} (hP : P ∈ ratDistPoints a b) :
    distVec a b P ∈ ratPoints (distSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))) := by
  refine ⟨distVec_mem_distSet a b P, fun i => ?_⟩
  obtain ⟨q, hq⟩ := hP i
  exact ⟨q, by simp [distVec, hq]⟩

/-- Trilateration over the reals: a point is determined by its distances to three anchors that
are not collinear. -/
theorem distVec_injective (i₀ i₁ i₂ : Fin n)
    (h : (a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) ≠ 0) :
    Function.Injective (distVec a b) := by
  intro P Q hPQ
  have key : ∀ i, (P.1 - a i) ^ 2 + (P.2 - b i) ^ 2 = (Q.1 - a i) ^ 2 + (Q.2 - b i) ^ 2 := by
    intro i
    have h1 := congrFun hPQ i
    simp only [distVec] at h1
    have h2 := Complex.ofReal_injective h1
    have hP0 : (0 : ℝ) ≤ (P.1 - a i) ^ 2 + (P.2 - b i) ^ 2 := by positivity
    have hQ0 : (0 : ℝ) ≤ (Q.1 - a i) ^ 2 + (Q.2 - b i) ^ 2 := by positivity
    exact (Real.sqrt_inj hP0 hQ0).mp h2
  have e0 := key i₀
  have e1 := key i₁
  have e2 := key i₂
  have l1 : (a i₀ - a i₁) * (P.1 - Q.1) + (b i₀ - b i₁) * (P.2 - Q.2) = 0 := by
    linear_combination (-1 / 2 : ℝ) * e0 + (1 / 2 : ℝ) * e1
  have l2 : (a i₀ - a i₂) * (P.1 - Q.1) + (b i₀ - b i₂) * (P.2 - Q.2) = 0 := by
    linear_combination (-1 / 2 : ℝ) * e0 + (1 / 2 : ℝ) * e2
  have hx : ((a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂)) * (P.1 - Q.1) = 0 := by
    linear_combination (b i₀ - b i₂) * l1 - (b i₀ - b i₁) * l2
  have hy : ((a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂)) * (P.2 - Q.2) = 0 := by
    linear_combination (a i₀ - a i₁) * l2 - (a i₀ - a i₂) * l1
  have hx' : P.1 - Q.1 = 0 := (mul_eq_zero.mp hx).resolve_left h
  have hy' : P.2 - Q.2 = 0 := (mul_eq_zero.mp hy).resolve_left h
  exact Prod.ext (sub_eq_zero.mp hx') (sub_eq_zero.mp hy')

/-- **Consequence of the announced statement for distance varieties.**  Let `n ≤ σ` and `4 ≤ σ`,
and let three of the `n` anchors be non-collinear.  Then there are at most `ack 23 (σ + 1)`
irreducible closed subsets `Z` of the distance variety, none of which dominates a
positive-dimensional variety of general type, such that the distance vector of every point of
the plane at rational distance from all anchors lies in one of the sets `Z`. -/
theorem cover_of_ratDistPoints (hst : UniformBombieriLang.Statement) {σ : ℕ} (hn : n ≤ σ)
    (hσ : 4 ≤ σ) (i₀ i₁ i₂ : Fin n)
    (h : (a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) ≠ 0) :
    ∃ 𝒵 : Set (Set (Fin n → ℂ)), 𝒵.encard ≤ (ack 23 (σ + 1) : ℕ) ∧
      (∀ P ∈ ratDistPoints a b, ∃ Z ∈ 𝒵, distVec a b P ∈ Z) ∧
      ∀ Z ∈ 𝒵, Irred (distSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))) Z ∧
        ∀ e, ¬ Dominates e Z := by
  have harea : area2 (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) i₀ i₁ i₂ ≠ 0 := by
    unfold area2
    intro h0
    apply h
    have : (((a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) : ℝ) : ℂ) = 0 := by
      push_cast
      exact h0
    exact_mod_cast this
  have hcut : CutOutInWeight σ (distSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))) :=
    cutOutInWeight_mono (distSet_cutOut _ _ i₀ i₁ i₂ harea) hσ
  obtain ⟨𝒵, hcard, hcov, hZ⟩ := rational_cover hst hn (by omega) _ hcut
  refine ⟨𝒵, hcard, fun P hP => ?_, fun Z hZ' => ⟨(hZ Z hZ').1, (hZ Z hZ').2.2⟩⟩
  obtain ⟨Z, hZm, hPZ⟩ := hcov (distVec_mem_ratPoints a b hP)
  exact ⟨Z, hZm, hPZ⟩

theorem distVec_sq (P : ℝ × ℝ) (i : Fin n) :
    distVec a b P i ^ 2 = ((P.1 : ℂ) - (a i : ℂ)) ^ 2 + ((P.2 : ℂ) - (b i : ℂ)) ^ 2 := by
  have h0 : (0 : ℝ) ≤ (P.1 - a i) ^ 2 + (P.2 - b i) ^ 2 := by positivity
  simp only [distVec]
  rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
  push_cast
  ring

/-- The real points of the line or circle `c₃ (x ^ 2 + y ^ 2) + c₁ x + c₂ y + c₀ = 0`. -/
def onCurve (c₀ c₁ c₂ c₃ : ℝ) : Set (ℝ × ℝ) :=
  {P | c₃ * (P.1 ^ 2 + P.2 ^ 2) + c₁ * P.1 + c₂ * P.2 + c₀ = 0}

theorem distVec_mem_curveSet {c₀ c₁ c₂ c₃ : ℝ} {P : ℝ × ℝ} (hP : P ∈ onCurve c₀ c₁ c₂ c₃) :
    distVec a b P ∈ curveSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
      (c₀ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ) := by
  refine ⟨(P.1 : ℂ), (P.2 : ℂ), fun i => distVec_sq a b P i, ?_⟩
  have h1 : c₃ * (P.1 ^ 2 + P.2 ^ 2) + c₁ * P.1 + c₂ * P.2 + c₀ = 0 := hP
  have h2 : ((c₃ * (P.1 ^ 2 + P.2 ^ 2) + c₁ * P.1 + c₂ * P.2 + c₀ : ℝ) : ℂ) = 0 := by
    rw [h1]
    simp
  push_cast at h2
  exact h2

/-- **Consequence of the announced statement for a line or circle.**  The distance vectors of the
points of a given line or circle at rational distance from all anchors (three of which are not
collinear) are covered by at most `ack 23 (σ + 1)` irreducible closed subsets of the part of the
distance variety over that line or circle, none of which dominates a positive-dimensional variety
of general type. -/
theorem cover_on_curve (hst : UniformBombieriLang.Statement) {σ : ℕ} (hn : n ≤ σ)
    (hσ : 4 ≤ σ) (i₀ i₁ i₂ : Fin n)
    (h : (a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) :
    ∃ 𝒵 : Set (Set (Fin n → ℂ)), 𝒵.encard ≤ (ack 23 (σ + 1) : ℕ) ∧
      (∀ P ∈ ratDistPoints a b ∩ onCurve c₀ c₁ c₂ c₃, ∃ Z ∈ 𝒵, distVec a b P ∈ Z) ∧
      ∀ Z ∈ 𝒵, Irred (curveSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
          (c₀ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ)) Z ∧ ∀ e, ¬ Dominates e Z := by
  have harea : area2 (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) i₀ i₁ i₂ ≠ 0 := by
    unfold area2
    intro h0
    apply h
    have : (((a i₀ - a i₁) * (b i₀ - b i₂) - (b i₀ - b i₁) * (a i₀ - a i₂) : ℝ) : ℂ) = 0 := by
      push_cast
      exact h0
    exact_mod_cast this
  have hcut : CutOutInWeight σ (curveSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
      (c₀ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ)) :=
    cutOutInWeight_mono (curveSet_cutOut _ _ i₀ i₁ i₂ harea _ _ _ _) hσ
  obtain ⟨𝒵, hcard, hcov, hZ⟩ := rational_cover hst hn (by omega) _ hcut
  refine ⟨𝒵, hcard, fun P hP => ?_, fun Z hZ' => ⟨(hZ Z hZ').1, (hZ Z hZ').2.2⟩⟩
  have hmem : distVec a b P ∈ ratPoints (curveSet (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
      (c₀ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ)) :=
    ⟨distVec_mem_curveSet a b hP.2, (distVec_mem_ratPoints a b hP.1).2⟩
  obtain ⟨Z, hZm, hPZ⟩ := hcov hmem
  exact ⟨Z, hZm, hPZ⟩

end real

end CrossDist
