import DistanceFields.Pencil
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial Matrix
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rational vector over a `ℚ`-algebra. -/
def castV (k : Type*) [CommRing k] [Algebra ℚ k] (x : ι → ℚ) : ι → k := fun i => algebraMap ℚ k (x i)

theorem castV_real (x : ι → ℚ) : castV ℝ x = liftQ x := by
  funext i; simp [castV, liftQ]

theorem gk_eq (d₀ d₁ y : ι → ℚ) {k : Type*} [CommRing k] [Algebra ℚ k] (τ : k) :
    gk d₀ d₁ y τ = gk d₀ d₁ 0 τ + castV k y := by
  funext i; simp [gk, castV]; ring

/-- Pure matrix algebra behind the bordered kernel vector. -/
theorem kernel_of_identities {k : Type*} [Field k] {G H : Matrix ι ι k} {e d y : ι → k} {qc qy : k}
    (hGH : G * H = 1) (hHs : Hᵀ = H) (he : G *ᵥ e = d) (hc : d ⬝ᵥ e = qc)
    (hy : y ⬝ᵥ H *ᵥ y + 2 * y ⬝ᵥ e = qy) :
    G *ᵥ (e + H *ᵥ y) = d + y ∧ (d + y) ⬝ᵥ (e + H *ᵥ y) = qc + qy := by
  have hHG : H * G = 1 := mul_eq_one_comm.mp hGH
  constructor
  · rw [mulVec_add, he, mulVec_mulVec, hGH, one_mulVec]
  · have h1 : d ⬝ᵥ H *ᵥ y = y ⬝ᵥ e := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hHs, ← he, mulVec_mulVec, hHG, one_mulVec,
        dotProduct_comm]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hc, h1, ← hy]
    ring

section L
variable {k : Type*} [Field k] [Algebra ℚ k] (L : ℝ →ₗ[ℚ] k)

theorem L_term {t : ℝ} {τ : k} (q₀ q₁ : ℚ) (v : ℝ) (hv : L (t * v) = τ * L v) :
    L ((algebraMap ℚ ℝ q₀ + t * algebraMap ℚ ℝ q₁) * v) =
      (algebraMap ℚ k q₀ + τ * algebraMap ℚ k q₁) * L v := by
  have h : (algebraMap ℚ ℝ q₀ + t * algebraMap ℚ ℝ q₁) * v = (q₀ : ℝ) * v + (q₁ : ℝ) * (t * v) := by
    simp; ring
  rw [h, map_add, lin_rat, lin_rat, hv, Algebra.smul_def, Algebra.smul_def]
  ring

theorem L_rat (q : ℚ) : L (q : ℝ) = algebraMap ℚ k q * L 1 := by
  have := lin_rat L q 1
  rwa [mul_one, Algebra.smul_def] at this

/-- A `ℚ`-linear map applied to a quadratic expression with rational point. -/
theorem L_quad (M : Matrix ι ι ℝ) (b : ι → ℝ) (x : ι → ℚ) (c : ℚ) :
    L (liftQ x ⬝ᵥ M *ᵥ liftQ x + (c : ℝ) * liftQ x ⬝ᵥ b) =
      castV k x ⬝ᵥ (M.map L) *ᵥ castV k x + algebraMap ℚ k c * castV k x ⬝ᵥ (fun i => L (b i)) := by
  simp only [dotProduct, mulVec, liftQ, castV, Finset.mul_sum, map_add, map_sum, Matrix.map_apply]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [lin_rat, lin_rat', Algebra.smul_def, Algebra.smul_def]
    ring
  · apply Finset.sum_congr rfl; intro i _
    rw [lin_rat, lin_rat, Algebra.smul_def, Algebra.smul_def]

/-- **Transfer.** A `ℚ`-linear map that turns multiplication by `t` into multiplication by `τ`
on the entries of `H` and `e` carries the defining identities to the parameter `τ`. -/
theorem transfer (G₀ G₁ : Matrix ι ι ℚ) (d₀ d₁ : ι → ℚ) {t : ℝ} {H : Matrix ι ι ℝ} {e : ι → ℝ}
    (hGH : pen G₀ G₁ t * H = 1) (he : pen G₀ G₁ t *ᵥ e = gk d₀ d₁ 0 t) {τ : k}
    (r1 : L t = τ * L 1) (rH : ∀ i j, L (t * H i j) = τ * L (H i j))
    (re : ∀ i, L (t * e i) = τ * L (e i)) :
    pen G₀ G₁ τ * H.map L = L 1 • 1 ∧
      pen G₀ G₁ τ *ᵥ (fun i => L (e i)) = L 1 • gk d₀ d₁ 0 τ ∧
      ∀ qc : ℚ, gk d₀ d₁ 0 t ⬝ᵥ e = qc →
        gk d₀ d₁ 0 τ ⬝ᵥ (fun i => L (e i)) = L 1 * algebraMap ℚ k qc := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := congrArg L (congrFun (congrFun hGH i) j)
    simp only [mul_apply, pen, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum] at h ⊢
    have h1 : L ((1 : Matrix ι ι ℝ) i j) = L 1 * (1 : Matrix ι ι k) i j := by
      rcases eq_or_ne i j with rfl | hij
      · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero, mul_zero]
    rw [h1] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro l _
    exact (L_term L _ _ _ (rH l j)).symm
  · funext i
    have h := congrArg L (congrFun he i)
    simp only [mulVec, dotProduct, pen, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_sum, gk, Pi.zero_apply, add_zero, Pi.smul_apply] at h ⊢
    have h1 : L (algebraMap ℚ ℝ (d₀ i) + t * algebraMap ℚ ℝ (d₁ i)) =
        L 1 * (algebraMap ℚ k (d₀ i) + τ * algebraMap ℚ k (d₁ i)) := by
      have := L_term L (d₀ i) (d₁ i) 1 (by rw [mul_one, r1])
      rw [mul_one] at this
      rw [this]; ring
    rw [h1] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro l _
    exact (L_term L _ _ _ (re l)).symm
  · intro qc hc
    have h := congrArg L hc
    simp only [dotProduct, gk, Pi.zero_apply, add_zero, map_sum] at h ⊢
    rw [show L ((qc : ℚ) : ℝ) = algebraMap ℚ k qc * L 1 from L_rat L qc] at h
    rw [mul_comm (L 1), ← h]
    apply Finset.sum_congr rfl; intro l _
    exact (L_term L _ _ _ (re l)).symm

/-- The bordered kernel vector at the transferred parameter. -/
theorem transfer_kernel (G₀ G₁ : Matrix ι ι ℚ) (d₀ d₁ : ι → ℚ) {t : ℝ} {H : Matrix ι ι ℝ}
    {e : ι → ℝ} (hGH : pen G₀ G₁ t * H = 1) (hHs : Hᵀ = H)
    (he : pen G₀ G₁ t *ᵥ e = gk d₀ d₁ 0 t) {τ : k} (h1 : L 1 = 1)
    (r1 : L t = τ) (rH : ∀ i j, L (t * H i j) = τ * L (H i j))
    (re : ∀ i, L (t * e i) = τ * L (e i)) {qc : ℚ} (hc : gk d₀ d₁ 0 t ⬝ᵥ e = qc)
    {y : ι → ℚ} {qy : ℚ} (hy : liftQ y ⬝ᵥ H *ᵥ liftQ y + 2 * liftQ y ⬝ᵥ e = qy) :
    (pen (border G₀ (d₀ + y) (qc + qy)) (border G₁ d₁ 0) τ).det = 0 := by
  obtain ⟨a, b, c⟩ := transfer L G₀ G₁ d₀ d₁ hGH he (τ := τ) (by rw [r1, h1, mul_one]) rH re
  rw [h1, one_smul] at a b
  have c' := c qc hc
  rw [h1, one_mul] at c'
  have d' : castV k y ⬝ᵥ (H.map L) *ᵥ castV k y + 2 * castV k y ⬝ᵥ (fun i => L (e i)) =
      algebraMap ℚ k qy := by
    have := L_quad L H e y 2
    have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [h2, hy, L_rat, h1, mul_one] at this
    rw [this]; simp
  have hs : (H.map L)ᵀ = H.map L := by rw [← transpose_map, hHs]
  obtain ⟨k1, k2⟩ := kernel_of_identities a hs b c' d'
  apply border_det_zero G₀ G₁ d₀ d₁ y (qc + qy) (z := (fun i => L (e i)) + H.map L *ᵥ castV k y)
  · rw [gk_eq]; exact k1
  · rw [gk_eq, k2, map_add]
end L
end DistanceFields
