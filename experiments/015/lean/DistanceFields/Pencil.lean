import DistanceFields.Basic
import DistanceFields.Linear
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial Matrix
namespace DistanceFields
section Core
variable {n : Type} [Fintype n]

/-- Core of the pencil lemma. If `M₀ + t M₁` is positive semidefinite and `x + i y` lies in the
kernel of `M₀ + (a + i b) M₁` with `b ≠ 0`, then `x` and `y` lie in the kernels of both
`M₀ + t M₁` and `M₁`. -/
theorem pencil_core {M₀ M₁ : Matrix n n ℝ} (h₁ : M₁ᵀ = M₁) {t a b : ℝ}
    (psd : (M₀ + t • M₁).PosSemidef) {x y : n → ℝ}
    (hre : (M₀ + a • M₁) *ᵥ x - b • (M₁ *ᵥ y) = 0)
    (him : (M₀ + a • M₁) *ᵥ y + b • (M₁ *ᵥ x) = 0) (hb : b ≠ 0) :
    (M₀ + t • M₁) *ᵥ x = 0 ∧ M₁ *ᵥ x = 0 ∧ (M₀ + t • M₁) *ᵥ y = 0 ∧ M₁ *ᵥ y = 0 := by
  have hM (u : ℝ) : M₀ + u • M₁ = (M₀ + t • M₁) + (u - t) • M₁ := by
    rw [sub_smul]; abel
  generalize hP : M₀ + t • M₁ = P at psd hM ⊢
  have hPt : Pᵀ = P := by simpa using psd.isHermitian.eq
  have sym (v w : n → ℝ) : v ⬝ᵥ M₁ *ᵥ w = w ⬝ᵥ M₁ *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h₁, dotProduct_comm]
  have symP (v w : n → ℝ) : v ⬝ᵥ P *ᵥ w = w ⬝ᵥ P *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt, dotProduct_comm]
  set s := a - t with hs
  have re' : P *ᵥ x + s • (M₁ *ᵥ x) - b • (M₁ *ᵥ y) = 0 := by
    rw [← hre, hM a, add_mulVec, smul_mulVec]
  have im' : P *ᵥ y + s • (M₁ *ᵥ y) + b • (M₁ *ᵥ x) = 0 := by
    rw [← him, hM a, add_mulVec, smul_mulVec]
  have e1 : x ⬝ᵥ P *ᵥ x + s * (x ⬝ᵥ M₁ *ᵥ x) - b * (x ⬝ᵥ M₁ *ᵥ y) = 0 := by
    have := congrArg (fun v => x ⬝ᵥ v) re'
    simpa [dotProduct_add, dotProduct_sub, dotProduct_smul] using this
  have e2 : y ⬝ᵥ P *ᵥ y + s * (y ⬝ᵥ M₁ *ᵥ y) + b * (y ⬝ᵥ M₁ *ᵥ x) = 0 := by
    have := congrArg (fun v => y ⬝ᵥ v) im'
    simpa [dotProduct_add, dotProduct_smul] using this
  have e3 : y ⬝ᵥ P *ᵥ x + s * (y ⬝ᵥ M₁ *ᵥ x) - b * (y ⬝ᵥ M₁ *ᵥ y) = 0 := by
    have := congrArg (fun v => y ⬝ᵥ v) re'
    simpa [dotProduct_add, dotProduct_sub, dotProduct_smul] using this
  have e4 : x ⬝ᵥ P *ᵥ y + s * (x ⬝ᵥ M₁ *ᵥ y) + b * (x ⬝ᵥ M₁ *ᵥ x) = 0 := by
    have := congrArg (fun v => x ⬝ᵥ v) im'
    simpa [dotProduct_add, dotProduct_smul] using this
  rw [sym y x] at e2 e3
  rw [symP y x] at e3
  have m0 : x ⬝ᵥ M₁ *ᵥ x + y ⬝ᵥ M₁ *ᵥ y = 0 := by
    have : b * (x ⬝ᵥ M₁ *ᵥ x + y ⬝ᵥ M₁ *ᵥ y) = 0 := by linear_combination e4 - e3
    exact (mul_eq_zero.mp this).resolve_left hb
  have px : 0 ≤ x ⬝ᵥ P *ᵥ x := by simpa using psd.dotProduct_mulVec_nonneg x
  have py : 0 ≤ y ⬝ᵥ P *ᵥ y := by simpa using psd.dotProduct_mulVec_nonneg y
  have sum0 : x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y = 0 := by linear_combination e1 + e2 - s * m0
  have Px : P *ᵥ x = 0 :=
    (psd.dotProduct_mulVec_zero_iff (x := x)).mp (by simpa using (by linarith : x ⬝ᵥ P *ᵥ x = 0))
  have Py : P *ᵥ y = 0 :=
    (psd.dotProduct_mulVec_zero_iff (x := y)).mp (by simpa using (by linarith : y ⬝ᵥ P *ᵥ y = 0))
  rw [Px, zero_add] at re'
  rw [Py, zero_add] at im'
  have pos : s ^ 2 + b ^ 2 ≠ 0 := by positivity
  have Mx : M₁ *ᵥ x = 0 := by
    have : (s ^ 2 + b ^ 2) • (M₁ *ᵥ x) = 0 := by
      have := congrArg₂ (fun v w : n → ℝ => s • v + b • w) re' im'
      simp only [smul_zero, add_zero] at this
      rw [← this]; module
    exact (smul_eq_zero.mp this).resolve_left pos
  have My : M₁ *ᵥ y = 0 := by
    have : (s ^ 2 + b ^ 2) • (M₁ *ᵥ y) = 0 := by
      have := congrArg₂ (fun v w : n → ℝ => s • w - b • v) re' im'
      simp only [smul_zero, sub_zero] at this
      rw [← this]; module
    exact (smul_eq_zero.mp this).resolve_left pos
  exact ⟨Px, Mx, Py, My⟩

/-- Real form of Lemma 3.2: if `M₀ + t M₁` is positive semidefinite and
    `x + i y ≠ 0` lies in the kernel of `M₀ + (a + i b) M₁`, then `b = 0`
    unless the determinant of the pencil vanishes identically. -/
theorem pencil_real [DecidableEq n] {M₀ M₁ : Matrix n n ℝ} (h₁ : M₁ᵀ = M₁) {t a b : ℝ}
    (psd : (M₀ + t • M₁).PosSemidef) {x y : n → ℝ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hre : (M₀ + a • M₁) *ᵥ x - b • (M₁ *ᵥ y) = 0)
    (him : (M₀ + a • M₁) *ᵥ y + b • (M₁ *ᵥ x) = 0)
    (nz : ∃ u : ℝ, (M₀ + u • M₁).det ≠ 0) : b = 0 := by
  by_contra hb
  obtain ⟨Px, Mx, Py, My⟩ := pencil_core h₁ psd hre him hb
  obtain ⟨u, hu⟩ := nz
  apply hu
  have hM : M₀ + u • M₁ = (M₀ + t • M₁) + (u - t) • M₁ := by rw [sub_smul]; abel
  rw [hM]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  rcases hxy with h | h
  · exact ⟨x, h, by rw [add_mulVec, smul_mulVec, Px, Mx, smul_zero, add_zero]⟩
  · exact ⟨y, h, by rw [add_mulVec, smul_mulVec, Py, My, smul_zero, add_zero]⟩

/-- Real and imaginary parts of a complex kernel vector of a real pencil. -/
theorem split_complex (M₀ M₁ : Matrix n n ℝ) (τ : ℂ) (v : n → ℂ)
    (h : (M₀.map Complex.ofReal + τ • M₁.map Complex.ofReal) *ᵥ v = 0) :
    (M₀ + τ.re • M₁) *ᵥ (fun i => (v i).re) - τ.im • (M₁ *ᵥ fun i => (v i).im) = 0 ∧
    (M₀ + τ.re • M₁) *ᵥ (fun i => (v i).im) + τ.im • (M₁ *ᵥ fun i => (v i).re) = 0 := by
  constructor
  · funext i
    have e := congrArg Complex.re (congrFun h i)
    simp only [mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.zero_apply,
      Complex.zero_re, Complex.re_sum] at e
    simp only [Pi.sub_apply, Pi.smul_apply, mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← e]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.add_re, Complex.mul_re]
    ring
  · funext i
    have e := congrArg Complex.im (congrFun h i)
    simp only [mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.zero_apply,
      Complex.zero_im, Complex.im_sum] at e
    simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← e]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.add_im, Complex.mul_im]
    ring

theorem posDef_inj {G : Matrix n n ℝ} (pos : G.PosDef) {v : n → ℝ} (h : G *ᵥ v = 0) : v = 0 := by
  by_contra hv
  have := pos.dotProduct_mulVec_pos hv
  rw [h, dotProduct_zero] at this
  exact lt_irrefl _ this
end Core

section Pen
variable {m : Type} [Fintype m] [DecidableEq m]

/-- The pencil `A + τ B` of two rational matrices over a `ℚ`-algebra. -/
def pen (A B : Matrix m m ℚ) {k : Type*} [CommRing k] [Algebra ℚ k] (τ : k) : Matrix m m k :=
  A.map (algebraMap ℚ k) + τ • B.map (algebraMap ℚ k)

theorem pen_map (A B : Matrix m m ℚ) {k k' : Type*} [CommRing k] [Algebra ℚ k] [CommRing k']
    [Algebra ℚ k'] (f : k →+* k') (τ : k) : (pen A B τ).map f = pen A B (f τ) := by
  ext i j
  simp [pen, RingHom.map_rat_algebraMap]

theorem pen_det (A B : Matrix m m ℚ) {k k' : Type*} [CommRing k] [Algebra ℚ k] [CommRing k']
    [Algebra ℚ k'] (f : k →+* k') (τ : k) : f (pen A B τ).det = (pen A B (f τ)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, pen_map]

/-- The determinant polynomial of a rational pencil. -/
def penPoly (A B : Matrix m m ℚ) : ℚ[X] := (pen A B (X : ℚ[X])).det

theorem penPoly_aeval (A B : Matrix m m ℚ) {k : Type*} [CommRing k] [Algebra ℚ k] (τ : k) :
    aeval τ (penPoly A B) = (pen A B τ).det := by
  have := pen_det A B (aeval τ : ℚ[X] →ₐ[ℚ] k).toRingHom (X : ℚ[X])
  simpa [penPoly] using this

theorem penPoly_eval (A B : Matrix m m ℚ) (u : ℚ) :
    (penPoly A B).eval u = (pen A B u).det := by
  have := penPoly_aeval A B u
  simpa using this

theorem penPoly_natDegree (A B : Matrix m m ℚ) : (penPoly A B).natDegree ≤ Fintype.card m := by
  have h : pen A B (X : ℚ[X]) = (X : ℚ[X]) • B.map C + A.map C := by
    rw [pen, add_comm]; rfl
  rw [penPoly, h]
  exact natDegree_det_X_add_C_le B A
end Pen

section Border
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bordered matrix with blocks `G`, `g`, `gᵀ`, `q`. -/
def border {k : Type*} (G : Matrix ι ι k) (g : ι → k) (q : k) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) k :=
  fromBlocks G (replicateCol Unit g) (replicateRow Unit g) (Matrix.of fun _ _ => q)

theorem border_mulVec {k : Type*} [CommRing k] (G : Matrix ι ι k) (g : ι → k) (q : k)
    (w : ι ⊕ Unit → k) :
    border G g q *ᵥ w = Sum.elim (G *ᵥ (w ∘ Sum.inl) + w (Sum.inr ()) • g)
      (fun _ => g ⬝ᵥ (w ∘ Sum.inl) + q * w (Sum.inr ())) := by
  rw [border, fromBlocks_mulVec]
  congr 1
  · congr 1
    funext i
    simp [mulVec, dotProduct, mul_comm]
  · funext u
    simp [mulVec, dotProduct]

theorem border_transpose {k : Type*} (G : Matrix ι ι k) (g : ι → k) (q : k) (h : Gᵀ = G) :
    (border G g q)ᵀ = border G g q := by
  rw [border, fromBlocks_transpose, h]
  rfl

theorem pen_border (G₀ G₁ : Matrix ι ι ℚ) (g₀ g₁ : ι → ℚ) (q₀ q₁ : ℚ) {k : Type*} [CommRing k]
    [Algebra ℚ k] (τ : k) :
    pen (border G₀ g₀ q₀) (border G₁ g₁ q₁) τ =
      border (pen G₀ G₁ τ) (fun i => algebraMap ℚ k (g₀ i) + τ * algebraMap ℚ k (g₁ i))
        (algebraMap ℚ k q₀ + τ * algebraMap ℚ k q₁) := by
  ext (i | i) (j | j) <;> simp [pen, border]

/-- A bordered Gram matrix is positive semidefinite. -/
theorem border_psd {G : Matrix ι ι ℝ} (pos : G.PosDef) {g z : ι → ℝ} (hz : G *ᵥ z = g) :
    (border G g (g ⬝ᵥ z)).PosSemidef := by
  have sym : Gᵀ = G := by simpa using pos.isHermitian.eq
  refine PosSemidef.of_dotProduct_mulVec_nonneg (border_transpose G g _ sym) fun w => ?_
  rw [border_mulVec, star_trivial]
  set ξ := w ∘ Sum.inl
  set s := w (Sum.inr ())
  have key : w ⬝ᵥ Sum.elim (G *ᵥ ξ + s • g) (fun _ => g ⬝ᵥ ξ + g ⬝ᵥ z * s) =
      (ξ + s • z) ⬝ᵥ G *ᵥ (ξ + s • z) := by
    have e1 : w ⬝ᵥ Sum.elim (G *ᵥ ξ + s • g) (fun _ => g ⬝ᵥ ξ + g ⬝ᵥ z * s) =
        ξ ⬝ᵥ (G *ᵥ ξ + s • g) + s * (g ⬝ᵥ ξ + g ⬝ᵥ z * s) := by
      simp [dotProduct, Fintype.sum_sum_type, ξ, s]
    have e2 : z ⬝ᵥ G *ᵥ ξ = g ⬝ᵥ ξ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, sym, hz]
    rw [e1, mulVec_add, mulVec_smul, hz]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, e2]
    rw [dotProduct_comm ξ g, dotProduct_comm z g]
    ring
  rw [key]
  simpa using pos.posSemidef.dotProduct_mulVec_nonneg (ξ + s • z)
end Border

section Root
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vector `d₀ + y + τ d₁` over a `ℚ`-algebra. -/
def gk (d₀ d₁ y : ι → ℚ) {k : Type*} [CommRing k] [Algebra ℚ k] (τ : k) : ι → k :=
  fun i => algebraMap ℚ k (d₀ i + y i) + τ * algebraMap ℚ k (d₁ i)

theorem pen_border' (G₀ G₁ : Matrix ι ι ℚ) (d₀ d₁ y : ι → ℚ) (q : ℚ) {k : Type*} [CommRing k]
    [Algebra ℚ k] (τ : k) :
    pen (border G₀ (d₀ + y) q) (border G₁ d₁ 0) τ =
      border (pen G₀ G₁ τ) (gk d₀ d₁ y τ) (algebraMap ℚ k q) := by
  rw [pen_border]
  congr 1
  simp

/-- A solution of the bordered system gives a kernel vector of the bordered pencil. -/
theorem border_det_zero (G₀ G₁ : Matrix ι ι ℚ) (d₀ d₁ y : ι → ℚ) (q : ℚ) {k : Type*} [Field k]
    [Algebra ℚ k] {τ : k} {z : ι → k} (hz : pen G₀ G₁ τ *ᵥ z = gk d₀ d₁ y τ)
    (hq : gk d₀ d₁ y τ ⬝ᵥ z = algebraMap ℚ k q) :
    (pen (border G₀ (d₀ + y) q) (border G₁ d₁ 0) τ).det = 0 := by
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨Sum.elim z (fun _ => -1), fun h => ?_, ?_⟩
  · have := congrFun h (Sum.inr ())
    simp at this
  · rw [pen_border', border_mulVec]
    funext j
    rcases j with j | j <;> simp [hz, hq]

/-- **Lemma C.** For a non-real `τ` some bordered pencil is nonsingular at `τ`. -/
theorem complex_root (G₀ G₁ : Matrix ι ι ℚ) (d₀ d₁ : ι → ℚ) (h₁ : G₁ᵀ = G₁) (hG₁ : G₁ ≠ 0)
    {t : ℝ} (pos : (pen G₀ G₁ t).PosDef) (Y : Set (ι → ℚ)) (zeroY : (0 : ι → ℚ) ∈ Y)
    (spanY : ∀ v : ι → ℝ, (∀ y ∈ Y, v ⬝ᵥ liftQ y = 0) → v = 0) (q : (ι → ℚ) → ℚ)
    (hq : ∀ y ∈ Y, ∃ z : ι → ℝ, pen G₀ G₁ t *ᵥ z = gk d₀ d₁ y t ∧ gk d₀ d₁ y t ⬝ᵥ z = q y)
    {τ : ℂ} (hτ : τ.im ≠ 0) :
    ∃ y ∈ Y, (pen (border G₀ (d₀ + y) (q y)) (border G₁ d₁ 0) τ).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set G := pen G₀ G₁ t with hG
  set G₁' := G₁.map (algebraMap ℚ ℝ) with hG₁'
  set d₁' : ι → ℝ := fun i => algebraMap ℚ ℝ (d₁ i) with hd₁'
  have key : ∀ y ∈ Y, ∀ z : ι → ℝ, G *ᵥ z = gk d₀ d₁ y t → gk d₀ d₁ y t ⬝ᵥ z = q y →
      G₁' *ᵥ z = d₁' := by
    intro y hy z hz hqz
    obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.mpr (hcon y hy)
    set A := border G₀ (d₀ + y) (q y) with hA
    set B := border G₁ d₁ 0 with hB
    have hC : pen A B τ = (A.map (algebraMap ℚ ℝ)).map Complex.ofReal +
        τ • (B.map (algebraMap ℚ ℝ)).map Complex.ofReal := by
      ext i j; simp [pen]
    rw [hC] at hker
    obtain ⟨hre, him⟩ := split_complex _ _ τ v hker
    have hBt : (B.map (algebraMap ℚ ℝ))ᵀ = B.map (algebraMap ℚ ℝ) := by
      rw [← transpose_map, border_transpose _ _ _ h₁]
    have hP : A.map (algebraMap ℚ ℝ) + t • B.map (algebraMap ℚ ℝ) =
        border G (gk d₀ d₁ y t) (q y : ℝ) := pen_border' G₀ G₁ d₀ d₁ y (q y) t
    have psd : (A.map (algebraMap ℚ ℝ) + t • B.map (algebraMap ℚ ℝ)).PosSemidef := by
      rw [hP, ← hqz]; exact border_psd pos hz
    obtain ⟨Px, Mx, Py, My⟩ := pencil_core hBt psd hre him hτ
    rw [hP] at Px Py
    have hex : ∃ w : ι ⊕ Unit → ℝ, w ≠ 0 ∧ border G (gk d₀ d₁ y t) (q y : ℝ) *ᵥ w = 0 ∧
        B.map (algebraMap ℚ ℝ) *ᵥ w = 0 := by
      by_cases hx : (fun i => (v i).re) = 0
      · have hy' : (fun i => (v i).im) ≠ 0 := by
          intro h; apply hv; funext i; exact Complex.ext (congrFun hx i) (congrFun h i)
        exact ⟨_, hy', Py, My⟩
      · exact ⟨_, hx, Px, Mx⟩
    obtain ⟨w, hw, hPw, hMw⟩ := hex
    have hB' : B.map (algebraMap ℚ ℝ) = border G₁' d₁' 0 := by
      ext (i | i) (j | j) <;> simp [B, border, G₁', d₁']
    rw [border_mulVec] at hPw
    rw [hB', border_mulVec] at hMw
    set ξ := w ∘ Sum.inl with hξdef
    set s := w (Sum.inr ()) with hsdef
    have e1 : G *ᵥ ξ + s • gk d₀ d₁ y t = 0 := by
      funext i; simpa using congrFun hPw (Sum.inl i)
    have e2 : G₁' *ᵥ ξ + s • d₁' = 0 := by
      funext i; simpa using congrFun hMw (Sum.inl i)
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, add_zero] at e1
      have hξ := posDef_inj pos e1
      apply hw
      funext j
      rcases j with j | u
      · exact congrFun hξ j
      · exact hs0
    have e3 : ξ + s • z = 0 := posDef_inj pos (by rw [mulVec_add, mulVec_smul, hz, e1])
    have hξ : ξ = -(s • z) := eq_neg_of_add_eq_zero_left e3
    rw [hξ, mulVec_neg, mulVec_smul] at e2
    have e4 : s • (d₁' - G₁' *ᵥ z) = 0 := by rw [smul_sub, sub_eq_neg_add]; exact e2
    exact (sub_eq_zero.mp ((smul_eq_zero.mp e4).resolve_left hs)).symm
  obtain ⟨z₀, hz₀, hq₀⟩ := hq 0 zeroY
  have k0 := key 0 zeroY z₀ hz₀ hq₀
  have hGu : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp pos.isUnit
  have hrow : ∀ y ∈ Y, (G₁' * G⁻¹) *ᵥ liftQ y = 0 := by
    intro y hy
    obtain ⟨z, hz, hqz⟩ := hq y hy
    have k1 := key y hy z hz hqz
    have hd : G *ᵥ (z - z₀) = liftQ y := by
      rw [mulVec_sub, hz, hz₀]; funext i; simp [gk, liftQ]
    have hzz : z - z₀ = G⁻¹ *ᵥ liftQ y := by
      rw [← hd, mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
    rw [← mulVec_mulVec, ← hzz, mulVec_sub, k1, k0, sub_self]
  have hzero : G₁' * G⁻¹ = 0 := by
    ext i j
    have := spanY (fun j => (G₁' * G⁻¹) i j) (fun y hy => congrFun (hrow y hy) i)
    exact congrFun this j
  have hz1 : G₁' = 0 := by
    calc G₁' = G₁' * G⁻¹ * G := by rw [mul_assoc, nonsing_inv_mul _ hGu, mul_one]
      _ = 0 := by rw [hzero, zero_mul]
  apply hG₁
  ext i j
  have := congrFun (congrFun hz1 i) j
  simpa [G₁'] using this

/-- Lemma 3.3: some bordered determinant polynomial is not the zero polynomial. -/
theorem exists_poly_ne_zero (G₀ G₁ : Matrix ι ι ℚ) (d₀ d₁ : ι → ℚ) (h₁ : G₁ᵀ = G₁) (hG₁ : G₁ ≠ 0)
    {t : ℝ} (pos : (pen G₀ G₁ t).PosDef) (Y : Set (ι → ℚ)) (zeroY : (0 : ι → ℚ) ∈ Y)
    (spanY : ∀ v : ι → ℝ, (∀ y ∈ Y, v ⬝ᵥ liftQ y = 0) → v = 0) (q : (ι → ℚ) → ℚ)
    (hq : ∀ y ∈ Y, ∃ z : ι → ℝ, pen G₀ G₁ t *ᵥ z = gk d₀ d₁ y t ∧ gk d₀ d₁ y t ⬝ᵥ z = q y) :
    ∃ y ∈ Y, penPoly (border G₀ (d₀ + y) (q y)) (border G₁ d₁ 0) ≠ 0 := by
  obtain ⟨y, hy, hdet⟩ := complex_root G₀ G₁ d₀ d₁ h₁ hG₁ pos Y zeroY spanY q hq
    (τ := Complex.I) (by simp)
  refine ⟨y, hy, fun h => hdet ?_⟩
  rw [← penPoly_aeval, h, map_zero]

/-- A rational parameter at which neither the Gram pencil nor the chosen bordered pencil is
singular. -/
theorem exists_rat_good (G₀ G₁ : Matrix ι ι ℚ) {t : ℝ} (hdet : (pen G₀ G₁ t).det ≠ 0)
    {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℚ) (hAB : penPoly A B ≠ 0) :
    ∃ u : ℚ, (pen G₀ G₁ u).det ≠ 0 ∧ (pen A B u).det ≠ 0 := by
  have hΨ : penPoly G₀ G₁ ≠ 0 := by
    intro h; apply hdet; rw [← penPoly_aeval, h, map_zero]
  by_contra hcon
  push Not at hcon
  apply mul_ne_zero hΨ hAB
  apply Polynomial.funext
  intro u
  rw [eval_mul, penPoly_eval, penPoly_eval, eval_zero]
  by_cases h : (pen G₀ G₁ u).det = 0
  · rw [h, zero_mul]
  · rw [hcon u h, mul_zero]
end Root
end DistanceFields
