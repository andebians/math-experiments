import DistanceFields.Transfer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial Matrix IntermediateField
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matOf (v : (ι × ι) ⊕ ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => v (Sum.inl (i, j))
def vecOf (v : (ι × ι) ⊕ ι → ℝ) : ι → ℝ := fun i => v (Sum.inr i)

/-- A matrix and a vector packed into one family of real numbers. -/
def packV (M : Matrix ι ι ℝ) (b : ι → ℝ) : (ι × ι) ⊕ ι → ℝ := Sum.elim (fun ij => M ij.1 ij.2) b

/-- The coefficient pairs `(M, b)`, with `M` symmetric, of the quadratic polynomials
`xᵀ M x + lam · bᵀ x` that vanish on a set `X` of rational points. -/
def formSpace (X : Set (ι → ℚ)) (lam : ℝ) : Submodule ℝ ((ι × ι) ⊕ ι → ℝ) where
  carrier := {v | (matOf v)ᵀ = matOf v ∧
    ∀ x ∈ X, liftQ x ⬝ᵥ matOf v *ᵥ liftQ x + lam * (liftQ x ⬝ᵥ vecOf v) = 0}
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    have hm : matOf (v + w) = matOf v + matOf w := by ext i j; rfl
    have hb : vecOf (v + w) = vecOf v + vecOf w := by ext i; rfl
    refine ⟨by rw [hm, transpose_add, hv, hw], fun x hx => ?_⟩
    rw [hm, hb, add_mulVec, dotProduct_add, dotProduct_add, mul_add]
    linarith [hv' x hx, hw' x hx]
  zero_mem' := by
    have hm : matOf (0 : (ι × ι) ⊕ ι → ℝ) = 0 := by ext i j; rfl
    have hb : vecOf (0 : (ι × ι) ⊕ ι → ℝ) = 0 := by ext i; rfl
    refine ⟨by rw [hm, transpose_zero], fun x _ => ?_⟩
    simp [hm, hb]
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    have hm : matOf (c • v) = c • matOf v := by ext i j; rfl
    have hb : vecOf (c • v) = c • vecOf v := by ext i; rfl
    refine ⟨by rw [hm, transpose_smul, hv], fun x hx => ?_⟩
    rw [hm, hb, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination c * hv' x hx

/-- The real-valued form of a rational functional. -/
def toR (L : ℝ →ₗ[ℚ] ℚ) : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp L

theorem toR_apply (L : ℝ →ₗ[ℚ] ℚ) (v : ℝ) : toR L v = ((L v : ℚ) : ℝ) := by
  simp [toR]

/-- The second-defect dimension count (Lemma 2.2 in the form used by the proofs). -/
theorem rank_formSpace {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (b : ι → ℝ) (X : Set (ι → ℚ)) (c : ℚ)
    (hX : ∀ x ∈ X, ∃ q : ℚ, liftQ x ⬝ᵥ M *ᵥ liftQ x + (c : ℝ) * liftQ x ⬝ᵥ b = q) :
    Module.finrank ℚ (Submodule.span ℚ (insert 1 (Set.range (packV M b)))) ≤
      1 + Module.finrank ℝ (formSpace X (c : ℝ)) := by
  apply rank_transfer
  intro L hL
  have hm : matOf (fun i => ((L (packV M b i) : ℚ) : ℝ)) = M.map (toR L) := by
    ext i j; simp [matOf, packV, toR_apply]
  have hb : vecOf (fun i => ((L (packV M b i) : ℚ) : ℝ)) = fun i => toR L (b i) := by
    ext i; simp [vecOf, packV, toR_apply]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hm, ← transpose_map, hM]
  · obtain ⟨q, hq⟩ := hX x hx
    have := L_quad (toR L) M b x c
    rw [hq, toR_apply, L_rat, hL] at this
    rw [hm, hb, ← castV_real]
    simpa using this.symm

/-- In a `ℚ`-space of dimension at most two containing `1` and an irrational `θ`, every element is
a rational affine function of `θ`. -/
theorem two_dim {m : Type*} [Finite m] (p : m → ℝ)
    (h2 : Module.finrank ℚ (Submodule.span ℚ (insert 1 (Set.range p))) ≤ 2) {θ : ℝ}
    (hθ : θ ∈ Submodule.span ℚ (insert 1 (Set.range p))) (irr : ∀ q : ℚ, θ ≠ q) (l : m) :
    ∃ a b : ℚ, p l = a + b * θ := by
  set W := Submodule.span ℚ (insert 1 (Set.range p)) with hW
  have : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ ((Set.finite_range p).insert 1)
  have h1 : (1 : ℝ) ∈ W := Submodule.subset_span (Set.mem_insert 1 _)
  have hl : p l ∈ W := Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨l, rfl⟩)
  let v : Fin 3 → W := ![⟨1, h1⟩, ⟨θ, hθ⟩, ⟨p l, hl⟩]
  have hnl : ¬ LinearIndependent ℚ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnl
  have e := congrArg Subtype.val hg
  simp only [Fin.sum_univ_three, v, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Rat.smul_def, mul_one] at e
  simp at e
  by_cases h2' : g 2 = 0
  · exfalso
    rw [h2'] at e
    simp at e
    by_cases h1' : g 1 = 0
    · rw [h1'] at e
      simp at e
      fin_cases i
      · exact hi e
      · exact hi h1'
      · exact hi h2'
    · apply irr (-(g 0) / g 1)
      push_cast
      field_simp
      linarith
  · refine ⟨-(g 0) / g 2, -(g 1) / g 2, ?_⟩
    push_cast
    field_simp
    linarith

/-- The inverse of a matrix with entries in a subfield has entries in that subfield. -/
theorem inv_mem (F : IntermediateField ℚ ℝ) {G H : Matrix ι ι ℝ} (hG : ∀ i j, G i j ∈ F)
    (hGH : G * H = 1) (i j : ι) : H i j ∈ F := by
  let GF : Matrix ι ι F := fun i j => ⟨G i j, hG i j⟩
  have hmap : G = GF.map (algebraMap F ℝ) := by ext i j; rfl
  have hdet : GF.det ≠ 0 := by
    intro h
    have h1 : G.det = 0 := by
      rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
    have := congrArg Matrix.det hGH
    rw [det_mul, h1, zero_mul, det_one] at this
    exact zero_ne_one this
  have hinv : G * (GF⁻¹).map (algebraMap F ℝ) = 1 := by
    rw [hmap, ← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have : H = (GF⁻¹).map (algebraMap F ℝ) := by
    rw [← inv_eq_right_inv hGH, inv_eq_right_inv hinv]
  rw [this]
  exact (GF⁻¹ i j).2

/-- An embedding that sends the generator to a real number has real image. -/
theorem real_image {t : ℝ} (σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ) (h : (σ (AdjoinSimple.gen ℚ t)).im = 0) (x : ℝ)
    (hx : x ∈ ℚ⟮t⟯) : (σ ⟨x, hx⟩).im = 0 := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have : (⟨x, subset_adjoin ℚ _ hx⟩ : ℚ⟮t⟯) = AdjoinSimple.gen ℚ t :=
      Subtype.ext (Set.mem_singleton_iff.mp hx)
    rw [this]; exact h
  | algebraMap q =>
    have : (⟨algebraMap ℚ ℝ q, (ℚ⟮t⟯).algebraMap_mem q⟩ : ℚ⟮t⟯) = algebraMap ℚ ℚ⟮t⟯ q := rfl
    rw [this, σ.commutes]; simp
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, (ℚ⟮t⟯).add_mem hx hy⟩ : ℚ⟮t⟯) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, Complex.add_im, ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, (ℚ⟮t⟯).mul_mem hx hy⟩ : ℚ⟮t⟯) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, Complex.mul_im, ihx, ihy, mul_zero, zero_mul, add_zero]
  | inv x hx ihx =>
    have : (⟨x⁻¹, (ℚ⟮t⟯).inv_mem hx⟩ : ℚ⟮t⟯) = (⟨x, hx⟩ : ℚ⟮t⟯)⁻¹ := rfl
    rw [this, map_inv₀, Complex.inv_im, ihx, neg_zero, zero_div]


/-- **The normalised theorem.** Rational coordinate sets `X`, `Y`, a positive definite Gram
matrix `G` with inverse `H`, and vectors `d`, `e = H d`. If the quadratic data are rational on
`X` and on `Y` and the space of forms vanishing on `X` has dimension at most one, then all entries
of `G` and `H` lie in a simple extension `ℚ(t)` whose degree is at most
`1 + min (r, dim of the forms vanishing on Y)` and all of whose complex embeddings are real. -/
theorem normal_main {G H : Matrix ι ι ℝ} {d e : ι → ℝ} (pos : G.PosDef) (hGH : G * H = 1)
    (he : G *ᵥ e = d) (X Y : Set (ι → ℚ)) (zeroY : (0 : ι → ℚ) ∈ Y)
    (spanX : ∀ v : ι → ℝ, (∀ x ∈ X, v ⬝ᵥ liftQ x = 0) → v = 0)
    (spanY : ∀ v : ι → ℝ, (∀ y ∈ Y, v ⬝ᵥ liftQ y = 0) → v = 0)
    (hX : ∀ x ∈ X, ∃ q : ℚ, liftQ x ⬝ᵥ G *ᵥ liftQ x + ((-2 : ℚ) : ℝ) * liftQ x ⬝ᵥ d = q)
    (hc : ∃ q : ℚ, d ⬝ᵥ e = q)
    (hY : ∀ y ∈ Y, ∃ q : ℚ, liftQ y ⬝ᵥ H *ᵥ liftQ y + ((2 : ℚ) : ℝ) * liftQ y ⬝ᵥ e = q)
    (defA : Module.finrank ℝ (formSpace X ((-2 : ℚ) : ℝ)) ≤ 1) :
    ∃ t : ℝ, (∀ i j, G i j ∈ ℚ⟮t⟯) ∧ (∀ i j, H i j ∈ ℚ⟮t⟯) ∧ FiniteDimensional ℚ ℚ⟮t⟯ ∧
      Module.finrank ℚ ℚ⟮t⟯ ≤
        1 + min (Fintype.card ι) (Module.finrank ℝ (formSpace Y ((2 : ℚ) : ℝ))) ∧
      ∀ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, (σ (AdjoinSimple.gen ℚ t)).im = 0 := by
  have sym : Gᵀ = G := by simpa using pos.isHermitian.eq
  have hHG : H * G = 1 := mul_eq_one_comm.mp hGH
  have hHs : Hᵀ = H := by
    calc Hᵀ = Hᵀ * (G * H) := by rw [hGH, mul_one]
      _ = (G * H)ᵀ * H := by rw [transpose_mul, sym, mul_assoc]
      _ = H := by rw [hGH, transpose_one, one_mul]
  have rA := rank_formSpace sym d X (-2) hX
  have h2 : Module.finrank ℚ (Submodule.span ℚ (insert 1 (Set.range (packV G d)))) ≤ 2 := by omega
  by_cases hrat : ∀ l, ∃ q : ℚ, packV G d l = q
  · have hGm : ∀ i j, G i j ∈ ℚ⟮(0 : ℝ)⟯ := fun i j => by
      obtain ⟨q, hq⟩ := hrat (Sum.inl (i, j))
      simp only [packV, Sum.elim_inl] at hq
      rw [hq]
      exact (ℚ⟮(0 : ℝ)⟯).algebraMap_mem q
    refine ⟨0, hGm, inv_mem _ hGm hGH, adjoin.finiteDimensional isIntegral_zero, ?_, ?_⟩
    · rw [adjoin.finrank isIntegral_zero, minpoly.zero, natDegree_X]
      omega
    · intro σ
      have : AdjoinSimple.gen ℚ (0 : ℝ) = 0 := Subtype.ext rfl
      rw [this, map_zero]; rfl
  · push Not at hrat
    obtain ⟨l₀, hl₀⟩ := hrat
    obtain ⟨t, ht⟩ : ∃ t, t = packV G d l₀ := ⟨_, rfl⟩
    rw [← ht] at hl₀
    have htW : t ∈ Submodule.span ℚ (insert 1 (Set.range (packV G d))) :=
      ht ▸ Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨l₀, rfl⟩)
    have hab := two_dim (packV G d) h2 htW hl₀
    choose a b hab using hab
    obtain ⟨L, hL1, hLt⟩ := exists_sep hl₀
    have hb : ∀ l, b l = L (packV G d l) := by
      intro l
      have h1 : L ((a l : ℚ) : ℝ) = 0 := by
        have := lin_rat L (a l) 1
        rwa [mul_one, hL1, smul_zero] at this
      rw [hab l, map_add, h1, lin_rat, hLt]
      simp
    let G₀ : Matrix ι ι ℚ := Matrix.of fun i j => a (Sum.inl (i, j))
    let G₁ : Matrix ι ι ℚ := Matrix.of fun i j => b (Sum.inl (i, j))
    let d₀ : ι → ℚ := fun i => a (Sum.inr i)
    let d₁ : ι → ℚ := fun i => b (Sum.inr i)
    have hG : G = pen G₀ G₁ t := by
      ext i j
      have := hab (Sum.inl (i, j))
      simp only [packV, Sum.elim_inl] at this
      simp [pen, G₀, G₁, this, mul_comm]
    have hd : d = gk d₀ d₁ 0 t := by
      funext i
      have := hab (Sum.inr i)
      simp only [packV, Sum.elim_inr] at this
      simp [gk, d₀, d₁, this, mul_comm]
    have h₁ : G₁ᵀ = G₁ := by
      ext i j
      have e : G i j = G j i := congrFun (congrFun sym j) i
      simp only [G₁, transpose_apply, of_apply, hb, packV, Sum.elim_inl]
      rw [e]
    have hG₁ : G₁ ≠ 0 := by
      intro h0
      have hd₁ : liftQ d₁ = 0 := by
        apply spanX
        intro x hx
        obtain ⟨q, hq⟩ := hX x hx
        have key := L_quad (toR L) G d x (-2)
        rw [hq, toR_apply, L_rat, hL1] at key
        have hm : G.map (toR L) = 0 := by
          ext i j
          have h1 := hb (Sum.inl (i, j))
          simp only [packV, Sum.elim_inl] at h1
          have h0' : b (Sum.inl (i, j)) = 0 := congrFun (congrFun h0 i) j
          simp [toR_apply, ← h1, h0']
        have hv : (fun i => toR L (d i)) = liftQ d₁ := by
          funext i
          have h1 := hb (Sum.inr i)
          simp only [packV, Sum.elim_inr] at h1
          simp [toR_apply, liftQ, d₁, h1]
        rw [hm, hv, castV_real] at key
        simp at key
        rw [dotProduct_comm]
        exact key
      have hbl : b l₀ = 1 := by rw [hb, ← ht, hLt]
      rcases l₀ with ⟨i, j⟩ | i
      · have h' : b (Sum.inl (i, j)) = 0 := congrFun (congrFun h0 i) j
        rw [h'] at hbl; exact zero_ne_one hbl
      · have h'' : liftQ d₁ i = 0 := by rw [hd₁]; rfl
        have h' : b (Sum.inr i) = 0 := by simpa [liftQ, d₁] using h''
        rw [h'] at hbl; exact zero_ne_one hbl
    clear_value G₀ G₁ d₀ d₁
    subst hG
    subst hd
    obtain ⟨qc, hqc⟩ := hc
    have hY' : ∀ y, ∃ q : ℚ,
        y ∈ Y → liftQ y ⬝ᵥ H *ᵥ liftQ y + ((2 : ℚ) : ℝ) * liftQ y ⬝ᵥ e = q := by
      intro y
      by_cases h : y ∈ Y
      · obtain ⟨q, hq⟩ := hY y h
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose qY hqY using hY'
    have h2c : ((2 : ℚ) : ℝ) = 2 := by norm_num
    have hq : ∀ y ∈ Y, ∃ z : ι → ℝ, pen G₀ G₁ t *ᵥ z = gk d₀ d₁ y t ∧
        gk d₀ d₁ y t ⬝ᵥ z = ((qc + qY y : ℚ) : ℝ) := by
      intro y hy
      have hy' := hqY y hy
      rw [h2c] at hy'
      obtain ⟨k1, k2⟩ := kernel_of_identities hGH hHs he hqc hy'
      refine ⟨e + H *ᵥ liftQ y, ?_, ?_⟩
      · rw [gk_eq, castV_real]; exact k1
      · rw [gk_eq, castV_real, k2]; push_cast; rfl
    obtain ⟨y₀, hy₀, hP⟩ := exists_poly_ne_zero G₀ G₁ d₀ d₁ h₁ hG₁ pos Y zeroY spanY
      (fun y => qc + qY y) hq
    have hroot : aeval t (penPoly (border G₀ (d₀ + y₀) (qc + qY y₀)) (border G₁ d₁ 0)) = 0 := by
      rw [penPoly_aeval]
      obtain ⟨z, hz1, hz2⟩ := hq y₀ hy₀
      exact border_det_zero G₀ G₁ d₀ d₁ y₀ _ hz1 (by rw [hz2]; simp)
    have hint : IsIntegral ℚ t := IsAlgebraic.isIntegral ⟨_, hP, hroot⟩
    have hdeg : Module.finrank ℚ ℚ⟮t⟯ ≤ 1 + Fintype.card ι := by
      rw [IntermediateField.adjoin.finrank hint]
      refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ t hP hroot)).trans ?_
      refine (penPoly_natDegree _ _).trans ?_
      rw [Fintype.card_sum, Fintype.card_unit, add_comm]
    have ht' := mem_adjoin_simple_self ℚ t
    have hGm : ∀ i j, pen G₀ G₁ t i j ∈ ℚ⟮t⟯ := by
      intro i j
      simp only [pen, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem ht' (IntermediateField.algebraMap_mem _ _))
    have hHm := inv_mem ℚ⟮t⟯ hGm hGH
    have hem : ∀ i, e i ∈ ℚ⟮t⟯ := by
      have h : e = H *ᵥ gk d₀ d₁ 0 t := by rw [← he, mulVec_mulVec, hHG, one_mulVec]
      intro i
      rw [h]
      refine sum_mem fun j _ => mul_mem (hHm i j) ?_
      simp only [gk]
      exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem ht' (IntermediateField.algebraMap_mem _ _))
    have hdet : (pen G₀ G₁ t).det ≠ 0 := pos.det_pos.ne'
    obtain ⟨u, hu1, hu2⟩ := exists_rat_good G₀ G₁ hdet _ _ hP
    set W := Submodule.span ℚ (insert 1 (Set.range (packV H e))) with hW
    have : FiniteDimensional ℚ W :=
      FiniteDimensional.span_of_finite ℚ ((Set.finite_range _).insert 1)
    have one : (1 : ℝ) ∈ W := Submodule.subset_span (Set.mem_insert 1 _)
    have hHW : ∀ i j, H i j ∈ W := fun i j =>
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨Sum.inl (i, j), rfl⟩)
    have heW : ∀ i, e i ∈ W := fun i =>
      Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨Sum.inr i, rfl⟩)
    have kill : ∀ L : ℝ →ₗ[ℚ] ℚ, (∀ v ∈ W, L (t * v) = u * L v) → ∀ v ∈ W, L v = 0 := by
      intro L' rule
      obtain ⟨ta, tb, -⟩ := transfer L' G₀ G₁ d₀ d₁ hGH he (τ := u)
        (by simpa using rule 1 one) (fun i j => rule _ (hHW i j)) (fun i => rule _ (heW i))
      by_cases h1 : L' 1 = 0
      · rw [h1, zero_smul] at ta tb
        have hu : IsUnit (pen G₀ G₁ u).det := isUnit_iff_ne_zero.mpr hu1
        have hH0 : H.map L' = 0 := by
          have := congrArg (fun M => (pen G₀ G₁ u)⁻¹ * M) ta
          simpa [← mul_assoc, nonsing_inv_mul _ hu] using this
        have he0 : (fun i => L' (e i)) = 0 := by
          have := congrArg (fun v => (pen G₀ G₁ u)⁻¹ *ᵥ v) tb
          simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
        have hle : W ≤ LinearMap.ker L' := by
          rw [hW]
          apply Submodule.span_le.mpr
          rintro _ (rfl | ⟨l, rfl⟩)
          · exact h1
          · rcases l with ⟨i, j⟩ | i
            · exact congrFun (congrFun hH0 i) j
            · exact congrFun he0 i
        exact fun v hv => hle hv
      · exfalso
        apply hu2
        let L'' := (L' 1)⁻¹ • L'
        have h1' : L'' 1 = 1 := by simp [L'', h1]
        have rule' : ∀ v ∈ W, L'' (t * v) = u * L'' v := by
          intro v hv
          simp [L'', rule v hv]; ring
        exact transfer_kernel L'' G₀ G₁ d₀ d₁ hGH hHs he h1'
          (by simpa [h1'] using rule' 1 one) (fun i j => rule' _ (hHW i j))
          (fun i => rule' _ (heW i)) hqc (by have := hqY y₀ hy₀; rwa [h2c] at this)
    obtain ⟨hfd, hfr⟩ := specialization u W one kill
    have rB := rank_formSpace hHs e Y 2 (fun y hy => ⟨qY y, hqY y hy⟩)
    refine ⟨t, hGm, hHm, hfd, ?_, ?_⟩
    · have := hfr.trans rB
      omega
    · intro σ
      by_contra him
      obtain ⟨Lc, hLc⟩ :=
        LinearMap.exists_extend (p := (ℚ⟮t⟯).toSubalgebra.toSubmodule) σ.toLinearMap
      have hL : ∀ x (hx : x ∈ ℚ⟮t⟯), Lc x = σ ⟨x, hx⟩ := fun x hx =>
        congrArg (fun f => f ⟨x, hx⟩) hLc
      have rule : ∀ v (hv : v ∈ ℚ⟮t⟯), Lc (t * v) = σ (AdjoinSimple.gen ℚ t) * Lc v := by
        intro v hv
        rw [hL _ (mul_mem ht' hv), hL v hv, ← map_mul]
        rfl
      have h1 : Lc 1 = 1 := by
        rw [hL 1 (one_mem _)]
        exact map_one σ
      have hall : ∀ y ∈ Y, (pen (border G₀ (d₀ + y) (qc + qY y)) (border G₁ d₁ 0)
          (σ (AdjoinSimple.gen ℚ t))).det = 0 := by
        intro y hy
        exact transfer_kernel Lc G₀ G₁ d₀ d₁ hGH hHs he h1
          (by have := rule 1 (one_mem _); rwa [mul_one, h1, mul_one] at this)
          (fun i j => rule _ (hHm i j)) (fun i => rule _ (hem i)) hqc
          (by have := hqY y hy; rwa [h2c] at this)
      obtain ⟨y, hy, hne⟩ := complex_root G₀ G₁ d₀ d₁ h₁ hG₁ pos Y zeroY spanY
        (fun y => qc + qY y) hq him
      exact hne (hall y hy)

end DistanceFields
