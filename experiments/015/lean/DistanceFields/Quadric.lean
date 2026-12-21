import DistanceFields.Geometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
noncomputable section
open Matrix
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Coefficient form of quadratic functions -/

/-- The polynomial function `c + b·x + xᵀMx`. -/
def cform (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  c + b ⬝ᵥ x + x ⬝ᵥ M *ᵥ x

theorem bil_transpose (M : Matrix ι ι ℝ) (x y : ι → ℝ) : x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem bil_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  conv_lhs => rw [← hM]
  exact bil_transpose M x y

theorem bil_single (M : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) (α : ℝ) :
    x ⬝ᵥ M *ᵥ Pi.single i α = α * ∑ l, x l * M l i := by
  simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  apply Finset.sum_congr rfl; intros; ring

theorem bil_single_single (M : Matrix ι ι ℝ) (i j : ι) (α β : ℝ) :
    (Pi.single i α : ι → ℝ) ⬝ᵥ M *ᵥ Pi.single j β = α * β * M i j := by
  rw [bil_single]
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Every polynomial function of degree at most two has a coefficient form with a symmetric
matrix. -/
theorem quad_form {f : (ι → ℝ) → ℝ} (hf : f ∈ quadFun ι) :
    ∃ (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ), Mᵀ = M ∧ f = cform c b M := by
  have key : ∃ (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ), f = cform c b M := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hf
      rcases p with i | u <;> rcases q with j | u'
      · refine ⟨0, 0, Matrix.of fun a b => if a = i then (if b = j then 1 else 0) else 0, ?_⟩
        funext x
        have h : ∀ a, ∑ b, (if a = i then (if b = j then (1 : ℝ) else 0) else 0) * x b =
            if a = i then x j else 0 := by
          intro a; by_cases h : a = i <;> simp [h]
        simp only [cform, hcoord, Pi.mul_apply, Sum.elim_inl, zero_dotProduct, zero_add, add_zero]
        simp only [dotProduct, mulVec, of_apply, h]
        simp
      · refine ⟨0, Pi.single i 1, 0, ?_⟩
        funext x
        simp [cform, hcoord]
      · refine ⟨0, Pi.single j 1, 0, ?_⟩
        funext x
        simp [cform, hcoord]
      · refine ⟨1, 0, 0, ?_⟩
        funext x
        simp [cform, hcoord]
    | zero => exact ⟨0, 0, 0, by funext x; simp [cform]⟩
    | add f g _ _ hf hg =>
      obtain ⟨c, b, M, rfl⟩ := hf
      obtain ⟨c', b', M', rfl⟩ := hg
      refine ⟨c + c', b + b', M + M', ?_⟩
      funext x
      simp only [cform, Pi.add_apply, add_dotProduct, add_mulVec, dotProduct_add]
      ring
    | smul a f _ hf =>
      obtain ⟨c, b, M, rfl⟩ := hf
      refine ⟨a * c, a • b, a • M, ?_⟩
      funext x
      simp only [cform, Pi.smul_apply, smul_eq_mul, smul_dotProduct, smul_mulVec, dotProduct_smul]
      ring
  obtain ⟨c, b, M, rfl⟩ := key
  refine ⟨c, b, (1 / 2 : ℝ) • (M + Mᵀ), ?_, ?_⟩
  · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · funext x
    simp only [cform, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
      bil_transpose]
    ring

/-- Affine functions in coefficient form. -/
theorem aff_form {f : (ι → ℝ) → ℝ} (hf : f ∈ affFun ι) :
    ∃ (c : ℝ) (b : ι → ℝ), ∀ x, f x = c + b ⬝ᵥ x := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    rcases p with i | u
    · exact ⟨0, Pi.single i 1, fun x => by simp [hcoord]⟩
    · exact ⟨1, 0, fun x => by simp [hcoord]⟩
  | zero => exact ⟨0, 0, fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, b, h⟩ := hf
    obtain ⟨c', b', h'⟩ := hg
    exact ⟨c + c', b + b', fun x => by simp only [Pi.add_apply, h, h', add_dotProduct]; ring⟩
  | smul a f _ hf =>
    obtain ⟨c, b, h⟩ := hf
    exact ⟨a * c, a • b, fun x => by
      simp only [Pi.smul_apply, h, smul_eq_mul, smul_dotProduct]; ring⟩

theorem cform_continuous (c : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) : Continuous (cform c b M) := by
  unfold cform
  simp only [dotProduct, mulVec]
  fun_prop

theorem quad_continuous {f : (ι → ℝ) → ℝ} (hf : f ∈ quadFun ι) : Continuous f := by
  obtain ⟨c, b, M, -, rfl⟩ := quad_form hf
  exact cform_continuous c b M

theorem sq_mem_quad (i : ι) : (fun x : ι → ℝ => x i ^ 2) ∈ quadFun ι := by
  apply Submodule.subset_span
  refine ⟨(Sum.inl i, Sum.inl i), ?_⟩
  funext x
  simp only [hcoord, Pi.mul_apply, Sum.elim_inl]; ring

theorem one_mem_quad : (fun _ : ι → ℝ => (1 : ℝ)) ∈ quadFun ι := by
  apply Submodule.subset_span
  refine ⟨(Sum.inr (), Sum.inr ()), ?_⟩
  funext x
  simp [hcoord]

/-! ## Difference identities -/

variable (c : ℝ) (b : ι → ℝ) {M : Matrix ι ι ℝ}

theorem cform_flip (hM : Mᵀ = M) (x : ι → ℝ) (i : ι) (t : ℝ) :
    cform c b M (Pi.single i t + x) - cform c b M (Pi.single i (-t) + x) =
      2 * (b i * t) + 4 * (t * ∑ l, x l * M l i) := by
  have h : (Pi.single i (-t) : ι → ℝ) = -Pi.single i t := by
    funext l; by_cases h : l = i <;> simp [Pi.single_apply, h]
  rw [h]
  simp only [cform, dotProduct_add, add_dotProduct, mulVec_add, mulVec_neg, dotProduct_neg,
    neg_dotProduct, bil_symm hM (Pi.single i t) x, bil_single, dotProduct_single]
  ring

theorem cform_second (x v : ι → ℝ) :
    cform c b M (x + v + v) - 2 * cform c b M (x + v) + cform c b M x = 2 * (v ⬝ᵥ M *ᵥ v) := by
  simp only [cform, dotProduct_add, add_dotProduct, mulVec_add]
  ring

theorem cform_step2 (hM : Mᵀ = M) (x v : ι → ℝ) :
    cform c b M (x + v + v) - cform c b M x =
      2 * (b ⬝ᵥ v) + 4 * (x ⬝ᵥ M *ᵥ v) + 4 * (v ⬝ᵥ M *ᵥ v) := by
  simp only [cform, dotProduct_add, add_dotProduct, mulVec_add, bil_symm hM v x]
  ring

theorem cform_mixed (hM : Mᵀ = M) (x v w : ι → ℝ) :
    cform c b M (x + v + w) - cform c b M (x + v) - cform c b M (x + w) + cform c b M x =
      2 * (v ⬝ᵥ M *ᵥ w) := by
  simp only [cform, dotProduct_add, add_dotProduct, mulVec_add, bil_symm hM w v]
  ring

/-- A coefficient form with no linear part and a diagonal matrix supported on `P`. -/
theorem cform_diag (P : Finset ι) (hb : ∀ i, b i = 0)
    (hMz : ∀ i j, i ≠ j ∨ i ∉ P → M i j = 0) (x : ι → ℝ) :
    cform c b M x = c + ∑ i ∈ P, M i i * x i ^ 2 := by
  have hb0 : b = 0 := funext hb
  have h1 : ∀ i, (M *ᵥ x) i = M i i * x i := by
    intro i
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · intro j _ hj; rw [hMz i j (Or.inl (Ne.symm hj)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : x ⬝ᵥ M *ᵥ x = ∑ i ∈ P, M i i * x i ^ 2 := by
    simp only [dotProduct, h1]
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · apply Finset.sum_congr rfl; intros; ring
    · intro i _ hi; rw [hMz i i (Or.inr hi)]; ring
  rw [cform, hb0, zero_dotProduct, add_zero, h2]

/-! ## The ellipsoid cylinder -/

/-- **Lemma 5.1 with Lemma 5.3, real form.** A polynomial function of degree at most two that
vanishes on the product of an ellipsoid in the coordinates of `P` with the grid `{0,1,2}` in the
other coordinates is a multiple of the equation of the ellipsoid. -/
theorem ell_real (P : Finset ι) (i₁ : ι) (hi₁ : i₁ ∈ P) (w : ι → ℝ) (hw : ∀ i ∈ P, 0 < w i)
    {f : (ι → ℝ) → ℝ} (hq : f ∈ quadFun ι)
    (hf : ∀ x : ι → ℝ, ∑ i ∈ P, x i ^ 2 / w i = 1 → (∀ i ∉ P, x i = 0 ∨ x i = 1 ∨ x i = 2) →
      f x = 0) :
    ∃ c : ℝ, ∀ x, f x = c * (∑ i ∈ P, x i ^ 2 / w i - 1) := by
  obtain ⟨c, b, M, hM, rfl⟩ := quad_form hq
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hM j) i
    simpa [transpose_apply] using this
  have hmem : ∀ s z : ι → ℝ, (∀ i ∉ P, s i = 0) → (∀ i ∈ P, z i = 0) →
      ∑ i ∈ P, s i ^ 2 / w i = 1 → (∀ i ∉ P, z i = 0 ∨ z i = 1 ∨ z i = 2) →
      cform c b M (s + z) = 0 := by
    intro s z hs hz h1 h2
    apply hf
    · rw [← h1]; apply Finset.sum_congr rfl; intro i hi; simp [hz i hi]
    · intro i hi; simpa [hs i hi] using h2 i hi
  have hmem0 : ∀ s : ι → ℝ, (∀ i ∉ P, s i = 0) → ∑ i ∈ P, s i ^ 2 / w i = 1 →
      cform c b M s = 0 := by
    intro s hs h1
    have := hmem s 0 hs (fun _ _ => rfl) h1 (fun _ _ => Or.inl rfl)
    simpa using this
  -- single points on the ellipsoid
  have hsup : ∀ i ∈ P, ∀ t : ℝ, ∀ l ∉ P, (Pi.single i t : ι → ℝ) l = 0 := by
    intro i hi t l hl
    have : l ≠ i := fun h => hl (h ▸ hi)
    simp [Pi.single_apply, this]
  have hone : ∀ i ∈ P, ∀ t : ℝ, t ^ 2 = w i →
      ∑ l ∈ P, (Pi.single i t : ι → ℝ) l ^ 2 / w l = 1 := by
    intro i hi t ht
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Pi.single_eq_same, ht]; exact div_self (hw i hi).ne'
    · intro l _ hl; simp [Pi.single_apply, hl]
  have hsq : ∀ i ∈ P, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi).le
  have hsqn : ∀ i ∈ P, (-Real.sqrt (w i)) ^ 2 = w i := fun i hi => by rw [neg_sq]; exact hsq i hi
  have hne : ∀ i ∈ P, Real.sqrt (w i) ≠ 0 := fun i hi => (Real.sqrt_pos.mpr (hw i hi)).ne'
  -- grid vectors
  have hz1 : ∀ j ∉ P, ∀ t : ℝ, ∀ i ∈ P, (Pi.single j t : ι → ℝ) i = 0 := by
    intro j hj t i hi
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [Pi.single_apply, this]
  have hz2 : ∀ j : ι, ∀ i : ι, (Pi.single j (1 : ℝ) : ι → ℝ) i = 0 ∨
      (Pi.single j (1 : ℝ) : ι → ℝ) i = 1 ∨ (Pi.single j (1 : ℝ) : ι → ℝ) i = 2 := by
    intro j i
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  -- step A: linear part on `P`, mixed entries
  have hA : ∀ i ∈ P, ∀ z : ι → ℝ, (∀ l ∈ P, z l = 0) → (∀ l ∉ P, z l = 0 ∨ z l = 1 ∨ z l = 2) →
      b i + 2 * ∑ l, z l * M l i = 0 := by
    intro i hi z hz hz'
    have e1 := hmem _ z (hsup i hi (Real.sqrt (w i))) hz (hone i hi _ (hsq i hi)) hz'
    have e2 := hmem _ z (hsup i hi (-Real.sqrt (w i))) hz (hone i hi _ (hsqn i hi)) hz'
    have e3 := cform_flip c b hM z i (Real.sqrt (w i))
    rw [e1, e2] at e3
    have : Real.sqrt (w i) * (b i + 2 * ∑ l, z l * M l i) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (hne i hi)
  have hbP : ∀ i ∈ P, b i = 0 := by
    intro i hi
    have := hA i hi 0 (fun _ _ => rfl) (fun _ _ => Or.inl rfl)
    simpa using this
  have hMPZ : ∀ i ∈ P, ∀ j ∉ P, M j i = 0 := by
    intro i hi j hj
    have := hA i hi (Pi.single j 1) (hz1 j hj 1) (fun l _ => hz2 j l)
    rw [hbP i hi] at this
    simpa [Pi.single_apply] using this
  -- step B: the grid directions
  set s₁ : ι → ℝ := Pi.single i₁ (Real.sqrt (w i₁)) with hs₁
  have hs₁a := hsup i₁ hi₁ (Real.sqrt (w i₁))
  have hs₁b := hone i₁ hi₁ _ (hsq i₁ hi₁)
  have f0 : cform c b M s₁ = 0 := hmem0 s₁ hs₁a hs₁b
  have f1 : ∀ j ∉ P, cform c b M (s₁ + Pi.single j 1) = 0 := fun j hj =>
    hmem s₁ _ hs₁a (hz1 j hj 1) hs₁b (fun l _ => hz2 j l)
  have hMZ : ∀ j ∉ P, M j j = 0 := by
    intro j hj
    have f2 : cform c b M (s₁ + Pi.single j 1 + Pi.single j 1) = 0 := by
      rw [add_assoc]
      refine hmem s₁ _ hs₁a (fun i hi => by simp [hz1 j hj 1 i hi]) hs₁b (fun l _ => ?_)
      by_cases h : l = j <;> simp [Pi.single_apply, h]
      norm_num
    have := cform_second c b (M := M) s₁ (Pi.single j 1)
    rw [f2, f1 j hj, f0, bil_single_single] at this
    linarith
  have hbZ : ∀ j ∉ P, b j = 0 := by
    intro j hj
    have f2 : cform c b M (s₁ + Pi.single j 1 + Pi.single j 1) = 0 := by
      rw [add_assoc]
      refine hmem s₁ _ hs₁a (fun i hi => by simp [hz1 j hj 1 i hi]) hs₁b (fun l _ => ?_)
      by_cases h : l = j <;> simp [Pi.single_apply, h]
      norm_num
    have := cform_step2 c b hM s₁ (Pi.single j 1)
    rw [f2, f0, bil_single_single, bil_single_single, hMZ j hj, dotProduct_single, hsym,
      hMPZ i₁ hi₁ j hj] at this
    linarith
  have hMZZ : ∀ j ∉ P, ∀ l ∉ P, j ≠ l → M j l = 0 := by
    intro j hj l hl hjl
    have f3 : cform c b M (s₁ + Pi.single j 1 + Pi.single l 1) = 0 := by
      rw [add_assoc]
      refine hmem s₁ _ hs₁a (fun i hi => by simp [hz1 j hj 1 i hi, hz1 l hl 1 i hi]) hs₁b
        (fun i _ => ?_)
      by_cases h : i = j
      · subst h; right; left; simp [Pi.single_apply, hjl]
      · by_cases h' : i = l
        · subst h'; right; left; simp [Pi.single_apply, h]
        · left; simp [Pi.single_apply, h, h']
    have := cform_mixed c b hM s₁ (Pi.single j 1) (Pi.single l 1)
    rw [f3, f1 j hj, f1 l hl, f0, bil_single_single] at this
    linarith
  -- step C: mixed entries inside `P`
  have hMPP : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → M i j = 0 := by
    intro i hi j hj hij
    have hα : Real.sqrt (w i / 2) ^ 2 = w i / 2 := Real.sq_sqrt (by have := hw i hi; positivity)
    have hβ : Real.sqrt (w j / 2) ^ 2 = w j / 2 := Real.sq_sqrt (by have := hw j hj; positivity)
    have hαn : Real.sqrt (w i / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by have := hw i hi; positivity)).ne'
    have hβn : Real.sqrt (w j / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by have := hw j hj; positivity)).ne'
    have hpt : ∀ t : ℝ, t ^ 2 = w j / 2 →
        cform c b M (Pi.single j t + Pi.single i (Real.sqrt (w i / 2))) = 0 := by
      intro t ht
      apply hmem0
      · intro l hl; simp [hsup i hi _ l hl, hsup j hj _ l hl]
      · rw [Finset.sum_eq_add_of_mem i j hi hj hij]
        · simp only [Pi.add_apply, Pi.single_apply, ite_true, if_neg hij, if_neg (Ne.symm hij),
            zero_add, add_zero, hα, ht]
          have := (hw i hi).ne'
          have := (hw j hj).ne'
          field_simp
          ring
        · intro l _ hl; simp [Pi.single_apply, hl.1, hl.2]
    have e1 := hpt _ hβ
    have e2 := hpt (-Real.sqrt (w j / 2)) (by rw [neg_sq]; exact hβ)
    have e3 := cform_flip c b hM (Pi.single i (Real.sqrt (w i / 2))) j (Real.sqrt (w j / 2))
    rw [e1, e2, hbP j hj] at e3
    have h2 : ∑ l, (Pi.single i (Real.sqrt (w i / 2)) : ι → ℝ) l * M l j =
        Real.sqrt (w i / 2) * M i j := by
      simp [Pi.single_apply]
    rw [h2] at e3
    have : Real.sqrt (w j / 2) * Real.sqrt (w i / 2) * M i j = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hβn hαn)
  -- conclusion
  have hb : ∀ i, b i = 0 := fun i => by
    by_cases hi : i ∈ P
    · exact hbP i hi
    · exact hbZ i hi
  have hMz : ∀ i j, i ≠ j ∨ i ∉ P → M i j = 0 := by
    intro i j h
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P
    · exact hMPP i hi j hj (h.resolve_right (not_not.mpr hi))
    · rw [hsym]; exact hMPZ i hi j hj
    · exact hMPZ j hj i hi
    · by_cases hij : i = j
      · subst hij; exact hMZ i hi
      · exact hMZZ i hi j hj hij
  have hD : ∀ i ∈ P, M i i = -c / w i := by
    intro i hi
    have e := hmem0 _ (hsup i hi (Real.sqrt (w i))) (hone i hi _ (hsq i hi))
    rw [cform_diag c b P hb hMz, Finset.sum_eq_single_of_mem i hi] at e
    · rw [Pi.single_eq_same, hsq i hi] at e
      have := (hw i hi).ne'
      field_simp
      linarith
    · intro l _ hl; simp [Pi.single_apply, hl]
  refine ⟨-c, fun x => ?_⟩
  rw [cform_diag c b P hb hMz, mul_sub, Finset.mul_sum]
  have : ∑ i ∈ P, M i i * x i ^ 2 = ∑ i ∈ P, -c * (x i ^ 2 / w i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hD i hi]; ring
  rw [this]; ring

/-! ## The box -/

/-- **Lemma 5.2 with Lemma 5.3, the inclusion needed.** A polynomial function of degree at most
two that vanishes on the product of the sign box `(±ω_i)` in the coordinates of `P` with the grid
`{0,1,2}` in the other coordinates is a combination of the functions `x_i² - ω_i²`, `i ∈ P`. -/
theorem box_real (P : Finset ι) (ω : ι → ℝ) (hω : ∀ i ∈ P, ω i ≠ 0)
    {f : (ι → ℝ) → ℝ} (hq : f ∈ quadFun ι)
    (hf : ∀ x : ι → ℝ, (∀ i ∈ P, x i = ω i ∨ x i = -ω i) →
      (∀ i ∉ P, x i = 0 ∨ x i = 1 ∨ x i = 2) → f x = 0) :
    ∃ m : ι → ℝ, ∀ x, f x = ∑ i ∈ P, m i * (x i ^ 2 - ω i ^ 2) := by
  obtain ⟨c, b, M, hM, rfl⟩ := quad_form hq
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hM j) i
    simpa [transpose_apply] using this
  set x₀ : ι → ℝ := fun i => if i ∈ P then -ω i else 0 with hx₀
  set d : ι → ℝ := fun i => if i ∈ P then 2 * ω i else 1 with hd
  have hdne : ∀ i, d i ≠ 0 := by
    intro i
    by_cases hi : i ∈ P
    · simp [hd, hi, hω i hi]
    · simp [hd, hi]
  -- admissible points
  have hpt : ∀ x : ι → ℝ, (∀ l, x l = x₀ l ∨ x l = x₀ l + d l ∨ (l ∉ P ∧ x l = x₀ l + d l + d l)) →
      cform c b M x = 0 := by
    intro x hx
    apply hf
    · intro l hl
      rcases hx l with h | h | ⟨h, -⟩
      · right; simp [h, hx₀, hl]
      · left; rw [h]; simp only [hx₀, hd, if_pos hl]; ring
      · exact absurd hl h
    · intro l hl
      rcases hx l with h | h | ⟨-, h⟩
      · left; simp [h, hx₀, hl]
      · right; left; simp [h, hx₀, hd, hl]
      · right; right; rw [h]; simp only [hx₀, hd, if_neg hl]; norm_num
  have g0 : cform c b M x₀ = 0 := hpt x₀ (fun l => Or.inl rfl)
  have g1 : ∀ i, cform c b M (x₀ + Pi.single i (d i)) = 0 := by
    intro i
    apply hpt
    intro l
    by_cases h : l = i
    · subst h; right; left; simp
    · left; simp [Pi.single_apply, h]
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have g2 : cform c b M (x₀ + Pi.single i (d i) + Pi.single j (d j)) = 0 := by
      apply hpt
      intro l
      by_cases h : l = i
      · subst h; right; left; simp [Pi.single_apply, hij]
      · by_cases h' : l = j
        · subst h'; right; left; simp [Pi.single_apply, h]
        · left; simp [Pi.single_apply, h, h']
    have := cform_mixed c b hM x₀ (Pi.single i (d i)) (Pi.single j (d j))
    rw [g2, g1 i, g1 j, g0, bil_single_single] at this
    have h2 : d i * d j * M i j = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (hdne i) (hdne j))
  have hd1 : ∀ j ∉ P, d j = 1 := fun j hj => by simp [hd, hj]
  have g2' : ∀ j ∉ P, cform c b M (x₀ + Pi.single j 1 + Pi.single j 1) = 0 := by
    intro j hj
    apply hpt
    intro l
    by_cases h : l = j
    · subst h; right; right; exact ⟨hj, by simp [hd1 l hj]⟩
    · left; simp [Pi.single_apply, h]
  have hMZ : ∀ j ∉ P, M j j = 0 := by
    intro j hj
    have := cform_second c b (M := M) x₀ (Pi.single j 1)
    have g1j := g1 j
    rw [hd1 j hj] at g1j
    rw [g2' j hj, g1j, g0, bil_single_single] at this
    linarith
  have hbZ : ∀ j ∉ P, b j = 0 := by
    intro j hj
    have := cform_step2 c b hM x₀ (Pi.single j 1)
    rw [g2' j hj, g0, bil_single_single, hMZ j hj, bil_single, dotProduct_single] at this
    have h2 : ∑ l, x₀ l * M l j = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : l = j
      · subst h; rw [hMZ l hj, mul_zero]
      · rw [hoff l j h, mul_zero]
    rw [h2] at this
    linarith
  have hbP : ∀ i ∈ P, b i = 0 := by
    intro i hi
    set x' : ι → ℝ := Function.update x₀ i 0 with hx'
    have e1 : cform c b M (Pi.single i (ω i) + x') = 0 := by
      apply hpt
      intro l
      by_cases h : l = i
      · subst h; right; left; simp only [Pi.add_apply, Pi.single_eq_same, hx',
          Function.update_self, add_zero, hx₀, hd, if_pos hi]; ring
      · left; simp [Pi.single_apply, h, hx', Function.update_of_ne h]
    have e2 : cform c b M (Pi.single i (-ω i) + x') = 0 := by
      apply hpt
      intro l
      by_cases h : l = i
      · subst h; left; simp [hx', hx₀, hi]
      · left; simp [Pi.single_apply, h, hx', Function.update_of_ne h]
    have e3 := cform_flip c b hM x' i (ω i)
    rw [e1, e2] at e3
    have h2 : ∑ l, x' l * M l i = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : l = i
      · subst h; simp [hx']
      · rw [hoff l i h, mul_zero]
    rw [h2] at e3
    have : ω i * b i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (hω i hi)
  have hb : ∀ i, b i = 0 := fun i => by
    by_cases hi : i ∈ P
    · exact hbP i hi
    · exact hbZ i hi
  have hMz : ∀ i j, i ≠ j ∨ i ∉ P → M i j = 0 := by
    intro i j h
    by_cases hij : i = j
    · subst hij; exact hMZ i (h.resolve_left (fun h => h rfl))
    · exact hoff i j hij
  refine ⟨fun i => M i i, fun x => ?_⟩
  have e0 := g0
  rw [cform_diag c b P hb hMz] at e0
  rw [cform_diag c b P hb hMz]
  have h3 : ∑ i ∈ P, M i i * x₀ i ^ 2 = ∑ i ∈ P, M i i * ω i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hx₀, hi]
  rw [h3] at e0
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end DistanceFields
