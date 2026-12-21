import DistanceFields.Normal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial Matrix IntermediateField
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Quadratic functions, defect, squared distances -/

/-- The functions `x ↦ x i` and the constant function `1` on `ℝ^ι`. -/
def hcoord (p : ι ⊕ Unit) : (ι → ℝ) → ℝ := fun x => Sum.elim x (fun _ => 1) p

/-- Polynomial functions of degree at most one. -/
def affFun (ι : Type) [Fintype ι] : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range (hcoord (ι := ι)))

/-- Polynomial functions of degree at most two on `ℝ^ι`: the real span of all products of two of
the functions `1, x₁, …, x_r`. -/
def quadFun (ι : Type) [Fintype ι] : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun p : (ι ⊕ Unit) × (ι ⊕ Unit) => hcoord p.1 * hcoord p.2)

/-- The polynomial functions of degree at most two that vanish on `S`. -/
def vanishing (S : Set (ι → ℝ)) : Submodule ℝ ((ι → ℝ) → ℝ) where
  carrier := {f | f ∈ quadFun ι ∧ ∀ x ∈ S, f x = 0}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨add_mem hf hg, fun x hx => by simp [hf' x hx, hg' x hx]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨Submodule.smul_mem _ c hf, fun x hx => by simp [hf' x hx]⟩

/-- The defect `δ(S)`: the dimension of the space of polynomial functions of degree at most two
vanishing on `S`. -/
def defect (S : Set (ι → ℝ)) : ℕ := Module.finrank ℝ (vanishing S)

/-- The squared Euclidean distance. -/
def sqDist (a b : ι → ℝ) : ℝ := ∑ i, (a i - b i) ^ 2

/-- The field generated over `ℚ` by all squared distances between points of `A ∪ B`. -/
def distField (A B : Set (ι → ℝ)) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {x | ∃ p ∈ A ∪ B, ∃ q ∈ A ∪ B, x = sqDist p q}

theorem sqDist_eq (a b : ι → ℝ) : sqDist a b = (a - b) ⬝ᵥ (a - b) := by
  simp only [sqDist, dotProduct, Pi.sub_apply]; apply Finset.sum_congr rfl; intros; ring

theorem sqDist_comm (a b : ι → ℝ) : sqDist a b = sqDist b a := by
  simp only [sqDist]; apply Finset.sum_congr rfl; intros; ring

instance : FiniteDimensional ℝ (quadFun ι) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance (S : Set (ι → ℝ)) : FiniteDimensional ℝ (vanishing S) :=
  Submodule.finiteDimensional_of_le (fun _ hf => hf.1 : vanishing S ≤ quadFun ι)

theorem aff_le_quad : affFun ι ≤ quadFun ι := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  apply Submodule.subset_span
  refine ⟨(p, Sum.inr ()), ?_⟩
  funext x
  simp [hcoord]

theorem mul_mem_quad {f g : (ι → ℝ) → ℝ} (hf : f ∈ affFun ι) (hg : g ∈ affFun ι) :
    f * g ∈ quadFun ι := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact Submodule.subset_span ⟨(p, q), rfl⟩
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z hx hy hz h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right x y z hx hy hz h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul_left r x y hx hy h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r x y hx hy h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

/-- An affine coordinate change is a family of affine functions. -/
theorem coord_mem_aff (T : Matrix ι ι ℝ) (s₀ : ι → ℝ) (i : ι) :
    (fun a : ι → ℝ => (T *ᵥ (a - s₀)) i) ∈ affFun ι := by
  have h : (fun a : ι → ℝ => (T *ᵥ (a - s₀)) i) =
      ∑ k, T i k • hcoord (Sum.inl k) - (∑ k, T i k * s₀ k) • hcoord (Sum.inr ()) := by
    funext a
    simp [mulVec, dotProduct, hcoord, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  exact sub_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- The quadratic polynomial with coefficient family `v`, evaluated at `ξ`. -/
def qf (lam : ℝ) (v : (ι × ι) ⊕ ι → ℝ) (ξ : ι → ℝ) : ℝ :=
  ξ ⬝ᵥ matOf v *ᵥ ξ + lam * (ξ ⬝ᵥ vecOf v)

theorem qf_zero_all {lam : ℝ} (hlam : lam ≠ 0) {v : (ι × ι) ⊕ ι → ℝ} (hs : (matOf v)ᵀ = matOf v)
    (h : ∀ ξ, qf lam v ξ = 0) : v = 0 := by
  have hb : ∀ i, vecOf v i = 0 ∧ matOf v i i = 0 := by
    intro i
    have h1 := h (Pi.single i 1)
    have h2 := h (-(Pi.single i 1))
    simp only [qf, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_single_one,
      single_one_dotProduct, col_apply] at h1 h2
    have h3 : lam * vecOf v i = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_left hlam
    exact ⟨h4, by rw [h4] at h1; simpa using h1⟩
  have hm : ∀ i j, matOf v i j = 0 := by
    intro i j
    have h1 := h (Pi.single i 1 + Pi.single j 1)
    simp only [qf, mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one,
      single_one_dotProduct, col_apply, (hb i).1, (hb j).1, (hb i).2, (hb j).2] at h1
    have h2 : matOf v j i = matOf v i j := congrFun (congrFun hs i) j
    rw [h2] at h1
    linarith
  funext l
  rcases l with ⟨i, j⟩ | i
  · exact hm i j
  · exact (hb i).1

/-- **Affine invariance, in the form needed.** If `T (a - s₀)` is a rational point of `X` for
every `a ∈ S`, the space of forms vanishing on `X` embeds into the space of quadratic functions
vanishing on `S`. -/
theorem formSpace_le_defect (S : Set (ι → ℝ)) (s₀ : ι → ℝ) {T T' : Matrix ι ι ℝ} (hT : T * T' = 1)
    (X : Set (ι → ℚ)) (hX : ∀ a ∈ S, ∃ x ∈ X, liftQ x = T *ᵥ (a - s₀)) {lam : ℝ}
    (hlam : lam ≠ 0) : Module.finrank ℝ (formSpace X lam) ≤ defect S := by
  let Ψ₀ : ((ι × ι) ⊕ ι → ℝ) →ₗ[ℝ] ((ι → ℝ) → ℝ) :=
    { toFun := fun v a => qf lam v (T *ᵥ (a - s₀))
      map_add' := by
        intro v w
        funext a
        have hm : matOf (v + w) = matOf v + matOf w := by ext i j; rfl
        have hb : vecOf (v + w) = vecOf v + vecOf w := by ext i; rfl
        simp only [qf, hm, hb, add_mulVec, dotProduct_add, Pi.add_apply]
        ring_nf
      map_smul' := by
        intro c v
        funext a
        have hm : matOf (c • v) = c • matOf v := by ext i j; rfl
        have hb : vecOf (c • v) = c • vecOf v := by ext i; rfl
        simp only [qf, hm, hb, smul_mulVec, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring_nf }
  have hmem : ∀ v ∈ formSpace X lam, Ψ₀ v ∈ vanishing S := by
    intro v hv
    refine ⟨?_, fun a ha => ?_⟩
    · have h : Ψ₀ v = ∑ i, ∑ j, matOf v i j •
          ((fun a : ι → ℝ => (T *ᵥ (a - s₀)) i) * (fun a : ι → ℝ => (T *ᵥ (a - s₀)) j)) +
          lam • ∑ i, vecOf v i • (fun a : ι → ℝ => (T *ᵥ (a - s₀)) i) := by
        funext a
        simp only [Ψ₀, LinearMap.coe_mk, AddHom.coe_mk, qf, dotProduct, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        congr 1
        · apply Finset.sum_congr rfl; intro i _
          simp only [mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring_nf
        · congr 1
          apply Finset.sum_congr rfl; intro i _
          ring_nf
      rw [h]
      refine add_mem (sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _
        (mul_mem_quad (coord_mem_aff T s₀ i) (coord_mem_aff T s₀ j))) (Submodule.smul_mem _ _
        (sum_mem fun i _ => Submodule.smul_mem _ _ (aff_le_quad (coord_mem_aff T s₀ i))))
    · obtain ⟨x, hx, hxa⟩ := hX a ha
      show qf lam v (T *ᵥ (a - s₀)) = 0
      rw [← hxa]
      exact hv.2 x hx
  let Ψ : formSpace X lam →ₗ[ℝ] vanishing S := Ψ₀.restrict hmem
  have inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : Ψ₀ v.1 = 0 := congrArg Subtype.val hv
    apply Subtype.ext
    apply qf_zero_all hlam v.2.1
    intro ξ
    have := congrFun h0 (s₀ + T' *ᵥ ξ)
    simpa [Ψ₀, mulVec_mulVec, hT] using this
  exact LinearMap.finrank_le_finrank_of_injective inj

end DistanceFields
