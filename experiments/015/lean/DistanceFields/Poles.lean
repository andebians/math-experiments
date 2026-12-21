import DistanceFields.Geometry
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
namespace DistanceFields

/-! ## Poles and partial fractions for a totally real field

For a totally real number field `F ⊂ ℝ` of degree `k + 1 ≥ 2` we produce a primitive element `θ`,
rational poles `s i < θ`, positive rational residues `ρ i` and a rational `C` with
`θ + ∑ ρ i / (θ - s i) = C`, one of the residues being a rational square. -/

/-- Partial fractions for a monic polynomial of degree `|J| + 1` and `|J|` distinct poles,
evaluated at a real root. -/
theorem partial_fractions {J : Type} [Fintype J] [DecidableEq J] (f : ℚ[X]) (hf : f.Monic)
    (hdeg : f.natDegree = Fintype.card J + 1) (s : J → ℚ) (hs : Function.Injective s) (θ : ℝ)
    (hθ : aeval θ f = 0) (hne : ∀ j, θ - s j ≠ 0) :
    ∃ C : ℚ, θ + ∑ j, ((f.eval (s j) / ∏ j' ∈ Finset.univ.erase j, (s j - s j') : ℚ) : ℝ) /
      (θ - s j) = C := by
  set g : ℚ[X] := ∏ j : J, (X - C (s j)) with hg
  have gm : g.Monic := monic_prod_X_sub_C s Finset.univ
  have gdeg : g.natDegree = Fintype.card J := by
    rw [hg, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (s j))]; simp
  have geval : ∀ j, g.eval (s j) = 0 := by
    intro j; rw [hg, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hdiv := modByMonic_add_div f g
  have qdeg : (f /ₘ g).natDegree = 1 := by rw [natDegree_divByMonic f gm, hdeg, gdeg]; omega
  have qm : (f /ₘ g).Monic := by
    have h1 : (f /ₘ g).leadingCoeff = f.leadingCoeff := by
      apply leadingCoeff_divByMonic_of_monic gm
      rw [degree_eq_natDegree gm.ne_zero, degree_eq_natDegree hf.ne_zero, hdeg, gdeg]
      exact_mod_cast Nat.le_succ _
    rw [Monic, h1]; exact hf
  obtain ⟨a, hq⟩ : ∃ a, f /ₘ g = X + C a := ⟨_, qm.eq_X_add_C qdeg⟩
  have rdeg : (f %ₘ g).degree < (Finset.univ : Finset J).card := by
    have := degree_modByMonic_lt f gm
    rwa [degree_eq_natDegree gm.ne_zero, gdeg] at this
  have reval : ∀ j ∈ (Finset.univ : Finset J), (f %ₘ g).eval (s j) = f.eval (s j) := by
    intro j _
    have := congrArg (eval (s j)) hdiv
    simpa [geval j] using this
  have hr := Lagrange.eq_interpolate_of_eval_eq (r := fun j => f.eval (s j))
    (s := Finset.univ) (v := s) hs.injOn rdeg reval
  have h1 := congrArg (aeval θ) hdiv
  rw [hθ, hr, hq] at h1
  simp only [map_add, map_mul, aeval_X, aeval_C, Lagrange.interpolate_apply, Lagrange.basis,
    Lagrange.basisDivisor, map_sum, map_prod, map_sub, hg, eq_ratCast] at h1
  set G : ℝ := ∏ j : J, (θ - s j) with hG
  have G0 : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  have key : ∀ j, ((f.eval (s j) : ℚ) : ℝ) * ∏ j' ∈ Finset.univ.erase j,
      ((((s j - s j')⁻¹ : ℚ) : ℝ) * (θ - s j')) =
      G * (((f.eval (s j) / ∏ j' ∈ Finset.univ.erase j, (s j - s j') : ℚ) : ℝ) / (θ - s j)) := by
    intro j
    have hGj : (θ - s j) * ∏ j' ∈ Finset.univ.erase j, (θ - s j') = G :=
      Finset.mul_prod_erase Finset.univ (fun j => θ - (s j : ℝ)) (Finset.mem_univ j)
    rw [Finset.prod_mul_distrib, ← hGj]
    push_cast
    rw [Finset.prod_inv_distrib, div_eq_mul_inv, div_eq_mul_inv]
    have := mul_inv_cancel₀ (hne j)
    generalize (∏ j' ∈ Finset.univ.erase j, (θ - (s j' : ℝ))) = P
    generalize (∏ j' ∈ Finset.univ.erase j, ((s j : ℝ) - (s j' : ℝ)))⁻¹ = D
    linear_combination (-((f.eval (s j) : ℚ) : ℝ) * D * P) * this
  refine ⟨-a, ?_⟩
  rw [Finset.sum_congr rfl (fun j _ => key j), ← Finset.mul_sum] at h1
  have h2 : G * (∑ j, ((f.eval (s j) / ∏ j' ∈ Finset.univ.erase j, (s j - s j') : ℚ) : ℝ) /
      (θ - s j) + (θ + a)) = 0 := by rw [mul_add]; exact h1
  have h3 := (mul_eq_zero.mp h2).resolve_left G0
  rw [Rat.cast_neg]
  linarith

/-- Poles chosen just below the conjugates are pairwise distinct. -/
theorem poles_inj {J : Type} (c s : J → ℝ) (ha : ∀ j, s j < c j)
    (hb : ∀ j j', c j' < c j → c j' < s j) (hc : Function.Injective c) :
    Function.Injective s := by
  intro j j' h
  by_contra hne
  rcases lt_or_gt_of_ne (hc.ne hne) with h1 | h1
  · linarith [hb j' j h1, ha j]
  · linarith [hb j j' h1, ha j']

/-- The residues are positive. -/
theorem rho_pos {J : Type} [Fintype J] [DecidableEq J] (c : J → ℝ) (θ : ℝ) (s : J → ℝ)
    (hθ : ∀ j, c j < θ) (ha : ∀ j, s j < c j) (hb : ∀ j j', c j' < c j → c j' < s j)
    (hc : Function.Injective c) (j : J) :
    0 < ((s j - θ) * ∏ j', (s j - c j')) / ∏ j' ∈ Finset.univ.erase j, (s j - s j') := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, mul_div_assoc,
    ← Finset.prod_div_distrib]
  apply mul_pos
  · exact mul_pos_of_neg_of_neg (by linarith [hθ j, ha j]) (by linarith [ha j])
  · apply Finset.prod_pos
    intro j' hj'
    have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
    rcases lt_or_gt_of_ne (hc.ne hne) with h | h
    · exact div_pos (by linarith [hb j j' h]) (by linarith [hb j j' h, ha j'])
    · exact div_pos_of_neg_of_neg (by linarith [ha j]) (by linarith [hb j' j h, ha j])

/-- The inclusion `F ⊆ ℝ ⊆ ℂ` as an embedding. -/
def incl (F : IntermediateField ℚ ℝ) : F →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp F.val

theorem incl_apply (F : IntermediateField ℚ ℝ) (x : F) : incl F x = ((x : ℝ) : ℂ) := rfl

theorem emb_real (F : IntermediateField ℚ ℝ) (htr : ∀ σ : F →+* ℂ, ∀ x, (σ x).im = 0)
    (ψ : F →ₐ[ℚ] ℂ) (x : F) : ψ x = (((ψ x).re : ℝ) : ℂ) :=
  Complex.ext rfl (by simpa using htr ψ.toRingHom x)

/-- A positive element of `F` that dominates the absolute values of its other conjugates. -/
theorem exists_dominant (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (htr : ∀ σ : F →+* ℂ, ∀ x, (σ x).im = 0) :
    ∃ η : F, 0 < (η : ℝ) ∧ ∀ ψ : F →ₐ[ℚ] ℂ, ψ ≠ incl F → |(ψ η).re| < (η : ℝ) := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have hA : ∀ x : F, ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Splits := fun _ => IsAlgClosed.splits _
  have hinj := (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ hA α (incl F)).mp hα
  let d : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ => if (ψ α).re = α then 1 else |(ψ α).re - α|
  have dpos : ∀ ψ, 0 < d ψ := by
    intro ψ
    simp only [d]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨ψ₀, -, hmin⟩ := Finset.exists_min_image Finset.univ d ⟨incl F, Finset.mem_univ _⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (α : ℝ) < α + d ψ₀ / 2 by linarith [dpos ψ₀])
  let η : F := (algebraMap ℚ F q - α)⁻¹
  have hη : (η : ℝ) = ((q : ℝ) - α)⁻¹ := by simp [η]
  refine ⟨η, by rw [hη]; exact inv_pos.mpr (by linarith), ?_⟩
  intro ψ hψ
  have h1 : ψ η = ((q : ℂ) - ψ α)⁻¹ := by simp [η]
  have hre := emb_real F htr ψ α
  have h2 : ψ η = ((((q : ℝ) - (ψ α).re)⁻¹ : ℝ) : ℂ) := by
    rw [h1]; conv_lhs => rw [hre]
    push_cast; rfl
  have h3 : (ψ η).re = ((q : ℝ) - (ψ α).re)⁻¹ := by rw [h2, Complex.ofReal_re]
  have hne : (ψ α).re ≠ α := by
    intro h
    apply hψ
    exact (hinj ψ (by rw [hre, h]; rfl)).symm
  have hd : d ψ = |(ψ α).re - α| := by simp [d, hne]
  have hm := hmin ψ (Finset.mem_univ _)
  rw [h3, hη, abs_inv]
  have t1 := abs_sub_le (ψ α).re q α
  have t2 : |(q : ℝ) - α| = q - α := abs_of_pos (by linarith)
  have t3 : |(ψ α).re - q| = |(q : ℝ) - (ψ α).re| := abs_sub_comm _ _
  have hlow : (q : ℝ) - α < |(q : ℝ) - (ψ α).re| := by linarith
  exact (inv_lt_inv₀ (lt_trans (by linarith) hlow) (by linarith)).mpr hlow

theorem exists_poles (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (htr : ∀ σ : F →+* ℂ, ∀ x, (σ x).im = 0) (k : ℕ) (hk : Module.finrank ℚ F = k + 1)
    (hk1 : 1 ≤ k) :
    ∃ (θ : ℝ) (s ρ : Fin k → ℚ) (C : ℚ) (i₀ : Fin k) (κ : ℚ),
      IntermediateField.adjoin ℚ {θ} = F ∧ (∀ i, (s i : ℝ) < θ) ∧ (∀ i, 0 < ρ i) ∧
      θ + ∑ i, (ρ i : ℝ) / (θ - s i) = C ∧ 0 < κ ∧ ρ i₀ = κ ^ 2 := by
  classical
  obtain ⟨η, ηpos, hdom⟩ := exists_dominant F htr
  have hA : ∀ x : F, ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Splits := fun _ => IsAlgClosed.splits _
  have η0 : η ≠ 0 := by rintro rfl; simp at ηpos
  let c : (F →ₐ[ℚ] ℂ) → ℝ := fun ψ => (ψ η).re ^ 2
  let θF : F := η ^ 2
  let θ : ℝ := ((θF : F) : ℝ)
  have hθ2 : θ = (η : ℝ) ^ 2 := by simp [θ, θF]
  have hψθ : ∀ ψ : F →ₐ[ℚ] ℂ, ψ θF = ((c ψ : ℝ) : ℂ) := by
    intro ψ
    simp only [θF, c, map_pow]
    conv_lhs => rw [emb_real F htr ψ η]
    push_cast; rfl
  have cφ : c (incl F) = θ := by simp [c, incl_apply, hθ2]
  have clt : ∀ ψ, ψ ≠ incl F → c ψ < θ := by
    intro ψ h
    rw [hθ2]
    exact sq_lt_sq.mpr (by rw [abs_of_pos ηpos]; exact hdom ψ h)
  have cpos : ∀ ψ, 0 < c ψ := by
    intro ψ
    have h0 : (ψ η).re ≠ 0 := by
      intro h
      have := emb_real F htr ψ η
      rw [h] at this
      exact (map_ne_zero ψ).mpr η0 (by simpa using this)
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
  have hθprim : ℚ⟮θF⟯ = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ hA θF (incl F)).mpr (by
      intro ψ h
      by_contra hne
      have h1 := clt ψ (Ne.symm hne)
      rw [hψθ, hψθ, cφ] at h
      have := Complex.ofReal_injective h
      linarith)
  have cinj : Function.Injective c := by
    intro ψ ψ' h
    exact (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ hA θF ψ).mp hθprim ψ'
      (by rw [hψθ, hψθ, h])
  -- the minimal polynomial and its values
  let f : ℚ[X] := minpoly ℚ θF
  have fm : f.Monic := minpoly.monic (IsIntegral.of_finite ℚ θF)
  have fdeg : f.natDegree = k + 1 := by
    rw [← hk]; exact (Field.primitive_element_iff_minpoly_natDegree_eq ℚ θF).mp hθprim
  have cardΨ : Fintype.card (F →ₐ[ℚ] ℂ) = k + 1 := by rw [← hk]; exact AlgHom.card ℚ F ℂ
  have evinj : Function.Injective fun ψ : F →ₐ[ℚ] ℂ => ψ θF :=
    (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ hA θF).mp hθprim
  have fmap : f.map (algebraMap ℚ ℂ) = ∏ ψ : F →ₐ[ℚ] ℂ, (X - C (ψ θF)) := by
    have pm : (f.map (algebraMap ℚ ℂ)).Monic := fm.map _
    have qm : (∏ ψ : F →ₐ[ℚ] ℂ, (X - C (ψ θF))).Monic := monic_prod_X_sub_C _ _
    have pd : (f.map (algebraMap ℚ ℂ)).natDegree = k + 1 := by rw [fm.natDegree_map, fdeg]
    have qd : (∏ ψ : F →ₐ[ℚ] ℂ, (X - C (ψ θF))).natDegree = k + 1 := by
      rw [natDegree_prod_of_monic _ _ (fun ψ _ => monic_X_sub_C (ψ θF))]; simp [cardΨ]
    apply eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image fun ψ : F →ₐ[ℚ] ℂ => ψ θF)
    · rw [Finset.card_image_of_injective _ evinj, Finset.card_univ, cardΨ]
      have h1 : (f.map (algebraMap ℚ ℂ)).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree pm.ne_zero, pd]
      rw [← h1]
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree pm.ne_zero, degree_eq_natDegree qm.ne_zero, pd, qd]
      · exact pm.ne_zero
      · rw [pm.leadingCoeff, qm.leadingCoeff]
    · intro x hx
      obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_map, ← aeval_def, aeval_algHom_apply, eval_prod]
      simp only [f, minpoly.aeval, map_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ ψ) (by simp)).symm
  have feval : ∀ x : ℚ, ((f.eval x : ℚ) : ℝ) = ∏ ψ : F →ₐ[ℚ] ℂ, ((x : ℝ) - c ψ) := by
    intro x
    apply Complex.ofReal_injective
    have h := congrArg (eval (algebraMap ℚ ℂ x)) fmap
    rw [eval_map, eval₂_at_apply, eval_prod] at h
    simp only [eval_sub, eval_X, eval_C, hψθ, eq_ratCast] at h
    push_cast
    exact h
  have hθ0 : aeval θ f = 0 := by
    have := aeval_algebraMap_apply ℝ θF f
    rw [minpoly.aeval, map_zero] at this
    exact this
  -- the other embeddings
  let J : Type := {ψ : F →ₐ[ℚ] ℂ // ψ ≠ incl F}
  have cardJ : Fintype.card J = k := by
    have := Fintype.card_subtype_compl (fun ψ : F →ₐ[ℚ] ℂ => ψ = incl F)
    simp only [Fintype.card_subtype_eq, cardΨ] at this
    simpa [J] using this
  let cJ : J → ℝ := fun j => c j.1
  have cJinj : Function.Injective cJ := fun j j' h => Subtype.ext (cinj h)
  have cJlt : ∀ j, cJ j < θ := fun j => clt j.1 j.2
  have cJpos : ∀ j, 0 < cJ j := fun j => cpos j.1
  have split : ∀ x : ℝ, ∏ ψ : F →ₐ[ℚ] ℂ, (x - c ψ) = (x - θ) * ∏ j : J, (x - cJ j) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (incl F)), cφ]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase (incl F)) (by simp) (fun ψ => x - c ψ)
  obtain ⟨j1⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ cJ ⟨j1, Finset.mem_univ _⟩
  have ht : ∀ j, ∃ t : ℚ, 0 < t ∧ (j ≠ j₀ → (t : ℝ) ^ 2 < cJ j ∧
      ∀ j', cJ j' < cJ j → cJ j' < (t : ℝ) ^ 2) := by
    intro j
    by_cases hj : j = j₀
    · exact ⟨1, one_pos, fun h => absurd hj h⟩
    · have hlt : cJ j₀ < cJ j :=
        lt_of_le_of_ne (hj₀ j (Finset.mem_univ _)) (fun h => hj (cJinj h).symm)
      obtain ⟨jm, hjm, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun j' => cJ j' < cJ j) cJ ⟨j₀, by simp [hlt]⟩
      have hm : cJ jm < cJ j := (Finset.mem_filter.mp hjm).2
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt (cJpos jm).le hm)
      have tpos : (0 : ℝ) < t := lt_of_le_of_lt (Real.sqrt_nonneg _) ht1
      refine ⟨t, by exact_mod_cast tpos, fun _ => ⟨(Real.lt_sqrt tpos.le).mp ht2, fun j' hj' => ?_⟩⟩
      have h1 := hmax j' (by simp [hj'])
      have h2 : cJ jm < (t : ℝ) ^ 2 := (Real.sqrt_lt' tpos).mp ht1
      linarith
  choose t tpos ht using ht
  let s : J → ℚ := fun j => if j = j₀ then 0 else t j ^ 2
  have hs0 : s j₀ = 0 := by simp [s]
  have sa : ∀ j, (s j : ℝ) < cJ j := by
    intro j
    by_cases hj : j = j₀
    · simp [s, hj, cJpos]
    · simp only [s, hj, ↓reduceIte]; push_cast; exact (ht j hj).1
  have sb : ∀ j j', cJ j' < cJ j → cJ j' < s j := by
    intro j j' h
    by_cases hj : j = j₀
    · rw [hj] at h
      exact absurd h (not_lt.mpr (hj₀ j' (Finset.mem_univ _)))
    · simp only [s, hj, ↓reduceIte]; push_cast; exact (ht j hj).2 j' h
  have sinj : Function.Injective s := by
    intro j j' h
    exact poles_inj cJ (fun j => (s j : ℝ)) sa sb cJinj (by simp [h])
  let ρ : J → ℚ := fun j => f.eval (s j) / ∏ j' ∈ Finset.univ.erase j, (s j - s j')
  have ρpos : ∀ j, 0 < ρ j := by
    intro j
    have h : (0 : ℝ) < (ρ j : ℝ) := by
      simp only [ρ]
      push_cast
      rw [feval (s j), split]
      exact rho_pos cJ θ (fun j => (s j : ℝ)) cJlt sa sb cJinj j
    exact_mod_cast h
  obtain ⟨C₀, hC⟩ := partial_fractions f fm (by rw [fdeg, cardJ]) s sinj θ hθ0
    (fun j => (sub_pos.mpr (lt_trans (sa j) (cJlt j))).ne')
  -- the residue at the smallest conjugate is a square
  let N : ℚ := Algebra.norm ℚ η
  have hN : (N : ℝ) = ∏ ψ : F →ₐ[ℚ] ℂ, (ψ η).re := by
    apply Complex.ofReal_injective
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ η
    rw [eq_ratCast] at h
    push_cast
    rw [h]
    exact Finset.prod_congr rfl fun ψ _ => emb_real F htr ψ η
  have hnum : |f.eval 0| = N ^ 2 := by
    have h := feval 0
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [h, Finset.abs_prod, hN, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro ψ _
    simp [c]
  have hden : |∏ j' ∈ Finset.univ.erase j₀, (0 - s j')| =
      (∏ j' ∈ Finset.univ.erase j₀, t j') ^ 2 := by
    rw [Finset.abs_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j' hj'
    have : j' ≠ j₀ := Finset.ne_of_mem_erase hj'
    simp [s, this]
  have hρ0 : ρ j₀ = (N / ∏ j' ∈ Finset.univ.erase j₀, t j') ^ 2 :=
    calc ρ j₀ = |ρ j₀| := (abs_of_pos (ρpos j₀)).symm
      _ = _ := by
        simp only [ρ, hs0]
        rw [abs_div, hnum, hden, div_pow]
  have κ0 : N / ∏ j' ∈ Finset.univ.erase j₀, t j' ≠ 0 := by
    intro h
    have := ρpos j₀
    rw [hρ0, h] at this
    simp at this
  let e : J ≃ Fin k := Fintype.equivFinOfCardEq cardJ
  refine ⟨θ, fun i => s (e.symm i), fun i => ρ (e.symm i), C₀, e j₀,
    |N / ∏ j' ∈ Finset.univ.erase j₀, t j'|, ?_, fun i => lt_trans (sa _) (cJlt _),
    fun i => ρpos _, ?_, abs_pos.mpr κ0, ?_⟩
  · have h := IntermediateField.adjoin_map ℚ ({θF} : Set F) F.val
    rw [hθprim, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
      Set.image_singleton] at h
    exact h.symm
  · rw [← hC]
    congr 1
    exact Equiv.sum_comp e.symm (fun j => (ρ j : ℝ) / (θ - s j))
  · simp only [Equiv.symm_apply_apply]
    rw [hρ0, sq_abs]

end DistanceFields
