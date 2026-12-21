import Mathlib
set_option autoImplicit false
noncomputable section
open Matrix
namespace DistanceFields

/-- A `ℚ`-linear map on `ℝ` commutes with multiplication by a rational number. -/
theorem lin_rat {k : Type*} [AddCommGroup k] [Module ℚ k] (L : ℝ →ₗ[ℚ] k) (q : ℚ) (v : ℝ) :
    L ((q : ℝ) * v) = q • L v := by
  rw [← Rat.smul_def, map_smul]

theorem lin_rat' {k : Type*} [AddCommGroup k] [Module ℚ k] (L : ℝ →ₗ[ℚ] k) (q : ℚ) (v : ℝ) :
    L (v * (q : ℝ)) = q • L v := by
  rw [mul_comm, lin_rat]

/-- Dual functionals of a `ℚ`-linearly independent set of real numbers. -/
theorem exists_dual {b : Set ℝ} (hb : LinearIndepOn ℚ id b) {β : ℝ} (hβ : β ∈ b) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, L β = 1 ∧ ∀ γ ∈ b, γ ≠ β → L γ = 0 := by
  have hn : β ∉ Submodule.span ℚ (b \ {β}) :=
    ((hb.mono (Set.sdiff_subset (t := {β}))).notMem_span_iff_id (a := β)).mpr
      ⟨by rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hβ], fun h => h.2 rfl⟩
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨(f β)⁻¹ • f, by simp [hf], fun γ hγ hne => ?_⟩
  have : f γ = 0 := hker (Submodule.subset_span ⟨hγ, hne⟩)
  simp [this]

/-- An irrational number is separated from `1` by a `ℚ`-linear functional. -/
theorem exists_sep {θ : ℝ} (hθ : ∀ q : ℚ, θ ≠ q) : ∃ L : ℝ →ₗ[ℚ] ℚ, L 1 = 0 ∧ L θ = 1 := by
  have hn : θ ∉ Submodule.span ℚ ({1} : Set ℝ) := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact hθ q (by rw [← hq, Rat.smul_def, mul_one])
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨(f θ)⁻¹ • f, ?_, by simp [hf]⟩
  have : f 1 = 0 := hker (Submodule.subset_span rfl)
  simp [this]

/-- **Rank transfer.** Let `p` be a finite family of real numbers and `N` a real subspace that
contains the entrywise image of `p` under every `ℚ`-linear functional killing `1`. Then the
`ℚ`-span of `1` and the entries of `p` has dimension at most `1 + dim N`. -/
theorem rank_transfer {m : Type*} [Finite m] (p : m → ℝ) (N : Submodule ℝ (m → ℝ))
    (h : ∀ L : ℝ →ₗ[ℚ] ℚ, L 1 = 0 → (fun i => ((L (p i) : ℚ) : ℝ)) ∈ N) :
    Module.finrank ℚ (Submodule.span ℚ (insert 1 (Set.range p))) ≤ 1 + Module.finrank ℝ N := by
  classical
  have ht : (insert (1 : ℝ) (Set.range p)).Finite := (Set.finite_range p).insert 1
  have hs : LinearIndepOn ℚ id ({1} : Set ℝ) := by
    rw [linearIndepOn_singleton_iff]; exact one_ne_zero
  obtain ⟨b, hbt, hsb, hspan, hli⟩ :=
    exists_linearIndepOn_id_extension hs (Set.singleton_subset_iff.mpr (Set.mem_insert 1 _))
  have h1 : (1 : ℝ) ∈ b := hsb rfl
  have hbf : b.Finite := ht.subset hbt
  have hsp : Submodule.span ℚ b = Submodule.span ℚ (insert 1 (Set.range p)) :=
    le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.mpr hspan)
  have := hbf.fintype
  have := (hbf.subset (Set.sdiff_subset (t := {(1 : ℝ)}))).fintype
  rw [← hsp, finrank_span_set_eq_card hli, ← Set.ncard_eq_toFinset_card',
    ← Set.ncard_sdiff_singleton_add_one h1 hbf, add_comm]
  apply Nat.add_le_add_left
  have hmem : ∀ β : ↥(b \ {(1 : ℝ)}), ∃ l, p l = β.1 := by
    intro β
    rcases hbt β.2.1 with h | h
    · exact (β.2.2 h).elim
    · exact h
  choose l hl using hmem
  have hdual : ∀ β : ↥(b \ {(1 : ℝ)}), ∃ L : ℝ →ₗ[ℚ] ℚ, L β.1 = 1 ∧ ∀ γ ∈ b, γ ≠ β.1 → L γ = 0 :=
    fun β => exists_dual hli β.2.1
  choose L hL1 hL0 using hdual
  let v : ↥(b \ {(1 : ℝ)}) → N := fun β =>
    ⟨fun i => ((L β (p i) : ℚ) : ℝ), h (L β) (hL0 β 1 h1 (fun e => β.2.2 e.symm))⟩
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg β₀
    have e := congrFun (congrArg Subtype.val hg) (l β₀)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v, Submodule.coe_zero, Pi.zero_apply, hl] at e
    rw [Finset.sum_eq_single β₀] at e
    · simpa [hL1] using e
    · intro β _ hne
      rw [hL0 β β₀.1 β₀.2.1 (fun e => hne (Subtype.ext e.symm))]
      simp
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  have := li.fintype_card_le_finrank
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card]

end DistanceFields
