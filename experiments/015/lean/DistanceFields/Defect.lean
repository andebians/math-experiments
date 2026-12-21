import DistanceFields.Geometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace DistanceFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Monotonicity of the defect, thinning, affine span, dimension of `quadFun` -/

theorem vanishing_mono {S T : Set (ι → ℝ)} (h : S ⊆ T) : vanishing T ≤ vanishing S :=
  fun _ hf => ⟨hf.1, fun x hx => hf.2 x (h hx)⟩

theorem defect_mono {S T : Set (ι → ℝ)} (h : S ⊆ T) : defect T ≤ defect S :=
  Submodule.finrank_mono (vanishing_mono h)

theorem defect_le_insert (a : ι → ℝ) (S : Set (ι → ℝ)) : defect S ≤ defect (insert a S) + 1 := by
  let e : vanishing S →ₗ[ℝ] ℝ :=
    { toFun := fun f => f.1 a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_range_add_finrank_ker e
  have h2 : Module.finrank ℝ (LinearMap.range e) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range e)
    simpa using this
  have h3 : Module.finrank ℝ (LinearMap.ker e) ≤ defect (insert a S) := by
    let j : LinearMap.ker e →ₗ[ℝ] vanishing (insert a S) :=
      LinearMap.codRestrict (vanishing (insert a S))
        ((vanishing S).subtype.comp (LinearMap.ker e).subtype) (by
          intro x
          refine ⟨x.1.2.1, ?_⟩
          intro y hy
          rcases hy with rfl | hy
          · exact x.2
          · exact x.1.2.2 y hy)
    have hj : Function.Injective j := by
      intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext this)
    exact LinearMap.finrank_le_finrank_of_injective hj
  unfold defect at h3 ⊢
  omega

/-- A finite subset with the same vanishing space, containing a given finite subset. -/
theorem exists_finite_vanishing_eq (S T : Set (ι → ℝ)) (hT : T.Finite) (hTS : T ⊆ S) :
    ∃ S₀ : Set (ι → ℝ), T ⊆ S₀ ∧ S₀ ⊆ S ∧ S₀.Finite ∧ vanishing S₀ = vanishing S := by
  classical
  let P : ℕ → Prop := fun n => ∃ S₀ : Set (ι → ℝ), T ⊆ S₀ ∧ S₀ ⊆ S ∧ S₀.Finite ∧ defect S₀ = n
  have hP : ∃ n, P n := ⟨defect T, T, subset_rfl, hTS, hT, rfl⟩
  obtain ⟨S₀, h1, h2, h3, h4⟩ := Nat.find_spec hP
  refine ⟨S₀, h1, h2, h3, le_antisymm ?_ (vanishing_mono h2)⟩
  intro f hf
  refine ⟨hf.1, fun a ha => ?_⟩
  have hmin : Nat.find hP ≤ defect (insert a S₀) :=
    Nat.find_min' hP ⟨insert a S₀, h1.trans (Set.subset_insert _ _),
      Set.insert_subset ha h2, h3.insert a, rfl⟩
  have heq : vanishing (insert a S₀) = vanishing S₀ :=
    Submodule.eq_of_le_of_finrank_le (vanishing_mono (Set.subset_insert _ _)) (by
      show defect S₀ ≤ defect (insert a S₀)
      omega)
  have hf' : f ∈ vanishing (insert a S₀) := heq ▸ hf
  exact hf'.2 a (Set.mem_insert _ _)

theorem exists_defect_aux (R : Set (ι → ℝ)) (hR : R.Finite) :
    ∀ (T : Set (ι → ℝ)) (d : ℕ), defect (T ∪ R) ≤ d → d ≤ defect T →
      ∃ S' : Set (ι → ℝ), T ⊆ S' ∧ S' ⊆ T ∪ R ∧ defect S' = d := by
  induction R, hR using Set.Finite.induction_on with
  | empty =>
    intro T d h1 h2
    rw [Set.union_empty] at h1
    exact ⟨T, subset_rfl, by simp, le_antisymm h1 h2⟩
  | @insert a R _ _ ih =>
    intro T d h1 h2
    by_cases h : d ≤ defect (insert a T)
    · have hu : insert a T ∪ R = T ∪ insert a R := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
      obtain ⟨S', h3, h4, h5⟩ := ih (insert a T) d (by rw [hu]; exact h1) h
      exact ⟨S', (Set.subset_insert _ _).trans h3, by rw [← hu]; exact h4, h5⟩
    · have := defect_le_insert a T
      exact ⟨T, subset_rfl, Set.subset_union_left, by omega⟩

/-- Thinning: every defect between that of a finite set and that of a subset occurs in between. -/
theorem exists_defect_eq (S T : Set (ι → ℝ)) (hS : S.Finite) (hTS : T ⊆ S) (d : ℕ)
    (h1 : defect S ≤ d) (h2 : d ≤ defect T) :
    ∃ S' : Set (ι → ℝ), T ⊆ S' ∧ S' ⊆ S ∧ defect S' = d := by
  have hu : T ∪ S \ T = S := Set.union_sdiff_cancel hTS
  have := exists_defect_aux (S \ T) (hS.subset Set.sdiff_subset) T d (by rw [hu]; exact h1) h2
  rwa [hu] at this

theorem affineSpan_eq_top_of_affFun (S : Set (ι → ℝ))
    (h : ∀ f ∈ affFun ι, (∀ x ∈ S, f x = 0) → f = 0) : affineSpan ℝ S = ⊤ := by
  have hne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty] at hS
    have := h (hcoord (Sum.inr ())) (Submodule.subset_span ⟨_, rfl⟩) (by simp [hS])
    have := congrFun this 0
    simp [hcoord] at this
  obtain ⟨p, hp⟩ := hne
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨p, hp⟩]
  by_contra hV
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hV)
  let c : ι → ℝ := fun i => φ fun j => if i = j then 1 else 0
  have hφx : ∀ x : ι → ℝ, φ x = ∑ i, x i * c i := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ φ x]; rfl
  have hf : (fun x : ι → ℝ => φ (x - p)) ∈ affFun ι := by
    have : (fun x : ι → ℝ => φ (x - p)) =
        ∑ i, c i • hcoord (Sum.inl i) - φ p • hcoord (Sum.inr ()) := by
      funext x
      rw [map_sub, hφx x]
      simp [hcoord, mul_comm]
    rw [this]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have h0 := h _ hf (fun x hx => by
    have : x - p ∈ vectorSpan ℝ S := by
      rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hx hp
    exact hφ this)
  apply φ0
  refine LinearMap.ext fun v => ?_
  have := congrFun h0 (v + p)
  simpa using this

theorem exists_card_affineSpan (S : Set (ι → ℝ)) (hS : affineSpan ℝ S = ⊤) :
    ∃ T : Finset (ι → ℝ), (↑T : Set (ι → ℝ)) ⊆ S ∧ affineSpan ℝ (↑T : Set (ι → ℝ)) = ⊤ ∧
      T.card = Fintype.card ι + 1 := by
  classical
  obtain ⟨t, hts, hspan, hind⟩ := exists_affineIndependent ℝ (ι → ℝ) S
  have hfin : t.Finite := (finiteDimensional_iff_setFinite ℝ hind).mp inferInstance
  have : Fintype t := hfin.fintype
  refine ⟨t.toFinset, by simpa using hts, by simpa [hS] using hspan, ?_⟩
  have h1 := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
    (by rw [Subtype.range_coe]; rw [hspan, hS])
  rw [Set.toFinset_card, h1, Module.finrank_fintype_fun_eq_card]

theorem finrank_quadFun_le (T : Finset (ι → ℝ)) :
    Module.finrank ℝ (quadFun ι) ≤ defect (↑T : Set (ι → ℝ)) + T.card := by
  let e : quadFun ι →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f t => f.1 t.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_range_add_finrank_ker e
  have h2 : Module.finrank ℝ (LinearMap.range e) ≤ T.card := by
    have := Submodule.finrank_le (LinearMap.range e)
    simpa using this
  have h3 : Module.finrank ℝ (LinearMap.ker e) ≤ defect (↑T : Set (ι → ℝ)) := by
    let j : LinearMap.ker e →ₗ[ℝ] vanishing (↑T : Set (ι → ℝ)) :=
      LinearMap.codRestrict (vanishing (↑T : Set (ι → ℝ)))
        ((quadFun ι).subtype.comp (LinearMap.ker e).subtype) (by
          intro x
          refine ⟨x.1.2, ?_⟩
          intro y hy
          exact congrFun x.2 ⟨y, hy⟩)
    have hj : Function.Injective j := by
      intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext this)
    exact LinearMap.finrank_le_finrank_of_injective hj
  omega

/-- The spanning functions of `quadFun`, indexed by unordered pairs. -/
def quadGen (s : Sym2 (ι ⊕ Unit)) : (ι → ℝ) → ℝ :=
  Sym2.lift ⟨fun p q => hcoord p * hcoord q, fun _ _ => mul_comm _ _⟩ s

theorem quadFun_eq_span : quadFun ι = Submodule.span ℝ (Set.range (quadGen (ι := ι))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨s(p.1, p.2), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    induction s using Sym2.ind with
    | _ p q => exact Submodule.subset_span ⟨(p, q), rfl⟩

/-- Difference functionals dual to the spanning functions. -/
def quadDual (f : (ι → ℝ) → ℝ) : (ι ⊕ Unit) → (ι ⊕ Unit) → ℝ
  | Sum.inr _, Sum.inr _ => f 0
  | Sum.inl i, Sum.inr _ => (f (Pi.single i 1) - f (-Pi.single i 1)) / 2
  | Sum.inr _, Sum.inl i => (f (Pi.single i 1) - f (-Pi.single i 1)) / 2
  | Sum.inl i, Sum.inl j =>
    if i = j then (f (Pi.single i 1) + f (-Pi.single i 1)) / 2 - f 0
    else f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) - f (Pi.single j 1) + f 0

theorem quadDual_comm (f : (ι → ℝ) → ℝ) (p q : ι ⊕ Unit) : quadDual f p q = quadDual f q p := by
  rcases p with i | u <;> rcases q with j | v
  · simp only [quadDual]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]
      rw [add_comm (Pi.single i (1:ℝ) : ι → ℝ)]; ring
  · rfl
  · rfl
  · rfl

theorem quadDual_gen (p q p' q' : ι ⊕ Unit) :
    quadDual (hcoord p * hcoord q) p' q' = if s(p', q') = s(p, q) then 1 else 0 := by
  rcases p with i | u <;> rcases q with j | v <;> rcases p' with k | w <;> rcases q' with l | x <;>
    simp only [quadDual, hcoord, Pi.mul_apply, Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff,
      Sum.inl.injEq, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.single_apply,
      reduceCtorEq, and_false, false_and, or_self, ite_false, and_true, true_and, and_self] <;>
    (try split_ifs) <;> (try simp_all) <;> (try (exfalso; tauto))

theorem finrank_quadFun_ge :
    (Fintype.card ι + 1) * (Fintype.card ι + 2) / 2 ≤ Module.finrank ℝ (quadFun ι) := by
  let D : quadFun ι →ₗ[ℝ] (Sym2 (ι ⊕ Unit) → ℝ) :=
    { toFun := fun f s => Sym2.lift ⟨quadDual f.1, quadDual_comm f.1⟩ s
      map_add' := by
        intro f g; funext s
        induction s using Sym2.ind with
        | _ p q =>
          rcases p with i | u <;> rcases q with j | v <;>
            simp only [Sym2.lift_mk, quadDual, Pi.add_apply, Submodule.coe_add] <;>
            (try split_ifs) <;> ring
      map_smul' := by
        intro c f; funext s
        induction s using Sym2.ind with
        | _ p q =>
          rcases p with i | u <;> rcases q with j | v <;>
            simp only [Sym2.lift_mk, quadDual, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
              RingHom.id_apply] <;>
            (try split_ifs) <;> ring }
  have hmem : ∀ s : Sym2 (ι ⊕ Unit), quadGen s ∈ quadFun ι := fun s => by
    rw [quadFun_eq_span]; exact Submodule.subset_span ⟨s, rfl⟩
  have hD : ∀ s s' : Sym2 (ι ⊕ Unit),
      D ⟨quadGen s, hmem s⟩ s' = if s' = s then 1 else 0 := by
    intro s s'
    induction s using Sym2.ind with
    | _ p q =>
      induction s' using Sym2.ind with
      | _ p' q' => exact quadDual_gen p q p' q'
  have hsurj : Function.Surjective D := by
    intro c
    refine ⟨∑ s, c s • ⟨quadGen s, hmem s⟩, ?_⟩
    funext s'
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Nat.choose_two_right] at h
  simpa [mul_comm] using h

theorem finrank_quadFun :
    Module.finrank ℝ (quadFun ι) = (Fintype.card ι + 1) * (Fintype.card ι + 2) / 2 := by
  apply le_antisymm _ finrank_quadFun_ge
  have h := finrank_range_le_card (R := ℝ) (quadGen (ι := ι))
  unfold Set.finrank at h
  rw [← quadFun_eq_span, Sym2.card, Nat.choose_two_right] at h
  simpa [mul_comm] using h

end DistanceFields
