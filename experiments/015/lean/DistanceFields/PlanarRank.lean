import DistanceFields.Defect
import DistanceFields.Main

/-! Five points in general position, and distances determined by a triangle. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.Planar
open Module IntermediateField
abbrev P := Fin 2 → ℝ
abbrev RatF := (⊥ : IntermediateField ℚ ℝ)

def area (a b x : P) : ℝ :=
  (b 0 - a 0)*(x 1 - a 1) - (b 1 - a 1)*(x 0 - a 0)

theorem area_aff (a b : P) : area a b ∈ affFun (Fin 2) := by
  have m (i : Fin 2 ⊕ Unit) : hcoord i ∈ affFun (Fin 2) := Submodule.subset_span ⟨i,rfl⟩
  let u : Fin 2 ⊕ Unit := .inr ()
  have eq : area a b =
      (b 0-a 0) • (hcoord (.inl 1) - a 1 • hcoord u) -
      (b 1-a 1) • (hcoord (.inl 0) - a 0 • hcoord u) := by
    ext x
    simp [u,area,hcoord]
  rw [eq]
  exact sub_mem (Submodule.smul_mem _ _ (sub_mem (m _) (Submodule.smul_mem _ _ (m _))))
    (Submodule.smul_mem _ _ (sub_mem (m _) (Submodule.smul_mem _ _ (m _))))

def Triple (A : Set P) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ area a b c = 0

theorem rank_five {A : Set P} (e : Fin 5 ↪ A) (h : ¬ Triple A) : defect A ≤ 1 := by
  let p (i : Fin 5) : P := e i
  have nz (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      area (p i) (p j) (p k) ≠ 0 :=
    fun he => h ⟨_,(e i).2,_,(e j).2,_,(e k).2,
      fun hh => ij (e.injective (Subtype.ext hh)), fun hh => ik (e.injective (Subtype.ext hh)),
      fun hh => jk (e.injective (Subtype.ext hh)),he⟩
  let E : quadFun (Fin 2) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun f i => f.1 (p i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have single (i : Fin 5) : Pi.single i (1:ℝ) ∈ LinearMap.range E := by
    obtain ⟨a,b,c,d,hab,hcd,hai,hbi,hci,hdi,cover⟩ :
        ∃ a b c d : Fin 5, a ≠ b ∧ c ≠ d ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i ∧
          ∀ j : Fin 5, j ≠ i → j = a ∨ j = b ∨ j = c ∨ j = d := by
      fin_cases i
      · exact ⟨1,2,3,4,by decide⟩
      · exact ⟨0,2,3,4,by decide⟩
      · exact ⟨0,1,3,4,by decide⟩
      · exact ⟨0,1,2,4,by decide⟩
      · exact ⟨0,1,2,3,by decide⟩
    let f := area (p a) (p b) * area (p c) (p d)
    have hm : f ∈ quadFun (Fin 2) := mul_mem_quad (area_aff _ _) (area_aff _ _)
    have ne : f (p i) ≠ 0 := mul_ne_zero (nz a b i hab hai hbi) (nz c d i hcd hci hdi)
    refine ⟨(f (p i))⁻¹ • (⟨f,hm⟩ : quadFun (Fin 2)), ?_⟩
    ext j
    change (f (p i))⁻¹ * f (p j) = _
    by_cases hi : j = i
    · subst j; simp [ne]
    rw [Pi.single_eq_of_ne hi]
    suffices f (p j) = 0 by rw [this,mul_zero]
    rcases cover j hi with rfl|rfl|rfl|rfl <;> simp [f,area,mul_comm]
  have full : LinearMap.range E = ⊤ := by
    apply top_unique
    intro v _
    have eq : v = ∑ i, v i • Pi.single i (1:ℝ) := by
      ext j; simp [Finset.sum_apply,Pi.single_apply]
    rw [eq]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (single i)
  let J : vanishing A →ₗ[ℝ] LinearMap.ker E :=
    { toFun := fun f => ⟨⟨_,f.2.1⟩,funext fun i => f.2.2 _ (e i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have lb := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective J from fun _ _ eq => Subtype.ext (congrArg (fun v => v.val.val) eq))
  have rk := E.finrank_range_add_finrank_ker
  rw [full,finrank_top,finrank_fintype_fun_eq_card,finrank_quadFun] at rk
  norm_num at rk
  exact lb.trans (by omega)

theorem triangle {A : Set P} (ha : affineSpan ℝ A = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, area a b c ≠ 0 := by
  obtain ⟨a,h⟩ : A.Nonempty := (affineSpan_nonempty ℝ).mp (by rw [ha]; exact ⟨0,trivial⟩)
  by_contra! hn
  have eq (b : P) (hb : b ∈ A) :
      (![-(b 1-a 1), b 0-a 0] : P) = 0 := by
    apply perp_zero ha h
    intro x hx
    simp [dotProduct,Fin.sum_univ_two]
    exact (by unfold area at hn; linear_combination hn a h b hb x hx)
  have bad := perp_zero ha h (v := (![1,0] : P)) (by
    intro b hb
    have h0 := congrFun (eq b hb) 1
    simpa [dotProduct,Fin.sum_univ_two] using h0)
  simpa using congrFun bad 0
end DistanceFields.Planar
