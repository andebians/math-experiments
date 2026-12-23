import DistanceFields.PlanarMetric
set_option autoImplicit false
noncomputable section
namespace DistanceFields.Planar
open IntermediateField Polynomial Module

def TwoRadicals (K : IntermediateField ℚ ℝ) : Prop :=
  ∃ u v : ℝ, u^2 ∈ RatF ∧ v^2 ∈ RatF ∧ K = adjoin ℚ {u,v}

private theorem generators (x y z : ℝ) (hx : x^2 ∈ RatF) (hy : y^2 ∈ RatF) (hz : z^2 ∈ RatF)
    {K : IntermediateField ℚ ℝ} (a : x*y ∈ K) (b : x*z ∈ K) (c : y*z ∈ K)
    (gen : ∀ F : IntermediateField ℚ ℝ, x*y ∈ F → x*z ∈ F → y*z ∈ F → K ≤ F) :
    TwoRadicals K := by
  by_cases h : x = 0
  · subst x
    refine ⟨0,y*z,by simp,by rw [mul_pow]; exact mul_mem hy hz,le_antisymm ?_ ?_⟩
    · exact gen _ (by simp) (by simp) (subset_adjoin _ _ (by simp))
    · apply adjoin_le_iff.mpr
      rintro t (rfl|ht)
      · exact zero_mem _
      · exact Set.mem_singleton_iff.mp ht ▸ c
  refine ⟨x*y,x*z,by rw [mul_pow]; exact mul_mem hx hy,
    by rw [mul_pow]; exact mul_mem hx hz,le_antisymm ?_ ?_⟩
  · let F := adjoin ℚ ({x*y,x*z} : Set ℝ)
    have f : x*y ∈ F := subset_adjoin _ _ (by simp)
    have g : x*z ∈ F := subset_adjoin _ _ (by simp)
    apply gen F f g
    rw [show y*z = (x*y)*(x*z)/x^2 by field_simp]
    exact div_mem (mul_mem f g) ((bot_le : RatF ≤ F) hx)
  · apply adjoin_le_iff.mpr
    rintro t (rfl|ht)
    · exact a
    · rw [Set.mem_singleton_iff.mp ht]; exact b

theorem collinear {A B : Set P} (ha : affineSpan ℝ A = ⊤) (hb : affineSpan ℝ B = ⊤)
    (cross : ∀ x ∈ A, ∀ y ∈ B, sqDist x y ∈ RatF)
    (tr : Triple A) : TwoRadicals (distField A B) := by
  obtain ⟨a,h₀,b,h₁,ne,d⟩ := triple_length hb cross tr
  let f := area a b
  have pr (p) (hp : p ∈ B) := proj_mem d (cross a h₀ p hp) (cross b h₁ p hp)
  have rel (p q) : f p * f q = sqDist a b * proj a p q - proj a b p * proj a b q := by
    simp [f,proj_eq,area,sqDist,Fin.sum_univ_two]; ring
  have sq (p) (hp : p ∈ B) : f p ^ 2 ∈ RatF := by
    rw [pow_two,rel]
    exact sub_mem (mul_mem d (proj_mem (cross a h₀ p hp) (cross a h₀ p hp)
      (by simp [sqDist]))) (mul_mem (pr p hp) (pr p hp))
  have iffMem (p q) (hp : p ∈ B) (hq : q ∈ B) (F : IntermediateField ℚ ℝ) :
      f p * f q ∈ F ↔ sqDist p q ∈ F := by
    have lift : RatF ≤ F := bot_le
    have pair := mul_mem (lift (pr p hp)) (lift (pr q hq))
    have ap := lift (cross a h₀ p hp)
    have aq := lift (cross a h₀ q hq)
    rw [rel]
    refine ⟨fun h => ?_, fun h => sub_mem (mul_mem (lift d) (proj_mem ap aq h)) pair⟩
    have e := div_mem (add_mem h pair) (lift d)
    rw [sub_add_cancel,mul_div_cancel_left₀ _ (length_ne ne)] at e
    rw [show sqDist p q = sqDist a p + sqDist a q - 2*proj a p q by unfold proj; ring]
    exact sub_mem (add_mem ap aq) (mul_mem (by norm_num) e)
  have mem (p q) (hp : p ∈ B) (hq : q ∈ B) : f p * f q ∈ distField A B :=
    (iffMem p q hp hq _).mpr (subset_adjoin _ _ ⟨_,Or.inr hp,_,Or.inr hq,rfl⟩)
  obtain ⟨u,hu,v,hv,w,hw,tri⟩ := triangle hb
  exact generators _ _ _ (sq u hu) (sq v hv) (sq w hw)
    (mem u v hu hv) (mem u w hu hw) (mem v w hv hw) fun F uv uw vw =>
      from_triangle ha cross hu hv hw tri ((iffMem _ _ hu hv F).mp uv)
        ((iffMem _ _ hu hw F).mp uw) ((iffMem _ _ hv hw F).mp vw)

theorem two_degree {u : ℝ} (hu : u^2 ∈ RatF) :
    FiniteDimensional ℚ ℚ⟮u⟯ ∧ finrank ℚ ℚ⟮u⟯ ≤ 2 := by
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hu
  have hp : (X^2-C q : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have ev : aeval u (X^2-C q : ℚ[X]) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,hq,sub_self]
  have hi : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp ⟨_,hp,ev⟩
  refine ⟨adjoin.finiteDimensional hi,?_⟩
  rw [adjoin.finrank hi]
  simpa using natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ _ hp ev)

private theorem real_sq {K : IntermediateField ℚ ℝ} (σ : K →+* ℂ)
    (x : ℝ) (hx : x ∈ K) (hr : x^2 ∈ RatF) : (σ ⟨x,hx⟩).im = 0 := by
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hr
  have e : (⟨x,hx⟩ : K)^2 = algebraMap ℚ K q := Subtype.ext hq.symm
  have he : (σ ⟨x,hx⟩)^2 = (x:ℂ)^2 := by
    rw [← map_pow,e,← Complex.ofReal_pow,← hq]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> simp [h]

theorem two_bound {K : IntermediateField ℚ ℝ} (h : TwoRadicals K) :
    FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 4 ∧ ∀ σ : K →+* ℂ, ∀ x, (σ x).im = 0 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨fu,du⟩ := two_degree hu
  obtain ⟨fv,dv⟩ := two_degree hv
  refine ⟨?_,?_,?_⟩
  · rw [← Set.singleton_union,adjoin_union]; infer_instance
  · rw [← Set.singleton_union,adjoin_union]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul du dv)
  · rintro σ ⟨x,hx⟩
    let F := adjoin ℚ ({u,v} : Set ℝ)
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      apply real_sq
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> assumption
    | algebraMap q => change (σ (algebraMap ℚ F q)).im = 0; simp
    | add x y hx hy ihx ihy =>
      change (σ ((⟨x,hx⟩ : F) + ⟨y,hy⟩)).im = 0
      rw [map_add,Complex.add_im,ihx,ihy,add_zero]
    | mul x y hx hy ihx ihy =>
      change (σ ((⟨x,hx⟩ : F) * ⟨y,hy⟩)).im = 0
      rw [map_mul,Complex.mul_im,ihx,ihy,mul_zero,zero_mul,add_zero]
    | inv x hx ihx =>
      change (σ ((⟨x,hx⟩ : F)⁻¹)).im = 0
      rw [map_inv₀,Complex.inv_im,ihx,neg_zero,zero_div]

theorem bound (A B : Set P) (ha : affineSpan ℝ A = ⊤) (hb : affineSpan ℝ B = ⊤)
    (five : Fin 5 ↪ A) (cross : ∀ x ∈ A, ∀ y ∈ B, ∃ q : ℚ, sqDist x y = q) :
    FiniteDimensional ℚ (distField A B) ∧ finrank ℚ (distField A B) ≤ 4 ∧
    (∀ σ : distField A B →+* ℂ, ∀ x, (σ x).im = 0) ∧
    (finrank ℚ (distField A B) = 4 → TwoRadicals (distField A B)) := by
  by_cases tr : Triple A
  · have h := collinear ha hb (fun x hx y hy => by
      obtain ⟨q,hq⟩ := cross x hx y hy
      exact IntermediateField.mem_bot.mpr ⟨q,by simpa using hq.symm⟩) tr
    obtain ⟨f,d,r⟩ := two_bound h
    exact ⟨f,d,r,fun _ => h⟩
  · obtain ⟨f,d,r⟩ := main_theorem A B ha hb cross (rank_five five tr)
    rw [Fintype.card_fin] at d
    exact ⟨f,by omega,r,by intro; omega⟩
end DistanceFields.Planar
