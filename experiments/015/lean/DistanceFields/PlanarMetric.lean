import DistanceFields.PlanarRank
set_option autoImplicit false
noncomputable section
namespace DistanceFields.Planar
open IntermediateField

def proj (a b p : P) : ℝ := (sqDist a b + sqDist a p - sqDist b p)/2

theorem proj_mem {K : IntermediateField ℚ ℝ} {a b p : P}
    (h : sqDist a b ∈ K) (g : sqDist a p ∈ K) (j : sqDist b p ∈ K) :
    proj a b p ∈ K :=
  div_mem (sub_mem (add_mem h g) j) (by norm_num)

theorem proj_eq (a b p : P) :
    proj a b p = (b 0-a 0)*(p 0-a 0)+(b 1-a 1)*(p 1-a 1) := by
  simp [proj,sqDist,Fin.sum_univ_two]; ring

private theorem norm_identity (a b c p q : P) :
    sqDist p q * (sqDist a b * sqDist a c - (proj a b c)^2) =
      sqDist a c * (proj a b p-proj a b q)^2 +
      sqDist a b * (proj a c p-proj a c q)^2 -
      2*proj a b c*(proj a b p-proj a b q)*(proj a c p-proj a c q) := by
  simp only [proj_eq,sqDist,Fin.sum_univ_two]
  ring

theorem recover {K : IntermediateField ℚ ℝ} {a b c p q : P}
    (ht : area a b c ≠ 0) (ab : sqDist a b ∈ K) (ac : sqDist a c ∈ K)
    (bc : sqDist b c ∈ K) (ap : sqDist a p ∈ K) (bp : sqDist b p ∈ K) (cp : sqDist c p ∈ K)
    (aq : sqDist a q ∈ K) (bq : sqDist b q ∈ K) (cq : sqDist c q ∈ K) : sqDist p q ∈ K := by
  have h := proj_mem ab ac bc
  have e : sqDist a b * sqDist a c - (proj a b c)^2 = (area a b c)^2 := by
    simp [proj_eq,sqDist,area,Fin.sum_univ_two]; ring
  have ne : sqDist a b * sqDist a c - (proj a b c)^2 ≠ 0 := e ▸ pow_ne_zero _ ht
  have hi := sub_mem (proj_mem ab ap bp) (proj_mem ab aq bq)
  have hj := sub_mem (proj_mem ac ap cp) (proj_mem ac aq cq)
  rw [← mul_div_cancel_right₀ (sqDist p q) ne,norm_identity]
  exact div_mem (sub_mem (add_mem (mul_mem ac (pow_mem hi _)) (mul_mem ab (pow_mem hj _)))
    (mul_mem (mul_mem (mul_mem (by norm_num) h) hi) hj)) (sub_mem (mul_mem ab ac) (pow_mem h _))

theorem from_triangle {A B : Set P} (ha : affineSpan ℝ A = ⊤)
    (cross : ∀ x ∈ A, ∀ y ∈ B, sqDist x y ∈ RatF)
    {a b c : P} (h₁ : a ∈ B) (h₂ : b ∈ B) (h₃ : c ∈ B) (ht : area a b c ≠ 0)
    {K : IntermediateField ℚ ℝ} (ab : sqDist a b ∈ K) (ac : sqDist a c ∈ K)
    (bc : sqDist b c ∈ K) : distField A B ≤ K := by
  have C (x) (hx : x ∈ A) (y) (hy : y ∈ B) : sqDist x y ∈ K :=
    (bot_le : RatF ≤ K) (cross x hx y hy)
  have D (x) (hx : x ∈ B) (y) (hy : y ∈ A) : sqDist x y ∈ K := by
    rw [sqDist_comm]; exact C _ hy _ hx
  have hA (x) (hx : x ∈ A) (y) (hy : y ∈ A) : sqDist x y ∈ K :=
    recover ht ab ac bc (D _ h₁ _ hx) (D _ h₂ _ hx) (D _ h₃ _ hx)
      (D _ h₁ _ hy) (D _ h₂ _ hy) (D _ h₃ _ hy)
  obtain ⟨u,hu,v,hv,w,hw,h⟩ := triangle ha
  apply adjoin_le_iff.mpr
  rintro _ ⟨p,hp,q,hq,rfl⟩
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact hA _ hp _ hq
  · exact C _ hp _ hq
  · exact D _ hp _ hq
  · exact recover h (hA _ hu _ hv) (hA _ hu _ hw) (hA _ hv _ hw)
      (C _ hu _ hp) (C _ hv _ hp) (C _ hw _ hp) (C _ hu _ hq) (C _ hv _ hq) (C _ hw _ hq)

theorem length_ne {a b : P} (h : a ≠ b) : sqDist a b ≠ 0 := by
  rw [sqDist_eq]
  exact fun he => h (sub_eq_zero.mp (dotProduct_self_eq_zero.mp he))

private theorem line_param {a b c : P} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (he : area a b c = 0) : ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ ∀ i, c i-a i = r*(b i-a i) := by
  unfold area at he
  have hv : ∃ r : ℝ, ∀ i, c i-a i = r*(b i-a i) := by
    by_cases h : b 0-a 0 = 0
    · have hn : b 1-a 1 ≠ 0 := fun e => ab (by ext i; fin_cases i <;> simp <;> linarith)
      rw [h,zero_mul,zero_sub,neg_eq_zero] at he
      exact ⟨(c 1-a 1)/(b 1-a 1),by
        intro i; fin_cases i
        · simpa [h] using (mul_eq_zero.mp he).resolve_left hn
        · exact (div_mul_cancel₀ _ hn).symm⟩
    · refine ⟨(c 0-a 0)/(b 0-a 0),?_⟩
      intro i
      fin_cases i
      · exact (div_mul_cancel₀ _ h).symm
      · simp; field_simp; linear_combination he
  obtain ⟨r,hr⟩ := hv
  refine ⟨r,?_,?_,hr⟩
  · rintro rfl; apply ac; ext i; linarith [hr i]
  · rintro rfl; apply bc; ext i; linarith [hr i]

def diff (a b p q : P) := sqDist a p - sqDist b p - (sqDist a q - sqDist b q)

theorem triple_length {A B : Set P} (hb : affineSpan ℝ B = ⊤)
    (cross : ∀ x ∈ A, ∀ y ∈ B, sqDist x y ∈ RatF)
    (tr : Triple A) : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ sqDist a b ∈ RatF := by
  obtain ⟨a,ha,b,hb',c,hc,ab,ac,bc,he⟩ := tr
  obtain ⟨r,r0,r1,h⟩ := line_param ab ac bc he
  obtain ⟨q,hq⟩ : B.Nonempty := (affineSpan_nonempty ℝ).mp (by rw [hb]; exact ⟨0,trivial⟩)
  obtain ⟨p,hp,ne⟩ : ∃ p ∈ B, diff a b p q ≠ 0 := by
    by_contra! hh
    apply ab
    apply sub_eq_zero.mp
    apply perp_zero hb hq
    intro p hp
    have e := hh p hp
    simp [diff,dotProduct,sqDist,Fin.sum_univ_two] at e ⊢
    linear_combination -e / 2
  have ratio : diff a c p q = r * diff a b p q := by
    have hh (i) : c i = a i+r*(b i-a i) := by linarith [h i]
    simp [diff,sqDist,Fin.sum_univ_two,hh]; ring
  have mem (x) (hx : x ∈ A) : diff a x p q ∈ RatF :=
    sub_mem (sub_mem (cross a ha p hp) (cross x hx p hp))
      (sub_mem (cross a ha q hq) (cross x hx q hq))
  have hr := div_mem (mem _ hc) (mem _ hb')
  rw [ratio,mul_div_cancel_right₀ _ ne] at hr
  have e : sqDist c p - sqDist a p - r*(sqDist b p - sqDist a p) = r*(r-1)*sqDist a b := by
    have hh (i) : c i = a i+r*(b i-a i) := by linarith [h i]
    simp [sqDist,Fin.sum_univ_two,hh]; ring
  have hi := div_mem (sub_mem (sub_mem (cross c hc p hp) (cross a ha p hp))
    (mul_mem hr (sub_mem (cross b hb' p hp) (cross a ha p hp)))) (mul_mem hr (sub_mem hr (one_mem _)))
  rw [e,mul_div_cancel_left₀ _ (mul_ne_zero r0 (sub_ne_zero.mpr r1))] at hi
  exact ⟨a,ha,b,hb',ab,hi⟩
end DistanceFields.Planar
