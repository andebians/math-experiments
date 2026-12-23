import DistanceFields.PlanarBound
import DistanceFields.Quadric

/-! A sharp quartic example with an infinite first set. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.Planar
open IntermediateField Module Matrix

def u := Real.sqrt 5
def v := Real.sqrt 7
def D := 1-2*u+v
theorem u2 : u^2 = 5 := Real.sq_sqrt (by norm_num)
theorem v2 : v^2 = 7 := Real.sq_sqrt (by norm_num)
theorem dne : D ≠ 0 := by
  unfold D u v
  have h : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have g : Real.sqrt 7 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

private theorem iu : Irrational u := by
  have h : ¬IsSquare (5:ℕ) := by rintro ⟨n,e⟩; by_cases t : n ≤ 2 <;> nlinarith
  simpa [u] using irrational_sqrt_natCast_iff.mpr h

private theorem iv : Irrational v := by
  have h : ¬IsSquare (7:ℕ) := by rintro ⟨n,e⟩; by_cases t : n ≤ 2 <;> nlinarith
  simpa [v] using irrational_sqrt_natCast_iff.mpr h

private theorem iuv : Irrational (u*v) := by
  unfold u v
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private theorem li2 (a b : ℚ) (h : (a:ℝ)+b*u = 0) : a = 0 ∧ b = 0 := by
  by_cases e : b = 0
  · simpa [e] using h
  exfalso
  apply iu.ne_rat (-a/b)
  push_cast
  apply (eq_div_iff (by exact_mod_cast e : (b:ℝ) ≠ 0)).mpr
  linarith

private theorem outside (a b : ℚ) (h : v = (a:ℝ)+b*u) : False := by
  have e : (((a^2+5*b^2-7:ℚ):ℝ)) + ((2*a*b:ℚ):ℝ)*u = 0 := by
    push_cast
    rw [← v2,h]
    linear_combination - (b:ℝ)^2 * u2
  have hz := (li2 _ _ e).2
  rcases mul_eq_zero.mp hz with ha|hb
  · have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    apply iuv.ne_rat (5*b)
    rw [h,ha']
    push_cast
    linear_combination (b:ℝ) * u2
  · apply iv.ne_rat a; simpa [hb] using h

private theorem li4 (a b c d : ℚ) (h : (a:ℝ)+b*u+c*v+d*(u*v) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases hc : c = 0 ∧ d = 0
  · rw [hc.1,hc.2] at h
    have e := li2 a b (by simpa using h)
    exact ⟨e.1,e.2,hc⟩
  have hn : (c:ℝ)^2-5*d^2 ≠ 0 := by
    intro he
    have prod : ((c:ℝ)+d*u)*(c-d*u) = 0 := by
      linear_combination he - (d:ℝ)^2 * u2
    rcases mul_eq_zero.mp prod with e|e
    · exact hc (li2 c d e)
    · have g := li2 c (-d) (by push_cast; linear_combination e)
      exact hc ⟨g.1,neg_eq_zero.mp g.2⟩
  exfalso
  apply outside ((5*b*d-a*c)/(c^2-5*d^2)) ((a*d-b*c)/(c^2-5*d^2))
  push_cast
  rw [div_mul_eq_mul_div,← add_div]
  apply (eq_div_iff hn).mpr
  linear_combination ((c:ℝ)-d*u) * h + ((b:ℝ)*d+d^2*v)*u2

theorem degree_lower {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    (hu : u ∈ K) (hv : v ∈ K) : 4 ≤ finrank ℚ K := by
  let w : Fin 4 → K := ![1,⟨u,hu⟩,⟨v,hv⟩,⟨u*v,mul_mem hu hv⟩]
  have l : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    rw [Fin.sum_univ_four] at h
    have he := congrArg (fun x : K => (x:ℝ)) h
    have hi := li4 (g 0) (g 1) (g 2) (g 3) (by simpa [w,Algebra.smul_def] using he)
    fin_cases i <;> simp [hi]
  simpa using l.fintype_card_le_finrank

def axis (q : ℚ) : P := ![(q:ℝ),0]
def extra : P := ![(v-1)/D,-2/D]
def p : P := ![-1,1]
def q : P := ![0,u]
def r : P := ![1,v]
def anchors : Set P := {p,q,r}
def strip : Set P := insert extra (Set.range axis)

theorem extra_edges :
    sqDist extra p = 3 ∧ sqDist extra q = 4 ∧ sqDist extra r = 9 := by
  have h := dne
  simp [extra,p,q,r,sqDist,Fin.sum_univ_two]
  have eq : (v-1)^2 + 4 + 4*u*D + D^2 = 0 := by
    unfold D; linear_combination 2*v2 - 4*u2
  refine ⟨?_,?_,?_⟩ <;> field_simp
  · unfold D
    linear_combination 2*v2 - 4*u2
  · linear_combination eq + D^2 * u2
  · have h' : (v-1-D)^2 + (-2-v*D)^2 - 9*D^2 =
        (v-1)^2 + 4 + 4*u*D + D^2 + (v^2-7)*D^2 := by unfold D; ring
    linear_combination h' + eq + D^2 * v2

theorem edges : ∀ a ∈ strip, ∀ b ∈ anchors, ∃ z : ℚ, sqDist a b = z := by
  rintro _ (rfl|⟨x,rfl⟩) b hb
  · simp only [anchors,Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl|rfl
    · exact ⟨3,by simpa using extra_edges.1⟩
    · exact ⟨4,by simpa using extra_edges.2.1⟩
    · exact ⟨9,by simpa using extra_edges.2.2⟩
  · simp only [anchors,Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl|rfl
    · exact ⟨(x+1)^2+1,by simp [axis,p,sqDist,Fin.sum_univ_two]⟩
    · exact ⟨x^2+5,by simp [axis,q,sqDist,Fin.sum_univ_two,u2]⟩
    · exact ⟨(x-1)^2+7,by simp [axis,r,sqDist,Fin.sum_univ_two,v2]⟩

theorem span_anchors : affineSpan ℝ anchors = ⊤ := by
  apply affineSpan_eq_top_of_affFun
  intro f hf h
  obtain ⟨c,b,e⟩ := aff_form hf
  have e₁ := h p (by simp [anchors])
  have e₂ := h q (by simp [anchors])
  have e₃ := h r (by simp [anchors])
  simp [e,p,q,r,dotProduct,Fin.sum_univ_two] at e₁ e₂ e₃
  have h1 : b 1 = 0 := by
    apply (mul_eq_zero.mp (show b 1 * D = 0 from ?_)).resolve_right dne
    unfold D; linear_combination e₁-2*e₂+e₃
  ext x
  simp [e,dotProduct,Fin.sum_univ_two,h1]
  rw [h1] at e₁ e₂
  linear_combination x 0*(e₂-e₁)+e₂

theorem span_strip : affineSpan ℝ strip = ⊤ := by
  apply affineSpan_eq_top_of_affFun
  intro f hf h
  obtain ⟨c,b,e⟩ := aff_form hf
  have e₀ := h (axis 0) (Or.inr ⟨0,rfl⟩)
  have e₁ := h (axis 1) (Or.inr ⟨1,rfl⟩)
  have e₂ := h extra (Or.inl rfl)
  simp [e,axis,extra,dotProduct,Fin.sum_univ_two] at e₀ e₁ e₂
  have b0 : b 0 = 0 := by linarith
  have b1 : b 1 = 0 := by simpa [e₀,b0,dne] using e₂
  ext x
  simp [e,dotProduct,Fin.sum_univ_two,e₀,b0,b1]

theorem sharp :
    strip.Infinite ∧ affineSpan ℝ strip = ⊤ ∧ affineSpan ℝ anchors = ⊤ ∧
    (∀ a ∈ strip, ∀ b ∈ anchors, ∃ z : ℚ, sqDist a b = z) ∧
    distField strip anchors = adjoin ℚ ({u,v} : Set ℝ) ∧
    finrank ℚ (distField strip anchors) = 4 := by
  have inj : Function.Injective axis := by
    intro x y h
    simpa [axis] using congrFun h 0
  have hi : strip.Infinite := (Set.infinite_range_of_injective inj).mono (Set.subset_insert _ _)
  let e : Fin 5 ↪ strip := {
    toFun := fun i => ⟨axis i.val,Or.inr ⟨_,rfl⟩⟩
    inj' := fun i j h => Fin.ext (by exact_mod_cast inj (congrArg Subtype.val h)) }
  obtain ⟨fd,ub,_⟩ := bound strip anchors span_strip span_anchors e edges
  let K := distField strip anchors
  have mem (x y) (hx : x ∈ anchors) (hy : y ∈ anchors) : sqDist x y ∈ K :=
    subset_adjoin _ _ ⟨_,Or.inr hx,_,Or.inr hy,rfl⟩
  have hu : u ∈ K := by
    rw [show u = (7-sqDist p q)/2 by
      simp [p,q,sqDist,Fin.sum_univ_two]; linear_combination u2 / 2]
    exact div_mem (sub_mem (by norm_num) (mem _ _ (by simp [anchors]) (by simp [anchors]))) (by norm_num)
  have hv : v ∈ K := by
    rw [show v = (12-sqDist p r)/2 by
      simp [p,r,sqDist,Fin.sum_univ_two]; linear_combination v2 / 2]
    exact div_mem (sub_mem (by norm_num) (mem _ _ (by simp [anchors]) (by simp [anchors]))) (by norm_num)
  have hle : adjoin ℚ ({u,v} : Set ℝ) ≤ K := by
    apply adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> assumption
  have hF := two_bound (K := adjoin ℚ ({u,v} : Set ℝ))
    ⟨u,v,by rw [u2]; norm_num,by rw [v2]; norm_num,rfl⟩
  let : FiniteDimensional ℚ (adjoin ℚ ({u,v} : Set ℝ)) := hF.1
  have lo := degree_lower (K := adjoin ℚ ({u,v} : Set ℝ))
    (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp))
  have eq := IntermediateField.eq_of_le_of_finrank_le hle (ub.trans lo)
  exact ⟨hi,span_strip,span_anchors,edges,eq.symm,le_antisymm ub (degree_lower hu hv)⟩

end DistanceFields.Planar
