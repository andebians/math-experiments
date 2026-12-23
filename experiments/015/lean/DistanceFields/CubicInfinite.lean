import DistanceFields.CubicSpecialize
import DistanceFields.CubicEnlarge

/-! Theorem 5. The minimal five-by-four example in infinitely many fields. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open IntermediateField Dixon Module Matrix
abbrev Plane := Fin 2 → ℝ

private theorem scaled_rect (a b r : ℝ) :
    rect (r*a) (r*b) = (fun p : Plane => r • p) '' rect a b := by
  have eq (i : Bool × Bool) : pt (r*a) (r*b) i = r • pt a b i := by
    ext j
    fin_cases j <;> simp [pt] <;> ring
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,(eq i).symm⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,eq i⟩

private theorem scaled_side (x y c r : ℝ) :
    side (r*x) (r*y) c = (fun p : Plane => r • p) '' side x y c := by
  have h : r • (![x,0] : Plane) = ![r*x,0] := by
    ext j; fin_cases j <;> simp
  rw [side,side,Set.image_insert_eq,mul_left_comm c r,scaled_rect,h]

private theorem scale_field (A B : Set Plane) (n : ℕ) (hn : 0 < n) :
    distField ((fun p : Plane => (n:ℝ) • p) '' A) ((fun p : Plane => (n:ℝ) • p) '' B) =
      distField A B := by
  have eq (p q : Plane) : sqDist ((n:ℝ) • p) ((n:ℝ) • q) = (n:ℝ)^2 * sqDist p q := by
    simp [sqDist,Fin.sum_univ_two]
    ring
  unfold distField
  rw [← Set.image_union]
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    rw [eq]
    exact mul_mem (pow_mem (_root_.natCast_mem _ _) _) (subset_adjoin ℚ _ ⟨p,hp,q,hq,rfl⟩)
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [show sqDist p q = sqDist ((n:ℝ) • p) ((n:ℝ) • q) / (n:ℝ)^2 by
      rw [eq,mul_div_cancel_left₀ _ (by positivity)]]
    exact div_mem (subset_adjoin ℚ _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩)
      (pow_mem (_root_.natCast_mem _ _) _)

/-- A witness includes the field of *all* squared distances. The point `p` is the optional sixth
point of the first set. -/
def Exhibits (K : IntermediateField ℚ ℝ) : Prop :=
  ∃ (A B : Set Plane) (p : Plane), (A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
    affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
    distField A B = K ∧ ∀ u ∈ A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
    p ∉ A ∧ defect (insert p A) = 1 ∧ distField (insert p A) B = K ∧
    ∀ u ∈ insert p A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2

private theorem exhibit (m n : ℕ) (hn : 0 < n) (q : ℚ) (hq : q ≠ 0) (he : (n:ℝ)*q = m)
    (t : ℝ) (ht : 0 < t) (hs : 0 < k q*t+d q) (hp : P q t = 0)
    (deg : finrank ℚ ℚ⟮t⟯ = 3) : Exhibits ℚ⟮t⟯ := by
  let x := Real.sqrt t
  let y := Real.sqrt (k q*t+d q)
  have hx : x ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hy : y ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have ex : x^2 = t := Real.sq_sqrt ht.le
  have ey : y^2 = k q*t+d q := Real.sq_sqrt hs.le
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have hc : 3*(q:ℝ)^2/4 ≠ 0 := by positivity
  have hb : 12*(q:ℝ)^2/y ≠ 0 := div_ne_zero (by positivity) hy
  have ha : 5/x ≠ 0 := div_ne_zero (by norm_num) hx
  have nv : (n:ℝ) ≠ 0 := by positivity
  have spB := rect_span (mul_ne_zero nv ha) (mul_ne_zero nv hb)
  have fld : distField (side (n*x) (n*y) (3*q^2/4)) (rect (n*(5/x)) (n*(12*q^2/y))) = ℚ⟮t⟯ := by
    rw [scaled_side,scaled_rect,scale_field _ _ _ hn,← ex]
    apply field_eq hx hy
    all_goals
      simp only [ex,ey,k,d]
      have hqF : (q:ℝ) ∈ ℚ⟮t⟯ := IntermediateField.algebraMap_mem _ q
      have htF : t ∈ ℚ⟮t⟯ := mem_adjoin_simple_self _ _
      repeat' first | assumption | apply sub_mem | apply add_mem | apply div_mem | apply mul_mem |
        apply pow_mem | apply one_mem | (solve | norm_num)
  have cross : ∀ u ∈ side (n*x) (n*y) (3*q^2/4), ∀ v ∈ rect (n*(5/x)) (n*(12*q^2/y)),
      ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2 := by
    rw [scaled_side,scaled_rect]
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have h := lengths (z := (q:ℝ)) hx hy (by rw [ex,ey]) (by rw [ex]; exact hp) hu hv
    obtain ⟨l,hl⟩ := scaled he h
    refine ⟨l,Nat.pos_of_ne_zero ?_,hl⟩
    rintro rfl
    have zz : sqDist u v ≠ 0 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h <;> rw [h] <;> positivity
    have sm : sqDist ((n:ℝ) • u) ((n:ℝ) • v) = (n:ℝ)^2 * sqDist u v := by
      simp [sqDist,Fin.sum_univ_two]; ring
    rw [sm] at hl
    simp [Nat.ne_of_gt hn,zz] at hl
  have six := enlarge (mul_ne_zero nv hx) (mul_ne_zero nv hy) hc spB cross (by
    rw [fld,mul_pow,ex]
    exact mul_mem (pow_mem (_root_.natCast_mem _ _) _) (mem_adjoin_simple_self _ _)) (by
    rw [fld]
    intro h
    rw [IntermediateField.finrank_eq_one_iff.mpr h] at deg
    omega)
  rw [fld] at six
  refine ⟨side (n*x) (n*y) (3*q^2/4), rect (n*(5/x)) (n*(12*q^2/y)), _,
    ⟨(Set.finite_range _).insert _,Set.finite_range _,
    side_card (mul_ne_zero nv hx) (mul_ne_zero nv hy) hc,
    rect_card (mul_ne_zero nv ha) (mul_ne_zero nv hb),
    spans (mul_ne_zero nv hx) (mul_ne_zero nv hy) hc,
    rect_span (mul_ne_zero nv ha) (mul_ne_zero nv hb),
    rank_five (mul_ne_zero nv hx) (mul_ne_zero nv hy) hc,
    rank_rectangle (mul_ne_zero nv ha) (mul_ne_zero nv hb), fld, cross⟩, six⟩

private theorem next_field (M : ℕ) (hM : M ≠ 0) :
    ∃ (K : IntermediateField ℚ ℝ) (u : ℤ) (p : ℕ), Exhibits K ∧ Certified K u ∧
      p.Prime ∧ ¬p ∣ M ∧ (p:ℤ) ∣ u ∧ ¬(p:ℤ)^2 ∣ u := by
  obtain ⟨p,m,n,hp,out,hm,hn,hn',low,high,div,ndiv⟩ := choose_params M hM
  let q : ℚ := (m:ℚ)/n
  have hm' : 0 < m := hn'.trans_le low
  have hn0 : (0:ℝ) < n := by positivity
  have eq : (q:ℝ) = (m:ℝ)/n := by simp [q]
  obtain ⟨t,ht,hs,h⟩ := root_near q (by
    rw [eq,le_div_iff₀ hn0,one_mul]; exact_mod_cast low) (by
    rw [eq,← mul_div_assoc,div_le_iff₀ hn0]; exact_mod_cast high)
  have he : (n:ℝ)*q = m := by rw [eq,mul_div_cancel₀ _ hn0.ne']
  have cert := certify m n hm hn hn' (t := t) (by rw [← eq]; exact h)
  exact ⟨ℚ⟮t⟯,_,p,exhibit m n hn' q (by unfold q; positivity) he t ht hs h cert.1,
    cert,hp,out,div,ndiv⟩

private theorem separate {K L : IntermediateField ℚ ℝ} {u v : ℤ}
    (hK : Certified K u) (hL : Certified L v)
    {p : ℕ} (hp : p.Prime) (hu : (p:ℤ) ∣ u) (hu' : ¬(p:ℤ)^2 ∣ u)
    (hv : ¬(p:ℤ) ∣ v) (e : K ≃+* L) : False := by
  obtain ⟨hdeg,b,r,hr⟩ := hK
  obtain ⟨_,b',s,hs⟩ := hL
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hdeg]; decide)
  have hne := Algebra.discr_not_zero_of_basis ℚ b
  rw [hr] at hne
  let f : K ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := e) (fun x => by simp)
  obtain ⟨w,hw⟩ := disc_transfer b b' f
  rw [hr,hs] at hw
  exact different hp hu hu' hv (s := w*s) hne (by rw [hw]; ring)

private theorem all_real {K : IntermediateField ℚ ℝ} (h : Exhibits K) :
    ∀ σ : K →+* ℂ, ∀ x, (σ x).im = 0 := by
  obtain ⟨A,B,_,⟨_,_,_,_,a,b,dA,_,rfl,cross⟩,_⟩ := h
  refine (main_theorem A B a b ?_ dA.le).2.2
  intro u hu v hv
  obtain ⟨l,_,hl⟩ := cross u hu v hv
  exact ⟨(l:ℚ)^2,by simpa using hl⟩

/-- Infinitely many pairwise nonisomorphic totally real cubic fields, realised by integer edges
on the minimal number of vertices for the ranks (5,4), together with a sixth point `p` that can be
added to the first set without changing its defect, the field or integrality of the lengths. -/
theorem infinitely_many_six :
    ∃ K : ℕ → IntermediateField ℚ ℝ,
      (∀ i, (∃ (A B : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ),
        (A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
        affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
        distField A B = K i ∧ ∀ u ∈ A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
        p ∉ A ∧ defect (insert p A) = 1 ∧ distField (insert p A) B = K i ∧
        ∀ u ∈ insert p A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
        finrank ℚ (K i) = 3 ∧ (∀ σ : K i →+* ℂ, ∀ x, (σ x).im = 0)) ∧
      ∀ i j, i ≠ j → IsEmpty (K i ≃+* K j) := by
  classical
  let Good (a : IntermediateField ℚ ℝ × ℤ) := Exhibits a.1 ∧ Certified a.1 a.2 ∧ a.2 ≠ 0
  let New (a b : IntermediateField ℚ ℝ × ℤ) := IsEmpty (b.1 ≃+* a.1)
  have step : ∀ S : Finset (IntermediateField ℚ ℝ × ℤ), (∀ a ∈ S, Good a) →
      ∃ b, Good b ∧ ∀ a ∈ S, New a b := by
    intro S hS
    let f (a : IntermediateField ℚ ℝ × ℤ) := a.2.natAbs
    have hn : (∏ a ∈ S, f a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
      Int.natAbs_ne_zero.mpr (hS a ha).2.2
    obtain ⟨K,u,p,hK,hc,hp,out,hu,hu'⟩ := next_field _ hn
    refine ⟨(K,u),⟨hK,hc,fun eq => hu' (by change u = 0 at eq; rw [eq]; exact dvd_zero _)⟩,?_⟩
    intro a ha
    have hv : ¬(p:ℤ) ∣ a.2 :=
      fun h => out ((Int.natCast_dvd.mp h).trans (Finset.dvd_prod_of_mem f ha))
    exact ⟨separate hc (hS a ha).2.1 hp hu hu' hv⟩
  obtain ⟨F,hF,hnew⟩ := exists_seq_of_forall_finset_exists Good New step
  refine ⟨fun i => (F i).1,fun i => ⟨(hF i).1,(hF i).2.1.1,all_real (hF i).1⟩,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with lt | gt
  · exact ⟨fun e => (hnew i j lt).false e.symm⟩
  · exact hnew j i gt

/-- Infinitely many pairwise nonisomorphic totally real cubic fields, realised
by integer edges on the minimal number of vertices for the ranks (5,4). -/
theorem infinitely_many :
    ∃ K : ℕ → IntermediateField ℚ ℝ,
      (∀ i, (∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
        affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
        distField A B = K i ∧ ∀ u ∈ A, ∀ v ∈ B, ∃ l : ℕ, 0 < l ∧ sqDist u v = (l:ℝ)^2) ∧
        finrank ℚ (K i) = 3 ∧ (∀ σ : K i →+* ℂ, ∀ x, (σ x).im = 0)) ∧
      ∀ i j, i ≠ j → IsEmpty (K i ≃+* K j) := by
  obtain ⟨K,h,hne⟩ := infinitely_many_six
  refine ⟨K,fun i => ⟨?_,(h i).2⟩,hne⟩
  obtain ⟨A,B,_,hA,_⟩ := (h i).1
  exact ⟨A,B,hA⟩
end DistanceFields.IntegerCubic
