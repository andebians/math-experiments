import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import DistanceFields.Examples
import DistanceFields.Quadric
import DistanceFields.Defect

/-! Exact certificates for the planar construction in Theorem 5. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.IntegerCubic
open Dixon IntermediateField Matrix

def k (z : ℝ) := 1 - (3*z^2/4)^2
def d (z : ℝ) := 65*z^2/2 - 26
def P (z x : ℝ) := 16*((x^2-26*x+25)*(k z*x+d z)+(12*z^2)^2*x)

theorem root_one : ∃ t ∈ Set.Ioo (5:ℝ) 6, P 1 t = 0 := by
  have hc : Continuous (P 1) := by unfold P; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (5:ℝ) ≤ 6) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P 1 6) (P 1 5) by norm_num [P,k,d])
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
  · rintro rfl; norm_num [P,k,d] at he
  · rintro rfl; norm_num [P,k,d] at he

theorem mod17 : ∀ x : ZMod 17, 7*x^3 - 78*x^2 - 225*x + 2600 ≠ 0 := by
  decide

def H (z : ℝ) :=
  38900169*z^12 - 634168440*z^10 + 2085261552*z^8 - 2580885760*z^6 +
  1259099904*z^4 - 166656000*z^2 + 2560000

def disc (a b c e : ℝ) := b^2*c^2-4*a*c^3-4*b^3*e-27*a^2*e^2+18*a*b*c*e

theorem factor (z : ℝ) :
    disc (16*k z) (16*(d z-26*k z)) (16*(25*k z-26*d z+(12*z^2)^2)) (400*d z) =
    (24*(5*z^2-4))^2 * H z := by
  unfold disc k d H
  ring

def side (x y c : ℝ) := insert (![x,0] : Fin 2 → ℝ) (rect (c*x) y)

theorem spans {x y c : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    affineSpan ℝ (side x y c) = ⊤ := by
  apply top_unique
  rw [← rect_span (mul_ne_zero hc hx) hy]
  exact affineSpan_mono ℝ (Set.subset_insert _ _)

theorem lengths {z x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : y^2 = k z*x^2+d z) (hp : P z (x^2) = 0)
    {u v : Fin 2 → ℝ} (hu : u ∈ side x y (3*z^2/4)) (hv : v ∈ rect (5/x) (12*z^2/y)) :
    sqDist u v ∈ ({4^2,6^2,z^2,(4*z)^2,(7*z)^2,(8*z)^2} : Set ℝ) := by
  have h : x^2 + (5/x)^2 + (12*z^2/y)^2 = 26 := by
    unfold P at hp
    rw [← hs] at hp
    field_simp
    linear_combination hp / 16
  obtain ⟨⟨i,j⟩,rfl⟩ := hv
  rcases hu with rfl | ⟨⟨a,b⟩,rfl⟩
  · have e : sqDist ![x,0] (pt (5/x) (12*z^2/y) (i,j)) = 26 - sg i * 10 := by
      simp only [sqDist,Fin.sum_univ_two,pt,Matrix.cons_val_zero,Matrix.cons_val_one]
      field_simp at h ⊢
      ring_nf
      simp only [sg_sq]
      linear_combination h
    rw [e]
    cases i <;> norm_num [sg]
  · have key (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
        (a*(3*z^2/4*x) - 5/x)^2 + (b*y - 12*z^2/y)^2 =
        z^2*(65/2 - a*15/2 - b*24) := by
      have e : (a*(3*z^2/4*x) - 5/x)^2 + (b*y - 12*z^2/y)^2 =
          ((3*z^2/4)^2*x^2+y^2) + (5/x)^2 + (12*z^2/y)^2 - a*15*z^2/2 - b*24*z^2 := by
        field_simp
        ring_nf
        rw [ha,hb]
        ring
      rw [e]
      unfold k d at hs
      linear_combination h + hs
    rw [sqDist_pt]
    have eq := key (sg a * sg i) (sg b * sg j) (by rw [mul_pow,sg_sq,sg_sq,one_mul])
      (by rw [mul_pow,sg_sq,sg_sq,one_mul])
    have moveSign (i : Bool) (w v : ℝ) :
        (w - sg i*v)^2 = (w*sg i - v)^2 := by
      cases i <;> simp [sg]; ring
    rw [moveSign i, moveSign j, mul_right_comm (sg a), mul_right_comm (sg b), eq]
    have signs (a b : Bool) : sg a * sg b = 1 ∨ sg a * sg b = -1 := by
      cases a <;> cases b <;> norm_num [sg]
    rcases signs a i with ha | ha <;> rcases signs b j with hb | hb <;>
      rw [ha,hb] <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] <;>
      first | right; right; left; ring1
            | right; right; right; left; ring1
            | right; right; right; right; left; ring1
            | right; right; right; right; right; ring1

theorem rank_rectangle {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    defect (rect a b) = 2 := by
  refine le_antisymm ?_ (rect_defect hb)
  let w : Fin 2 → ℝ := ![a,b]
  let g (i : Fin 2) (x : Fin 2 → ℝ) := x i ^ 2 - w i ^ 2
  have inc : vanishing (rect a b) ≤ Submodule.span ℝ (Set.range g) := by
    intro f hf
    obtain ⟨m, hm⟩ := box_real Finset.univ w (by
      intro i _
      fin_cases i <;> simp [w,ha,hb]) hf.1 (by
        intro x h _
        apply hf.2
        have hx := h 0 (Finset.mem_univ _)
        have hy := h 1 (Finset.mem_univ _)
        simp [w] at hx hy
        rcases hx with hx|hx <;> rcases hy with hy|hy
        · exact ⟨(true,true),by ext i; fin_cases i <;> simp [hx,hy,pt,sg]⟩
        · exact ⟨(true,false),by ext i; fin_cases i <;> simp [hx,hy,pt,sg]⟩
        · exact ⟨(false,true),by ext i; fin_cases i <;> simp [hx,hy,pt,sg]⟩
        · exact ⟨(false,false),by ext i; fin_cases i <;> simp [hx,hy,pt,sg]⟩)
    have ef : f = ∑ i, m i • g i := by
      ext x
      rw [hm, Finset.sum_apply]
      rfl
    rw [ef]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  calc defect (rect a b) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) := Submodule.finrank_mono inc
       _ ≤ Fintype.card (Fin 2) := finrank_range_le_card g
       _ = 2 := rfl

theorem rank_five {x y c : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    defect (side x y c) = 1 := by
  let u : Fin 2 ⊕ Unit := Sum.inr ()
  let f : (Fin 2 → ℝ) → ℝ :=
    hcoord (Sum.inl 1) * hcoord (Sum.inl 1) - y^2 • (hcoord u * hcoord u)
  have q : ∀ i j : Fin 2 ⊕ Unit, hcoord i * hcoord j ∈ quadFun (Fin 2) :=
    fun i j => Submodule.subset_span ⟨(i,j),rfl⟩
  have m : f ∈ vanishing (rect (c*x) y) := by
    refine ⟨sub_mem (q _ _) (Submodule.smul_mem _ _ (q _ _)), ?_⟩
    rintro _ ⟨s,rfl⟩
    simp [f,u,hcoord,pt,← pow_two, mul_pow,sg_sq]
  have strict : vanishing (side x y c) < vanishing (rect (c*x) y) := by
    refine lt_of_le_not_ge (vanishing_mono (Set.subset_insert _ _)) ?_
    intro h
    have bad := (h m).2 ![x,0] (Set.mem_insert _ _)
    simp [f,hcoord,u,hy] at bad
  have ub : defect (side x y c) < defect (rect (c*x) y) :=
    Submodule.finrank_lt_finrank_of_lt strict
  have lb := defect_le_insert ![x,0] (rect (c*x) y)
  rw [rank_rectangle (mul_ne_zero hc hx) hy] at lb ub
  unfold side at *
  omega

/-- Coordinates divided by the two axial scales belong to the simple field. -/
theorem field_eq {x y c b : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : y^2 ∈ ℚ⟮x^2⟯) (hc : c ∈ ℚ⟮x^2⟯) (hb : b ∈ ℚ⟮x^2⟯) :
    distField (side x y c) (rect (5/x) (b/y)) = ℚ⟮x^2⟯ := by
  let F := ℚ⟮x^2⟯
  have ht : x^2 ∈ F := mem_adjoin_simple_self _ _
  have hsg (i : Bool) : sg i ∈ F := by
    cases i <;> simp [sg]
  have norm (p : Fin 2 → ℝ) (hp : p ∈ side x y c ∪ rect (5/x) (b/y)) :
      p 0 / x ∈ F ∧ p 1 / y ∈ F := by
    rcases hp with (rfl | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · simp [hx]
    · simp only [pt,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [← mul_assoc, mul_div_cancel_right₀ _ hx, mul_div_cancel_right₀ _ hy]
      exact ⟨mul_mem (hsg _) hc,hsg _⟩
    · simp only [pt,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [← mul_div_assoc, ← mul_div_assoc, div_div, div_div, ← pow_two, ← pow_two]
      exact ⟨div_mem (mul_mem (hsg i.1) (show (5:ℝ) ∈ F by norm_num)) ht,
        div_mem (mul_mem (hsg i.2) hb) hs⟩
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    have e : sqDist p q =
        (p 0/x-q 0/x)^2 * x^2 + (p 1/y-q 1/y)^2 * y^2 := by
      simp only [sqDist,Fin.sum_univ_two]
      field_simp
    rw [e]
    exact add_mem (mul_mem (pow_mem (sub_mem (norm p hp).1 (norm q hq).1) _) ht)
      (mul_mem (pow_mem (sub_mem (norm p hp).2 (norm q hq).2) _) hs)
  · apply adjoin_simple_le_iff.mpr
    let E := distField (side x y c) (rect (5/x) (b/y))
    have hm : sqDist (pt (5/x) (b/y) (true,true)) (pt (5/x) (b/y) (false,true)) ∈ E :=
      subset_adjoin ℚ _ ⟨_, Or.inr ⟨_,rfl⟩, _, Or.inr ⟨_,rfl⟩,rfl⟩
    have ew : sqDist (pt (5/x) (b/y) (true,true)) (pt (5/x) (b/y) (false,true)) =
        100/x^2 := by
      rw [sqDist_pt]
      simp [sg]
      field_simp
      ring
    rw [ew] at hm
    have hh : (100:ℝ) / (100/x^2) ∈ E := div_mem (by norm_num) hm
    rwa [div_div_cancel₀ (by norm_num : (100:ℝ) ≠ 0)] at hh

theorem rect_card {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (rect a b).ncard = 4 := by
  have inj : Function.Injective (pt a b) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    have h := mul_right_cancel₀ ha (show sg i * a = sg k * a from congrFun e 0)
    have g := mul_right_cancel₀ hb (show sg j * b = sg l * b from congrFun e 1)
    have hsg : Function.Injective sg := by
      intro i k
      cases i <;> cases k <;> norm_num [sg]
    rw [hsg h,hsg g]
  rw [rect, Set.ncard_range_of_injective inj]
  simp

theorem side_card {x y c : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    (side x y c).ncard = 5 := by
  have hn : ![x,0] ∉ rect (c*x) y := by
    rintro ⟨⟨i,j⟩,h⟩
    have e : sg j * y = 0 := congrFun h 1
    cases j <;> simp [sg,hy] at e
  rw [side, Set.ncard_insert_of_notMem hn (Set.finite_range _), rect_card (mul_ne_zero hc hx) hy]

/-- Clearing denominators gives integer lengths on every edge. -/
theorem scaled {q : ℚ} {m n : ℕ} (hq : (n:ℝ)*q = m)
    {u v : Fin 2 → ℝ} (h : sqDist u v ∈
      ({4^2,6^2,(q:ℝ)^2,(4*(q:ℝ))^2,(7*(q:ℝ))^2,(8*(q:ℝ))^2} : Set ℝ)) :
    ∃ l : ℕ, sqDist ((n:ℝ) • u) ((n:ℝ) • v) = (l:ℝ)^2 := by
  have e : sqDist ((n:ℝ) • u) ((n:ℝ) • v) = (n:ℝ)^2 * sqDist u v := by
    simp [sqDist,Fin.sum_univ_two]
    ring
  rw [e]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h|h|h|h <;> rw [h]
  · exact ⟨4*n,by push_cast; ring⟩
  · exact ⟨6*n,by push_cast; ring⟩
  · exact ⟨m,by rw [← hq]; ring⟩
  · exact ⟨4*m,by push_cast; rw [← hq]; ring⟩
  · exact ⟨7*m,by push_cast; rw [← hq]; ring⟩
  · exact ⟨8*m,by push_cast; rw [← hq]; ring⟩

/-- The five-by-four configuration for a rational parameter and a chosen positive root. -/
theorem geometry (q : ℚ) (t : ℝ) (hq : q ≠ 0) (ht : 0 < t)
    (hs : 0 < k q*t+d q) (hp : P q t = 0) :
    ∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
      distField A B = ℚ⟮t⟯ ∧
      ∀ u ∈ A, ∀ v ∈ B, sqDist u v ∈
        ({4^2,6^2,(q:ℝ)^2,(4*(q:ℝ))^2,(7*(q:ℝ))^2,(8*(q:ℝ))^2} : Set ℝ) := by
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
  refine ⟨side x y (3*q^2/4), rect (5/x) (12*q^2/y),
    (Set.finite_range _).insert _, Set.finite_range _, side_card hx hy hc, rect_card ha hb, spans hx hy hc, rect_span ha hb,
    rank_five hx hy hc, rank_rectangle ha hb, ?_, ?_⟩
  · rw [← ex]
    apply field_eq hx hy
    all_goals
      simp only [ex,ey,k,d]
      have hqF : (q:ℝ) ∈ ℚ⟮t⟯ := IntermediateField.algebraMap_mem _ q
      have htF : t ∈ ℚ⟮t⟯ := mem_adjoin_simple_self _ _
      repeat' first | assumption | apply sub_mem | apply add_mem | apply div_mem | apply mul_mem |
        apply pow_mem | apply one_mem | (solve | norm_num)
  · intro u hu v hv
    exact lengths hx hy (by rw [ex,ey]) (by rw [ex]; exact hp) hu hv

open Polynomial IntermediateField

def G : ℤ[X] := X^3 - (C 78 * X^2 + C 1575 * X - C 127400)

theorem degree_at_one {t : ℝ} (hp : P 1 t = 0) : Module.finrank ℚ ℚ⟮t⟯ = 3 := by
  have hm : G.Monic := by
    apply monic_X_pow_sub
    compute_degree!
  have hg : G.natDegree = 3 := by unfold G; compute_degree!
  have hi : Irreducible G := by
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 17)) _ hm
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hm.natDegree_map,hg]; decide
    · intro x
      simp only [IsRoot.def, G, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X, eval_C, eval_add, eval_mul]
      revert x
      decide
  let φ := algebraMap ℤ ℚ
  have ir : Irreducible (G.map φ) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  have eq : aeval (7*t) (G.map φ) = 0 := by
    norm_num [G,φ, map_ofNat]
    unfold P k d at hp
    linear_combination 49 * hp
  have he : ℚ⟮t⟯ = ℚ⟮7*t⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · have h := mem_adjoin_simple_self ℚ (7*t)
      have hv : (7*t)/7 ∈ ℚ⟮7*t⟯ := div_mem h (by norm_num)
      rwa [mul_div_cancel_left₀ _ (by norm_num : (7:ℝ) ≠ 0)] at hv
    · exact mul_mem (by norm_num) (mem_adjoin_simple_self ℚ _)
  have ha : IsIntegral ℚ (7*t) := ⟨_,hm.map φ,eq⟩
  rw [he, IntermediateField.adjoin.finrank ha,
    ← minpoly.eq_of_irreducible_of_monic ir eq (hm.map φ), hm.natDegree_map,hg]

theorem integer_example :
    ∃ A B : Set (Fin 2 → ℝ), A.Finite ∧ B.Finite ∧ A.ncard = 5 ∧ B.ncard = 4 ∧
      affineSpan ℝ A = ⊤ ∧ affineSpan ℝ B = ⊤ ∧ defect A = 1 ∧ defect B = 2 ∧
      Module.finrank ℚ (distField A B) = 3 ∧
      ∀ u ∈ A, ∀ v ∈ B, ∃ l : ℕ, sqDist u v = (l:ℝ)^2 := by
  obtain ⟨t,⟨ht,_⟩,hp⟩ := root_one
  obtain ⟨A,B,hA,hB,nA,nB,sA,sB,dA,dB,e,h⟩ :=
    geometry 1 t one_ne_zero (by linarith) (by norm_num [k,d]; linarith)
      (by simpa using hp)
  refine ⟨A,B,hA,hB,nA,nB,sA,sB,dA,dB,by rw [e]; exact degree_at_one hp,?_⟩
  intro u hu v hv
  simpa using scaled (m := 1) (n := 1) (by norm_num) (h u hu v hv)
end DistanceFields.IntegerCubic
