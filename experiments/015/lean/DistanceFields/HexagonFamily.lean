import DistanceFields.PlanarBound
import DistanceFields.CubicPrimes
import DistanceFields.Examples
import DistanceFields.Quadric

/-! Theorem 4: infinitely many quadratic fields from two regular hexagons with integer lengths. -/
set_option autoImplicit false
noncomputable section
namespace DistanceFields.HexagonFamily
open IntermediateField Matrix Planar

/-- The regular hexagon of circumradius `ρ` about the origin with a vertex in direction `φ`. -/
def hexagon (ρ φ : ℝ) : Set P :=
  Set.range fun k : Fin 6 => ![ρ * Real.cos (φ + k * (Real.pi / 3)),
    ρ * Real.sin (φ + k * (Real.pi / 3))]

/-- The same vertices in the integer coordinates of `Hexagons`. -/
def vert (a : ℝ) (p : ℤ × ℤ) : P := ![a * p.1 / 2, a * p.2 * Real.sqrt 3 / 2]

private theorem trig : ∀ k : Fin 6,
    Real.cos ((k : ℝ) * (Real.pi / 3)) = (Hexagons.A k).1 / 2 ∧
    Real.sin ((k : ℝ) * (Real.pi / 3)) = (Hexagons.A k).2 * Real.sqrt 3 / 2 := by
  have c := Real.cos_pi_div_three
  have s := Real.sin_pi_div_three
  have e2 : (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
  have e3 : (3 : ℝ) * (Real.pi / 3) = Real.pi := by ring
  have e4 : (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
  have e5 : (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 := by ring
  intro k
  fin_cases k
  · norm_num [Hexagons.A]
  · norm_num [Hexagons.A, c, s]
  · norm_num [Hexagons.A, e2, Real.cos_pi_sub, Real.sin_pi_sub, c, s]
  · norm_num [Hexagons.A, e3]
  · norm_num [Hexagons.A, e4, Real.cos_add_pi, Real.sin_add_pi, c, s]; ring
  · norm_num [Hexagons.A, e5, Real.cos_two_pi_sub, Real.sin_two_pi_sub, c, s]; ring

private theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem first_eq (R : ℝ) : hexagon R 0 = Set.range fun k => vert R (Hexagons.A k) := by
  unfold hexagon
  congr 1
  funext k
  rw [zero_add, (trig k).1, (trig k).2]
  ext i; fin_cases i <;> simp [vert] <;> ring

theorem second_eq (U : ℝ) :
    hexagon (Real.sqrt 3 * U) (Real.pi / 6) = Set.range fun k => vert U (Hexagons.B k) := by
  unfold hexagon
  congr 1
  funext k
  rw [Real.cos_add, Real.sin_add, (trig k).1, (trig k).2, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  have h := s3
  ext i
  fin_cases i <;> fin_cases k <;> simp [vert, Hexagons.A, Hexagons.B] <;>
    first
      | ring1
      | linear_combination U / 2 * h
      | linear_combination -U / 2 * h
      | linear_combination Real.sqrt 3 * U / 4 * h
      | linear_combination -(Real.sqrt 3 * U) / 4 * h
      | (right; ring1)

theorem sq_vert (p q : ℤ × ℤ) (a b : ℝ) :
    sqDist (vert a p) (vert b q) =
      (a ^ 2 * Hexagons.dot p p + b ^ 2 * Hexagons.dot q q - 2 * a * b * Hexagons.dot p q) / 4 := by
  have h := Hexagons.formula p q a b
  simpa [sqDist, Fin.sum_univ_two, vert, Hexagons.d2, Hexagons.point] using h

def det (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem area_vert (a : ℝ) (p q r : ℤ × ℤ) :
    area (vert a p) (vert a q) (vert a r) = a ^ 2 * Real.sqrt 3 / 4 * det p q r := by
  simp [area, vert, det]; ring

theorem dets : (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      det (Hexagons.A i) (Hexagons.A j) (Hexagons.A k) ≠ 0) ∧
    (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      det (Hexagons.B i) (Hexagons.B j) (Hexagons.B k) ≠ 0) := by decide +kernel

/-- Three points with nonzero area span the plane. -/
theorem span_of_area {S : Set P} {p q r : P} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (h : area p q r ≠ 0) : affineSpan ℝ S = ⊤ := by
  apply affineSpan_eq_top_of_affFun
  intro f hf h0
  obtain ⟨c, b, e⟩ := aff_form hf
  have e1 := h0 p hp
  have e2 := h0 q hq
  have e3 := h0 r hr
  simp only [e, dotProduct, Fin.sum_univ_two] at e1 e2 e3
  have b0 : b 0 = 0 := by
    apply (mul_eq_zero.mp (show b 0 * area p q r = 0 from ?_)).resolve_right h
    unfold area
    linear_combination (r 1 - p 1) * (e2 - e1) - (q 1 - p 1) * (e3 - e1)
  have b1 : b 1 = 0 := by
    apply (mul_eq_zero.mp (show b 1 * area p q r = 0 from ?_)).resolve_right h
    unfold area
    linear_combination (q 0 - p 0) * (e3 - e1) - (r 0 - p 0) * (e2 - e1)
  ext x
  rw [b0, b1] at e1
  simp only [e, dotProduct, Fin.sum_univ_two, b0, b1, Pi.zero_apply]
  linarith

section one
variable {a : ℝ} (ha : a ≠ 0) (V : Fin 6 → ℤ × ℤ)
  (hV : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det (V i) (V j) (V k) ≠ 0)
include ha hV

private theorem area_ne (i j k : Fin 6) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    area (vert a (V i)) (vert a (V j)) (vert a (V k)) ≠ 0 := by
  rw [area_vert]
  exact mul_ne_zero (by positivity) (by exact_mod_cast hV i j k ij ik jk)

private theorem inj : Function.Injective fun k => vert a (V k) := by
  intro i j h
  by_contra ne
  obtain ⟨k, ik, jk⟩ := (by decide : ∀ i j : Fin 6, ∃ k : Fin 6, i ≠ k ∧ j ≠ k) i j
  apply area_ne ha V hV i j k ne ik jk
  have h' : vert a (V i) = vert a (V j) := h
  rw [h']; simp [area]

theorem six_card : (Set.range fun k => vert a (V k)).ncard = 6 := by
  rw [Set.ncard_range_of_injective (inj ha V hV)]; simp

theorem six_span : affineSpan ℝ (Set.range fun k => vert a (V k)) = ⊤ :=
  span_of_area ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (area_ne ha V hV 0 1 2 (by decide) (by decide) (by decide))

theorem six_defect : defect (Set.range fun k => vert a (V k)) ≤ 1 := by
  let e : Fin 5 ↪ Set.range fun k => vert a (V k) :=
    { toFun := fun i => ⟨_, ⟨i.castSucc, rfl⟩⟩
      inj' := fun i j h => Fin.castSucc_injective _ (inj ha V hV (congrArg Subtype.val h)) }
  apply rank_five e
  rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, _, ⟨k, rfl⟩, ij, ik, jk, h⟩
  exact area_ne ha V hV i j k (fun e => ij (by rw [e])) (fun e => ik (by rw [e]))
    (fun e => jk (by rw [e])) h
end one

/-! ### Fresh primes -/

/-- `3Δ` for the lengths `n² - 2n - 1`, `n² + 1`, `n² + 2n - 1`, as a product. -/
def g (n : ℤ) := n ^ 2 - 4 * n + 1
def cof (n : ℤ) := (n ^ 2 + 4 * n + 1) * (3 * n ^ 2 - 1) * (n ^ 2 - 3)
def E (n : ℤ) := g n * cof n

theorem E_eq (n : ℤ) : E n = 3 * (n ^ 2 + 1) ^ 4 - 4 * (4 * n * (n ^ 2 - 1)) ^ 2 := by
  unfold E g cof; ring

private theorem bez (n : ℤ) :
    (45 * n ^ 5 + 192 * n ^ 4 - 54 * n ^ 3 - 616 * n ^ 2 - 275 * n + 88) * g n +
      (56 - 15 * n) * cof n = 256 := by
  unfold g cof; ring

/-- Outside any finite set of primes there is one of multiplicity one in some value `E n`. -/
theorem fresh (M : ℕ) (hM : M ≠ 0) :
    ∃ p m : ℕ, p.Prime ∧ ¬p ∣ M ∧ ¬p ∣ 3 ∧ (p : ℤ) ∣ E (m + 5) ∧ ¬(p : ℤ) ^ 2 ∣ E (m + 5) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 768 * M := ⟨_, rfl⟩
  have big : 768 ≤ N := by have := Nat.pos_of_ne_zero hM; omega
  have hne : (g N).natAbs ≠ 1 := by
    have : 1 < g N := by unfold g; nlinarith [(by exact_mod_cast big : (768 : ℤ) ≤ N)]
    omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have h0 : (p : ℤ) ∣ g N := Int.natCast_dvd.mpr hd
  have pr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have out : ¬ p ∣ N := by
    intro h
    have h' : (p : ℤ) ∣ N := Int.natCast_dvd_natCast.mpr h
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h0 (dvd_mul_of_dvd_left h' ((N : ℤ) - 4))
      convert this using 1; unfold g; ring
    exact hp.not_dvd_one (by exact_mod_cast h1)
  have o768 : ¬ (p : ℤ) ∣ 768 := by
    intro h
    exact out (hN ▸ dvd_mul_of_dvd_left (by exact_mod_cast h) _)
  -- a value of the argument for which the first factor has multiplicity one
  obtain ⟨m, h1, h2⟩ : ∃ m : ℕ, (p : ℤ) ∣ g (m + 5) ∧ ¬(p : ℤ) ^ 2 ∣ g (m + 5) := by
    by_cases h : (p : ℤ) ^ 2 ∣ g N
    · refine ⟨N + p - 5, ?_⟩
      have e : (((N + p - 5 : ℕ) : ℤ) + 5) = N + p := by omega
      have ex : g (N + p) = g N + p * (2 * N - 4) + (p : ℤ) ^ 2 := by unfold g; ring
      rw [e, ex]
      refine ⟨dvd_add (dvd_add h0 (dvd_mul_right _ _)) (dvd_pow_self _ (by decide)), ?_⟩
      intro hh
      have h3 : (p : ℤ) ^ 2 ∣ p * (2 * N - 4) := by
        have := dvd_sub (dvd_sub hh (dvd_refl _)) h
        convert this using 1; ring
      rw [pow_two] at h3
      have h4 := (mul_dvd_mul_iff_left pr.ne_zero).mp h3
      apply o768
      have h5 : (p : ℤ) ∣ 12 := by
        have := dvd_sub (dvd_mul_of_dvd_left h4 (2 * (N : ℤ) - 4)) (dvd_mul_of_dvd_right h0 4)
        convert this using 1; unfold g; ring
      exact h5.trans (by norm_num)
    · refine ⟨N - 5, ?_⟩
      have e : (((N - 5 : ℕ) : ℤ) + 5) = N := by omega
      rw [e]; exact ⟨h0, h⟩
  have hc : ¬ (p : ℤ) ∣ cof (m + 5) := by
    intro h
    apply o768
    have := dvd_add (dvd_mul_of_dvd_right h1 (45 * ((m : ℤ) + 5) ^ 5 + 192 * (m + 5) ^ 4 -
      54 * (m + 5) ^ 3 - 616 * (m + 5) ^ 2 - 275 * (m + 5) + 88))
      (dvd_mul_of_dvd_right h (56 - 15 * ((m : ℤ) + 5)))
    rw [bez] at this
    exact this.trans (by norm_num)
  refine ⟨p, m, hp, fun h => out (hN ▸ dvd_mul_of_dvd_right h _), ?_,
    dvd_mul_of_dvd_left h1 _, ?_⟩
  · intro h
    exact o768 ((show (p : ℤ) ∣ 3 by exact_mod_cast h).trans (by norm_num))
  · intro h
    exact h2 (pr.pow_dvd_of_dvd_mul_right 2 hc h)

/-! ### One pair of hexagons -/

/-- The properties of the two hexagons with circumradii `R` and `ϱ`. -/
def Exhibits (K : IntermediateField ℚ ℝ) (R ϱ : ℝ) : Prop :=
  0 < ϱ ∧ ϱ < R ∧
  affineSpan ℝ (hexagon R 0) = ⊤ ∧ affineSpan ℝ (hexagon ϱ (Real.pi / 6)) = ⊤ ∧
  defect (hexagon R 0) = 1 ∧ defect (hexagon ϱ (Real.pi / 6)) = 1 ∧
  (∀ x ∈ hexagon R 0, ∀ y ∈ hexagon ϱ (Real.pi / 6), ∃ l : ℕ, 0 < l ∧ sqDist x y = (l : ℝ) ^ 2) ∧
  (∀ x ∈ hexagon R 0, ∀ y ∈ hexagon R 0, x ≠ y → Irrational (sqDist x y)) ∧
  (∀ x ∈ hexagon ϱ (Real.pi / 6), ∀ y ∈ hexagon ϱ (Real.pi / 6), x ≠ y → Irrational (sqDist x y)) ∧
  distField (hexagon R 0) (hexagon ϱ (Real.pi / 6)) = K

/-- The square root `√Δ`. -/
def root (m : ℕ) : ℝ := Real.sqrt ((E (m + 5) : ℝ) / 3)

theorem E_pos (m : ℕ) : 0 < E (m + 5) := by
  have : E (m + 5) = (m ^ 2 + 6 * m + 6) * ((m ^ 2 + 14 * m + 46) * (3 * m ^ 2 + 30 * m + 74) *
      (m ^ 2 + 10 * m + 22)) := by unfold E g cof; ring
  rw [this]; positivity

theorem root_sq (m : ℕ) : root m ^ 2 = (E (m + 5) : ℝ) / 3 :=
  Real.sq_sqrt (div_nonneg (by exact_mod_cast (E_pos m).le) (by norm_num))

theorem root_irr {p m : ℕ} (hp : p.Prime) (h3 : ¬p ∣ 3) (h1 : (p : ℤ) ∣ E (m + 5))
    (h2 : ¬(p : ℤ) ^ 2 ∣ E (m + 5)) : Irrational (root m) := by
  rintro ⟨s, hs⟩
  have e := root_sq m
  rw [← hs] at e
  have e' : (s : ℚ) ^ 2 * 3 = E (m + 5) := by
    have : ((s : ℝ)) ^ 2 * 3 = (E (m + 5) : ℝ) := by rw [e]; ring
    exact_mod_cast this
  exact IntegerCubic.different hp (r := 1) (s := s) (v := 3) h1 h2 (by exact_mod_cast h3)
    (by rw [one_pow, one_mul]; exact_mod_cast (E_pos m).ne') (by push_cast; linarith)

theorem exhibits (m : ℕ) (irr : Irrational (root m)) :
    ∃ R ϱ : ℝ, Exhibits ℚ⟮root m⟯ R ϱ := by
  obtain ⟨w, hw⟩ : ∃ w, w = root m := ⟨_, rfl⟩
  have w0 : 0 < w := by
    rw [hw]; exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast E_pos m) (by norm_num))
  let n : ℝ := m + 5
  let M : ℝ := (n ^ 2 + 1) ^ 2
  let h : ℝ := 4 * n * (n ^ 2 - 1)
  have n5 : 5 ≤ n := by simp [n]
  have hpos : 0 < h := by
    have : 0 < n ^ 2 - 1 := by nlinarith
    simp only [h]; positivity
  have w2 : w ^ 2 = M ^ 2 - 4 * h ^ 2 / 3 := by
    rw [hw, root_sq, E_eq]; push_cast; simp only [M, h, n]; ring
  have Mpos : 0 < M := by simp only [M]; positivity
  have wM : w < M := by nlinarith [sq_pos_of_pos hpos]
  obtain ⟨R, hR⟩ : ∃ R, R = Real.sqrt ((M + w) / 2) := ⟨_, rfl⟩
  have Rpos : 0 < R := by rw [hR]; exact Real.sqrt_pos.mpr (by positivity)
  have R2 : R ^ 2 = (M + w) / 2 := by rw [hR]; exact Real.sq_sqrt (by positivity)
  obtain ⟨U, hU⟩ : ∃ U, U = h / (3 * R) := ⟨_, rfl⟩
  have Upos : 0 < U := by rw [hU]; positivity
  have RU : R * U = h / 3 := by rw [hU]; field_simp
  have U2 : U ^ 2 = (M - w) / 6 := by
    have h1 : R ^ 2 * U ^ 2 = R ^ 2 * ((M - w) / 6) := by
      rw [← mul_pow, RU, R2]; linear_combination (1 / 12 : ℝ) * w2
    exact mul_left_cancel₀ (by positivity) h1
  have hs := s3
  have s0 : 0 < Real.sqrt 3 := by positivity
  have sA := six_span Rpos.ne' _ dets.1
  have sB := six_span Upos.ne' _ dets.2
  have cr (i j : Fin 6) : ∃ l : ℕ, 0 < l ∧
      sqDist (vert R (Hexagons.A i)) (vert U (Hexagons.B j)) = (l : ℝ) ^ 2 := by
    have e : sqDist (vert R (Hexagons.A i)) (vert U (Hexagons.B j)) =
        M - h / 6 * Hexagons.dot (Hexagons.A i) (Hexagons.B j) := by
      rw [sq_vert, Hexagons.data.1 i, Hexagons.data.2.1 j, R2, U2, mul_assoc 2 R U, RU]
      push_cast; ring
    rw [e]
    rcases Hexagons.data.2.2.1 i j with d | d | d <;> rw [d]
    · exact ⟨m ^ 2 + 8 * m + 14, by positivity, by push_cast; simp only [M, h, n]; ring⟩
    · exact ⟨m ^ 2 + 10 * m + 26, by positivity, by push_cast; simp only [M, h, n]; ring⟩
    · exact ⟨m ^ 2 + 12 * m + 34, by positivity, by push_cast; simp only [M, h, n]; ring⟩
  have same (a : ℝ) (p q : ℤ × ℤ) : sqDist (vert a p) (vert a q) =
      ((((Hexagons.dot p p + Hexagons.dot q q - 2 * Hexagons.dot p q : ℤ) : ℚ) / 4 : ℚ) : ℝ) *
        a ^ 2 := by rw [sq_vert]; push_cast; ring
  have Mrat : M = (((m + 5 : ℚ) ^ 2 + 1) ^ 2 : ℚ) := by simp only [M, n]; push_cast; ring
  have irr' : Irrational w := hw ▸ irr
  have iR : Irrational (R ^ 2) := by
    have h2 := (irr'.ratCast_add (((m + 5 : ℚ) ^ 2 + 1) ^ 2)).div_ratCast (q := 2) (by norm_num)
    rw [R2, Mrat]; simpa using h2
  have iU : Irrational (U ^ 2) := by
    have h2 := (irr'.neg.ratCast_add (((m + 5 : ℚ) ^ 2 + 1) ^ 2)).div_ratCast (q := 6) (by norm_num)
    rw [U2, Mrat, sub_eq_add_neg]; simpa using h2
  have inner (a : ℝ) (ia : Irrational (a ^ 2)) (p q : ℤ × ℤ)
      (hd : Hexagons.dot p p + Hexagons.dot q q - 2 * Hexagons.dot p q ≠ 0) :
      Irrational (sqDist (vert a p) (vert a q)) := by
    rw [same]
    exact ia.ratCast_mul (div_ne_zero (by exact_mod_cast hd) (by norm_num))
  have fld : distField (Set.range fun k => vert R (Hexagons.A k))
      (Set.range fun k => vert U (Hexagons.B k)) = ℚ⟮w⟯ := by
    have hq (q : ℚ) : (q : ℝ) ∈ ℚ⟮w⟯ := IntermediateField.algebraMap_mem _ q
    have mw : w ∈ ℚ⟮w⟯ := mem_adjoin_simple_self ℚ _
    have mM : M ∈ ℚ⟮w⟯ := Mrat ▸ hq _
    have mR : R ^ 2 ∈ ℚ⟮w⟯ := by rw [R2]; exact div_mem (add_mem mM mw) (by norm_num)
    have mU : U ^ 2 ∈ ℚ⟮w⟯ := by rw [U2]; exact div_mem (sub_mem mM mw) (by norm_num)
    have mC (i j) : sqDist (vert R (Hexagons.A i)) (vert U (Hexagons.B j)) ∈ ℚ⟮w⟯ := by
      obtain ⟨l, -, hl⟩ := cr i j
      rw [hl]; exact pow_mem (_root_.natCast_mem _ _) _
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (same R _ _) ▸ mul_mem (hq _) mR
      · exact mC i j
      · rw [sqDist_comm]; exact mC j i
      · exact (same U _ _) ▸ mul_mem (hq _) mU
    · apply adjoin_simple_le_iff.mpr
      have h01 : R ^ 2 ∈ distField (Set.range fun k => vert R (Hexagons.A k))
          (Set.range fun k => vert U (Hexagons.B k)) := by
        have e : R ^ 2 = sqDist (vert R (Hexagons.A 0)) (vert R (Hexagons.A 1)) := by
          rw [same]; simp [Hexagons.A, Hexagons.dot]
        rw [e]
        exact subset_adjoin ℚ _ ⟨_, Or.inl ⟨0, rfl⟩, _, Or.inl ⟨1, rfl⟩, rfl⟩
      have e : w = 2 * R ^ 2 - (((m + 5 : ℚ) ^ 2 + 1) ^ 2 : ℚ) := by rw [← Mrat, R2]; ring
      rw [e]
      exact sub_mem (mul_mem (by norm_num) h01) (IntermediateField.algebraMap_mem _ _)
  have nb : distField (Set.range fun k => vert R (Hexagons.A k))
      (Set.range fun k => vert U (Hexagons.B k)) ≠ ⊥ := by
    rw [fld]
    intro hb
    have : w ∈ (⊥ : IntermediateField ℚ ℝ) := hb ▸ mem_adjoin_simple_self ℚ w
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp this
    exact irr' ⟨q, hq⟩
  have cr' : ∀ x ∈ (Set.range fun k => vert R (Hexagons.A k)),
      ∀ y ∈ (Set.range fun k => vert U (Hexagons.B k)), ∃ q : ℚ, sqDist x y = q := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨l, -, hl⟩ := cr i j
    exact ⟨(l : ℚ) ^ 2, by push_cast; exact hl⟩
  have dA := six_defect Rpos.ne' _ dets.1
  have dB := six_defect Upos.ne' _ dets.2
  have dA' := fun h0 => nb (defect_zero _ _ sA sB cr' (Or.inl h0))
  have dB' := fun h0 => nb (defect_zero _ _ sA sB cr' (Or.inr h0))
  have dd : (∀ i j : Fin 6, i ≠ j → Hexagons.dot (Hexagons.A i) (Hexagons.A i) +
        Hexagons.dot (Hexagons.A j) (Hexagons.A j) -
        2 * Hexagons.dot (Hexagons.A i) (Hexagons.A j) ≠ 0) ∧
      (∀ i j : Fin 6, i ≠ j → Hexagons.dot (Hexagons.B i) (Hexagons.B i) +
        Hexagons.dot (Hexagons.B j) (Hexagons.B j) -
        2 * Hexagons.dot (Hexagons.B i) (Hexagons.B j) ≠ 0) := by decide +kernel
  refine ⟨R, Real.sqrt 3 * U, by positivity, ?_, ?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 Rpos.le
    rw [mul_pow, hs, U2, R2]; linarith
  · rw [first_eq, second_eq, ← hw]
    refine ⟨sA, sB, le_antisymm dA (Nat.one_le_iff_ne_zero.mpr dA'),
      le_antisymm dB (Nat.one_le_iff_ne_zero.mpr dB'), ?_, ?_, ?_, fld⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact cr i j
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact inner R iR _ _ (dd.1 i j fun e => hne (by rw [e]))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact inner U iU _ _ (dd.2 i j fun e => hne (by rw [e]))

/-! ### Different fields -/

private theorem form {b x : ℝ} (hb : b ^ 2 ∈ RatF) (ib : Irrational b) (hx : x ∈ ℚ⟮b⟯) :
    ∃ c d : ℚ, x = c + d * b := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hb
  have hq' : b ^ 2 = q := by simpa using hq.symm
  induction hx using IntermediateField.adjoin_induction with
  | mem x h => exact ⟨0, 1, by rw [Set.mem_singleton_iff.mp h]; simp⟩
  | algebraMap a => exact ⟨a, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    exact ⟨c + c', d + d', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    exact ⟨c * c' + d * d' * q, c * d' + d * c', by push_cast; linear_combination (d : ℝ) * d' * hq'⟩
  | inv x _ hx =>
    obtain ⟨c, d, rfl⟩ := hx
    by_cases h0 : (c : ℝ) + d * b = 0
    · exact ⟨0, 0, by simp [h0]⟩
    have h1 : (c : ℝ) - d * b ≠ 0 := by
      intro h
      by_cases hd : d = 0
      · apply h0; simp [hd] at h ⊢; exact h
      · apply ib
        refine ⟨c / d, ?_⟩
        push_cast
        rw [div_eq_iff (by exact_mod_cast hd)]; linarith
    refine ⟨c / (c ^ 2 - d ^ 2 * q), -d / (c ^ 2 - d ^ 2 * q), ?_⟩
    have e : (c : ℝ) ^ 2 - d ^ 2 * q = (c + d * b) * (c - d * b) := by
      linear_combination (d : ℝ) ^ 2 * hq'
    push_cast
    rw [e]; field_simp; ring

private theorem separate {p i j : ℕ} (hp : p.Prime) (h3 : ¬p ∣ 3) (hi : (p : ℤ) ∣ E (i + 5))
    (hi' : ¬(p : ℤ) ^ 2 ∣ E (i + 5)) (hj : ¬(p : ℤ) ∣ E (j + 5)) (irr : Irrational (root j))
    (e : ℚ⟮root i⟯ ≃+* ℚ⟮root j⟯) : False := by
  have rat (m : ℕ) : root m ^ 2 = ((E (m + 5) / 3 : ℚ) : ℝ) := by rw [root_sq]; push_cast; ring
  let x := e ⟨root i, mem_adjoin_simple_self ℚ _⟩
  have hx : (x : ℝ) ^ 2 = ((E (i + 5) / 3 : ℚ) : ℝ) := by
    obtain ⟨a, ha⟩ : ∃ a : ℚ, a = E (i + 5) / 3 := ⟨_, rfl⟩
    have hr := rat i
    rw [← ha] at hr ⊢
    have h1 : (⟨root i, mem_adjoin_simple_self ℚ _⟩ : ℚ⟮root i⟯) ^ 2 = (a : ℚ⟮root i⟯) := by
      apply Subtype.ext; simpa using hr
    have h2 : x ^ 2 = (a : ℚ⟮root j⟯) := by
      rw [← map_pow, h1, map_ratCast]
    simpa using congrArg (Subtype.val : ℚ⟮root j⟯ → ℝ) h2
  obtain ⟨c, d, hcd⟩ := form (by rw [rat]; exact IntermediateField.algebraMap_mem _ _) irr x.2
  have irri := root_irr hp h3 hi hi'
  have key : ((c ^ 2 + d ^ 2 * (E (j + 5) / 3) - E (i + 5) / 3 : ℚ) : ℝ) +
      ((2 * c * d : ℚ) : ℝ) * root j = 0 := by
    have := rat j
    rw [hcd] at hx
    push_cast at hx this ⊢
    linear_combination hx - (d : ℝ) ^ 2 * this
  have h0 : c * d = 0 := by
    by_contra hne
    apply irr
    refine ⟨-(c ^ 2 + d ^ 2 * (E (j + 5) / 3) - E (i + 5) / 3) / (2 * c * d), ?_⟩
    rw [Rat.cast_div, div_eq_iff (by
      have : 2 * c * d ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hne
      exact_mod_cast this)]
    rw [Rat.cast_neg]; linarith
  have h1 : c ^ 2 + d ^ 2 * (E (j + 5) / 3) = E (i + 5) / 3 := by
    have hz : ((2 * c * d : ℚ) : ℝ) = 0 := by rw [mul_assoc, h0]; simp
    rw [hz, zero_mul, add_zero] at key
    have := (Rat.cast_eq_zero (α := ℝ)).mp key
    linarith
  have ne : (1 : ℚ) ^ 2 * (E (i + 5) : ℚ) ≠ 0 := by
    rw [one_pow, one_mul]; exact_mod_cast (E_pos i).ne'
  rcases mul_eq_zero.mp h0 with h | h
  · exact IntegerCubic.different hp (s := d) hi hi' hj ne (by rw [h] at h1; linarith)
  · exact IntegerCubic.different hp (s := c) (v := 3) hi hi' (by exact_mod_cast h3) ne
      (by rw [h] at h1; push_cast; linarith)

/-- **Theorem 4 of the manuscript.** A sequence of pairwise nonisomorphic real quadratic fields,
each generated by the squared distances of two concentric regular hexagons with positive integer
cross-distances, irrational nonzero internal squared distances and both evaluation ranks five. -/
theorem infinitely_many :
    ∃ K : ℕ → IntermediateField ℚ ℝ,
      (∀ i, (∃ R ϱ : ℝ, Exhibits (K i) R ϱ) ∧ Module.finrank ℚ (K i) = 2) ∧
      ∀ i j, i ≠ j → IsEmpty (K i ≃+* K j) := by
  classical
  let Good (m : ℕ) := Irrational (root m)
  let New (a b : ℕ) := IsEmpty (ℚ⟮root b⟯ ≃+* ℚ⟮root a⟯)
  have step : ∀ S : Finset ℕ, (∀ a ∈ S, Good a) → ∃ b, Good b ∧ ∀ a ∈ S, New a b := by
    intro S hS
    have hn : (∏ a ∈ S, (E (a + 5)).natAbs) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
      Int.natAbs_ne_zero.mpr (E_pos a).ne'
    obtain ⟨p, m, hp, out, h3, h1, h2⟩ := fresh _ hn
    refine ⟨m, root_irr hp h3 h1 h2, fun a ha => ⟨separate hp h3 h1 h2 ?_ (hS a ha)⟩⟩
    exact fun h => out ((Int.natCast_dvd.mp h).trans
      (Finset.dvd_prod_of_mem (fun a : ℕ => (E (a + 5)).natAbs) ha))
  obtain ⟨F, hF, hnew⟩ := exists_seq_of_forall_finset_exists Good New step
  refine ⟨fun i => ℚ⟮root (F i)⟯, fun i => ⟨exhibits _ (hF i), ?_⟩, ?_⟩
  · have hr : root (F i) ^ 2 ∈ RatF := by
      rw [root_sq]
      exact div_mem (_root_.intCast_mem _ _) (by norm_num)
    obtain ⟨fd, ub⟩ := two_degree hr
    have pos : 0 < Module.finrank ℚ ℚ⟮root (F i)⟯ := Module.finrank_pos
    have ne : Module.finrank ℚ ℚ⟮root (F i)⟯ ≠ 1 := by
      intro h
      have hb := IntermediateField.finrank_eq_one_iff.mp h
      have hm : root (F i) ∈ (⊥ : IntermediateField ℚ ℝ) := hb ▸ mem_adjoin_simple_self ℚ _
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hm
      exact hF i ⟨q, hq⟩
    change Module.finrank ℚ ℚ⟮root (F i)⟯ = 2
    omega
  · intro i j hij
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact ⟨fun e => (hnew i j lt).false e.symm⟩
    · exact hnew j i gt
end DistanceFields.HexagonFamily
