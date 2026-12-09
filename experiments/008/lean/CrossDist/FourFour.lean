/-
Bidegree `(4, 4)` with multiplicities `3, 1, 2, …, 2` for seven anchors (Subsection 4.2 of the
note, added in revision 4), and the identities behind Lemma 4.12 (inversive transformations).

What is proved here, from the fields of `FibreData` and the hypothesis `4 g + |Σ| ≤ 4` (the
inequality of Lemma 4.1 of the note, which is not derived in Lean), for bidegree `(4, 4)` and
multiplicities `μ_T = 3`, `μ_S = 1` and `μ_i = 2` otherwise (`IsType312`):
* `g = 0` and `|Σ| = 4` (`four_four_genus`);
* every point of a special fibre of `z` has weight `α + [P ∈ Σ] + [P counted by u_i] = 2`, and
  every point of `Σ` lies in a special fibre of `z` (`four_four_weight`);
* the number `c_i` of points of `Σ` in the fibre of `z` over the `i`-th value (`s_i` in the note)
  satisfies `c_i + μ_i + 2 m = 4` for some `m` (`four_four_fibre`), and the `c_i` add up to `4`;
  the same for `w`;
* with a real structure (`RealStr`: an involution `τ` of the points that exchanges the values and
  the orders of `z` and `w`), the edge structure of Proposition 4.13 (c) of the note: there is an
  index `E ≠ T, S` (the index `D*` of the note) with `c_T = c_S = 1`, `c_E = 2`, `c_i = 0`
  otherwise, and every point of `Σ` is an edge `T → E`, `S → E`, `E → T` or `E → S`
  (`four_four_edges`).

What is NOT proved here: the fields of `FibreData` and the inequality `4 g + |Σ| ≤ 4` (standard
facts of curve theory, see `CurveCombinatorics.lean`); that a curve of this type has a real
structure (the reality argument `C · ι(C) = 32 < 34` of Proposition 4.13 (b)); the statements
about singularities, about the absence of ramification outside the special fibres, about the
points `R` with `α = 2`, and the genus of `Z` in Proposition 4.13 (a), (d), (e); the normal form
of Proposition 4.14 (a), the conditions (N1), (N2), and the converse in Proposition 4.14 (b).  The
Möbius identities at the end are the algebraic part of Lemma 4.12 (i), (ii); the field-theoretic
parts of that lemma are not formalised.  In their docstrings `M(u) = (m₁ u + m₂) / (m₃ u + m₄)` is
the Möbius transformation of Lemma 4.12, `Δ = m₁ m₄ - m₂ m₃`, and the variables `a, b, c, d` of
the Lean statements stand for `m₁, m₂, m₃, m₄`.
-/
import CrossDist.SevenAnchors

set_option autoImplicit false

open scoped ComplexConjugate

namespace CrossDist

namespace FibreData

variable {n : ℕ} (D : FibreData n)

/-- Summation over the fibres of a map to `Option κ` (the same statement as a private lemma of
`CurveCombinatorics.lean`). -/
theorem sum_over_fibres {ι κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (s : Finset ι) (v : ι → Option κ) (f : ι → M) :
    ∑ k : κ, ∑ P ∈ s with v P = some k, f P = ∑ P ∈ s with v P ≠ none, f P := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rcases Option.eq_none_or_eq_some (v P) with h | ⟨k, h⟩
  · simp [h]
  · simp [h]

/-- The weight of a point of a special fibre of `z` in the proof of Lemma 4.3 of the note: `α`,
plus one if the point lies in `Σ`, plus one if it is counted by one of the numbers `u_i`. -/
def weight (P : D.Pt) : ℕ :=
  D.α P + (if P ∈ D.oddPts then 1 else 0) +
    (if P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 then 1 else 0)

/-- Every point of a special fibre of `z` has weight at least two (the same statement as a private
lemma of `CurveCombinatorics.lean`). -/
theorem two_le_weight' (hn : 2 ≤ n) (P : D.Pt) (hz : D.zv P ≠ none) : 2 ≤ D.weight P := by
  unfold weight
  have h1 := D.α_pos P hz
  have key : P ∉ D.oddPts → D.α P = 1 → D.wv P = D.zv P := by
    intro hodd hα
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hz
    by_contra hw
    have := (D.parity_z hn P hodd i hi).1 (by rw [← hi]; exact hw)
    rw [hα] at this
    exact absurd this (by decide)
  by_cases hodd : P ∈ D.oddPts
  · rw [if_pos hodd]
    exact le_trans (by omega) (Nat.le_add_right _ _)
  · by_cases hα : D.α P = 1
    · have hc : P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 := ⟨hodd, key hodd hα, hα⟩
      rw [if_neg hodd, if_pos hc]
      omega
    · exact le_trans (by omega) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- The number `c_i` of points of `Σ` in the fibre of `z` over the `i`-th value. -/
def cZ (i : Option (Fin n)) : ℕ := (D.oddPts.filter fun P => D.zv P = some i).card

/-- The number of points of `Σ` in the fibre of `w` over the `i`-th value. -/
def cW (i : Option (Fin n)) : ℕ := (D.oddPts.filter fun P => D.wv P = some i).card

theorem swap_cZ (i : Option (Fin n)) : D.swap.cZ i = D.cW i := by
  unfold cZ cW
  rw [D.swap_oddPts]

/-- If every point of `Σ` lies in a special fibre of `z`, then the numbers `c_i` add up to
`|Σ|`. -/
theorem sum_cZ_eq (hz : ∀ P ∈ D.oddPts, D.zv P ≠ none) : ∑ i, D.cZ i = D.oddPts.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := D.zv) (s := D.oddPts) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Fintype.sum_option] at h
  have h0 : (D.oddPts.filter fun P => D.zv P = none) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun P hP => hz P hP
  rw [h0, Finset.card_empty, zero_add] at h
  exact h.symm

/-- A real structure on the data: an involution `τ` of the points with `z ∘ τ = conj ∘ w` and
`w ∘ τ = conj ∘ z`, recorded on the special values and the orders.  (For a curve `C` with
`ι(C) = C`, where `ι(z, w) = (conj w, conj z)`, the involution of the normalisation induced by `ι`
has these properties if `Pt` is the set of points at which `z` or `w` takes a special value.) -/
structure RealStr where
  τ : D.Pt → D.Pt
  τ_τ : ∀ P, τ (τ P) = P
  zv_τ : ∀ P, D.zv (τ P) = D.wv P
  wv_τ : ∀ P, D.wv (τ P) = D.zv P
  α_τ : ∀ P, D.α (τ P) = D.β P
  β_τ : ∀ P, D.β (τ P) = D.α P

variable {D}

/-- The involution maps `Σ` to itself. -/
theorem RealStr.mem_oddPts_iff (R : D.RealStr) (P : D.Pt) :
    R.τ P ∈ D.oddPts ↔ P ∈ D.oddPts := by
  simp only [oddPts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun j => ?_
  have h1 : D.ordZ (R.τ P) j = D.ordW P j := by
    unfold ordZ ordW
    rw [R.zv_τ, R.α_τ]
  have h2 : D.ordW (R.τ P) j = D.ordZ P j := by
    unfold ordZ ordW
    rw [R.wv_τ, R.β_τ]
  rw [h1, h2, add_comm]

/-- The involution maps the points of `Σ` in the fibre of `z` over the `i`-th value bijectively
onto the points of `Σ` in the fibre of `w` over the `i`-th value. -/
theorem RealStr.cW_eq_cZ (R : D.RealStr) (i : Option (Fin n)) : D.cW i = D.cZ i := by
  unfold cW cZ
  refine Finset.card_bij' (fun P _ => R.τ P) (fun P _ => R.τ P) ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨(R.mem_oddPts_iff P).mpr h1, by rw [R.zv_τ]; exact h2⟩
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨(R.mem_oddPts_iff P).mpr h1, by rw [R.wv_τ]; exact h2⟩
  · intro P _
    exact R.τ_τ P
  · intro P _
    exact R.τ_τ P

end FibreData

namespace FibreData

variable (D : FibreData 7)

/-- The multiplicities `3, 1, 2, …, 2` at the eight marked points: `μ_T = 3`, `μ_S = 1`, and
`μ_i = 2` for the other six indices. -/
def IsType312 (T S : Option (Fin 7)) : Prop :=
  T ≠ S ∧ D.μ T = 3 ∧ D.μ S = 1 ∧ ∀ i, i ≠ T → i ≠ S → D.μ i = 2

/-- **Proposition 4.13 (a) of the note, numerical part.**  Bidegree `(4, 4)` with multiplicities
`3, 1, 2, …, 2`: `g = 0` and `|Σ| = 4`. -/
theorem four_four_genus (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 4) (hw : D.dw = 4)
    {T S : Option (Fin 7)} (hμ : D.IsType312 T S) :
    D.g = 0 ∧ D.oddPts.card = 4 := by
  obtain ⟨hs, hsig, -, -⟩ := D.seven_structure h (by rw [hz, hw]) (by omega)
  obtain ⟨-, hT, -, -⟩ := hμ
  have hgen := D.genus_formula
  rw [hz, hw] at hgen
  rw [hz] at hs
  have hs' : ∑ i, (D.μ i : ℤ) = 16 := by exact_mod_cast hs
  -- the excess `μ_i (μ_i - 1) - (2 μ_i - 2) = (μ_i - 1) (μ_i - 2)` is non-negative, and `2` at `T`
  let e : Option (Fin 7) → ℤ := fun i => (D.μ i : ℤ) * ((D.μ i : ℤ) - 1) - (2 * (D.μ i : ℤ) - 2)
  have hex : ∀ i, 0 ≤ e i := by
    intro i
    show (0 : ℤ) ≤ (D.μ i : ℤ) * ((D.μ i : ℤ) - 1) - (2 * (D.μ i : ℤ) - 2)
    rcases Nat.lt_or_ge (D.μ i) 2 with hi | hi
    · obtain h0 | h1 : D.μ i = 0 ∨ D.μ i = 1 := by omega
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    · have : (2 : ℤ) ≤ D.μ i := by exact_mod_cast hi
      nlinarith
  have heT : e T = 2 := by
    show (D.μ T : ℤ) * ((D.μ T : ℤ) - 1) - (2 * (D.μ T : ℤ) - 2) = 2
    rw [hT]
    norm_num
  have hT2 : e T ≤ ∑ i, e i := Finset.single_le_sum (fun i _ => hex i) (Finset.mem_univ T)
  have hsum : ∑ i, e i = ∑ i, (D.μ i : ℤ) * ((D.μ i : ℤ) - 1) - (2 * ∑ i, (D.μ i : ℤ) - 16) := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  push_cast at hgen
  have hg0 : D.g = 0 := by
    have : (D.g : ℤ) ≤ 0 := by linarith
    omega
  refine ⟨hg0, ?_⟩
  rw [hg0] at hsig
  omega

/-- **Proposition 4.13 (c) of the note, first part.**  Every point of a special fibre of `z` has
weight exactly two: it lies in `Σ` and has `α = 1`, or it is counted by `u_i` (and has `α = 1`),
or it has `α = 2`.  Moreover every point of `Σ` lies in a special fibre of `z`. -/
theorem four_four_weight (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 4) (hw : D.dw = 4)
    {T S : Option (Fin 7)} (hμ : D.IsType312 T S) :
    (∀ P, D.zv P ≠ none → D.weight P = 2) ∧ ∀ P ∈ D.oddPts, D.zv P ≠ none := by
  obtain ⟨hg, hsig⟩ := D.four_four_genus h hz hw hμ
  obtain ⟨hs, -, hu, -⟩ := D.seven_structure h (by rw [hz, hw]) (by omega)
  obtain ⟨F, hF⟩ : ∃ F : Finset D.Pt, F = Finset.univ.filter fun P => D.zv P ≠ none := ⟨_, rfl⟩
  -- the eight special fibres of `z` have `32` points, counted with multiplicity
  have hA : ∑ P ∈ F, D.α P = 32 := by
    rw [hF, ← sum_over_fibres Finset.univ D.zv D.α]
    simp only [D.deg_z, hz, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, smul_eq_mul]
  -- the numbers `u_i` count points of `F`
  have hU : ∑ P ∈ F, (if P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 then 1 else 0) =
      ∑ i : Option (Fin 7), D.uZ i := by
    rw [hF, ← sum_over_fibres Finset.univ D.zv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [uZ, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hi : D.zv P = some i
    · simp [hi]
    · simp [hi]
  have hUμ : ∑ i : Option (Fin 7), D.uZ i = 16 := by
    rw [Finset.sum_congr rfl fun i _ => (hu i).1, hs, hz]
  -- the points of `Σ` in `F`
  obtain ⟨O, hO⟩ : ∃ O : Finset D.Pt, O = F.filter fun P => P ∈ D.oddPts := ⟨_, rfl⟩
  have hOcard : ∑ P ∈ F, (if P ∈ D.oddPts then 1 else 0) = O.card := by
    rw [hO, Finset.card_filter]
  have hOsub : O ⊆ D.oddPts := by
    rw [hO]
    intro P hP
    exact (Finset.mem_filter.mp hP).2
  have hOle : O.card ≤ 4 := hsig ▸ Finset.card_le_card hOsub
  -- every point of `F` has weight at least two
  have hle : ∀ P ∈ F, 2 ≤ D.weight P := fun P hP =>
    D.two_le_weight' (by norm_num) P (by rw [hF] at hP; exact (Finset.mem_filter.mp hP).2)
  have hsumw : ∑ P ∈ F, D.weight P = 32 + O.card + 16 := by
    unfold weight
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hOcard, hU, hUμ]
  -- Riemann–Hurwitz
  have hRH : (∑ P ∈ F, (D.α P : ℤ)) - F.card ≤ 6 := by
    have h' := D.rh_z
    rw [← hF] at h'
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hz, hg] at h'
    push_cast at h'
    linarith
  have hA' : (∑ P ∈ F, (D.α P : ℤ)) = 32 := by exact_mod_cast hA
  have h2F : ∑ P ∈ F, 2 ≤ ∑ P ∈ F, D.weight P := Finset.sum_le_sum hle
  rw [Finset.sum_const, smul_eq_mul] at h2F
  have hO4 : O.card = 4 := by
    have : (26 : ℤ) ≤ F.card := by linarith
    omega
  have heq : ∑ P ∈ F, 2 = ∑ P ∈ F, D.weight P := by
    rw [Finset.sum_const, smul_eq_mul, hsumw]
    have : (26 : ℤ) ≤ F.card := by linarith
    omega
  have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp heq
  refine ⟨fun P hP => (hpt P (by rw [hF]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)).symm,
    fun P hP => ?_⟩
  have hOeq : O = D.oddPts := Finset.eq_of_subset_of_card_le hOsub (by rw [hO4, hsig])
  rw [← hOeq, hO] at hP
  have := (Finset.mem_filter.mp hP).1
  rw [hF] at this
  exact (Finset.mem_filter.mp this).2

/-- **Proposition 4.13 (c) of the note, the fibres of `z`.**  The number `c_j` (`s_j` in the
note) of points of `Σ` in the fibre of `z` over the `j`-th value satisfies `c_j + μ_j + 2 m = 4`
for some `m` (the number of points of the fibre with `α = 2`). -/
theorem four_four_fibre (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 4) (hw : D.dw = 4)
    {T S : Option (Fin 7)} (hμ : D.IsType312 T S) (j : Option (Fin 7)) :
    ∃ m, D.cZ j + D.μ j + 2 * m = 4 := by
  obtain ⟨hwt, -⟩ := D.four_four_weight h hz hw hμ
  obtain ⟨-, -, hu, -⟩ := D.seven_structure h (by rw [hz, hw]) (by omega)
  obtain ⟨Fj, hFj⟩ : ∃ Fj : Finset D.Pt, Fj = Finset.univ.filter fun P => D.zv P = some j :=
    ⟨_, rfl⟩
  have hzj : ∀ P ∈ Fj, D.zv P = some j := fun P hP => by
    rw [hFj] at hP
    exact (Finset.mem_filter.mp hP).2
  have hdeg : ∑ P ∈ Fj, D.α P = 4 := by
    rw [hFj, ← hz]
    exact D.deg_z j
  have hw2 : ∑ P ∈ Fj, D.weight P = 2 * Fj.card := by
    rw [Finset.sum_congr rfl fun P hP => hwt P (by rw [hzj P hP]; exact Option.some_ne_none _),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hc : ∑ P ∈ Fj, (if P ∈ D.oddPts then 1 else 0) = D.cZ j := by
    rw [← Finset.card_filter, cZ]
    congr 1
    ext P
    simp only [Finset.mem_filter, hFj, Finset.mem_univ, true_and]
    exact and_comm
  have hU : ∑ P ∈ Fj, (if P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 then 1 else 0) =
      D.uZ j := by
    rw [← Finset.card_filter, uZ]
    congr 1
    ext P
    simp only [Finset.mem_filter, hFj, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hP, h1, h2, h3⟩
      exact ⟨h1, hP, by rw [h2, hP], h3⟩
    · rintro ⟨h1, hP, h2, h3⟩
      exact ⟨hP, h1, by rw [h2, hP], h3⟩
  have hsplit : ∑ P ∈ Fj, D.weight P = ∑ P ∈ Fj, D.α P + D.cZ j + D.uZ j := by
    unfold weight
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc, hU]
  have hcard : Fj.card ≤ 4 := by
    rw [← hdeg, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P hP => D.α_pos P (by rw [hzj P hP]; exact Option.some_ne_none _)
  have huj : D.uZ j = D.μ j := (hu j).1
  refine ⟨4 - Fj.card, ?_⟩
  omega

/-- The same for `w`. -/
theorem four_four_fibre_w (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 4) (hw : D.dw = 4)
    {T S : Option (Fin 7)} (hμ : D.IsType312 T S) (j : Option (Fin 7)) :
    ∃ m, D.cW j + D.μ j + 2 * m = 4 := by
  have h' := D.swap.four_four_fibre (by rw [D.swap_oddPts]; exact h) hw hz (T := T) (S := S) hμ j
  rw [D.swap_cZ] at h'
  exact h'

/-- Every point of `Σ` lies in a special fibre of `w`. -/
theorem four_four_oddPts_w (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 4) (hw : D.dw = 4)
    {T S : Option (Fin 7)} (hμ : D.IsType312 T S) : ∀ P ∈ D.oddPts, D.wv P ≠ none := by
  have h' := (D.swap.four_four_weight (by rw [D.swap_oddPts]; exact h) hw hz
    (T := T) (S := S) hμ).2
  rw [D.swap_oddPts] at h'
  exact h'

/-- **Proposition 4.13 (c) of the note, the edges.**  Bidegree `(4, 4)` with multiplicities
`μ_T = 3`, `μ_S = 1` and `μ_i = 2` otherwise, and a real structure.  Then there is an index
`E ≠ T, S` (the index `D*` of the note) such that `Σ` has one point in the fibre of `z` over
`a_T`, one over `a_S`, two over `a_E` and none in the other fibres, and every point `P` of `Σ`
is an edge `T → E`, `S → E`, `E → T` or `E → S` (an edge `i → j` is a point with `z P = a_i`
and `w P = conj a_j`). -/
theorem four_four_edges (h : 4 * D.g + D.oddPts.card ≤ 4) (hz : D.dz = 4) (hw : D.dw = 4)
    {T S : Option (Fin 7)} (hμ : D.IsType312 T S) (R : D.RealStr) :
    ∃ E, E ≠ T ∧ E ≠ S ∧ D.cZ T = 1 ∧ D.cZ S = 1 ∧ D.cZ E = 2 ∧
      (∀ i, i ≠ T → i ≠ S → i ≠ E → D.cZ i = 0) ∧
      ∀ P ∈ D.oddPts,
        (D.zv P = some T ∧ D.wv P = some E) ∨ (D.zv P = some S ∧ D.wv P = some E) ∨
        (D.zv P = some E ∧ D.wv P = some T) ∨ (D.zv P = some E ∧ D.wv P = some S) := by
  have hsig := (D.four_four_genus h hz hw hμ).2
  have hfz := D.four_four_fibre h hz hw hμ
  have hzne := (D.four_four_weight h hz hw hμ).2
  have hwne := D.four_four_oddPts_w h hz hw hμ
  have hsum : ∑ i, D.cZ i = 4 := by rw [D.sum_cZ_eq hzne, hsig]
  obtain ⟨hTS, hT, hS, hD⟩ := hμ
  -- no loops: a point of `Σ` does not lie over a marked point
  have hloop : ∀ P ∈ D.oddPts, ∀ i, D.zv P = some i → D.wv P ≠ some i := fun P hP i hzi hwi =>
    (D.seven_branches h (by rw [hz, hw]) (by omega) i P hzi hwi).1 hP
  -- a point of `Σ` in a fibre forces the count of that fibre to be positive
  have hpos : ∀ P ∈ D.oddPts, ∀ i, D.zv P = some i → D.cZ i ≠ 0 := fun P hP i hi => by
    unfold cZ
    exact (Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hi⟩⟩).ne'
  have hposw : ∀ P ∈ D.oddPts, ∀ i, D.wv P = some i → D.cZ i ≠ 0 := fun P hP i hi => by
    rw [← R.cW_eq_cZ i]
    unfold cW
    exact (Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hi⟩⟩).ne'
  -- the counts for `z`
  have hcT : D.cZ T = 1 := by
    obtain ⟨m, hm⟩ := hfz T
    rw [hT] at hm
    omega
  have hcS : D.cZ S = 1 ∨ D.cZ S = 3 := by
    obtain ⟨m, hm⟩ := hfz S
    rw [hS] at hm
    omega
  have hcD : ∀ i, i ≠ T → i ≠ S → D.cZ i = 0 ∨ D.cZ i = 2 := fun i h1 h2 => by
    obtain ⟨m, hm⟩ := hfz i
    rw [hD i h1 h2] at hm
    omega
  -- `c_i ≤ 2`: the points of `Σ` over `a_i` for `z` and for `w` are disjoint, and equal in number
  have hle2 : ∀ i, D.cZ i ≤ 2 := by
    intro i
    have hdisj : Disjoint (D.oddPts.filter fun P => D.zv P = some i)
        (D.oddPts.filter fun P => D.wv P = some i) := by
      rw [Finset.disjoint_filter]
      intro P hP hzi hwi
      exact hloop P hP i hzi hwi
    have hsub : (D.oddPts.filter fun P => D.zv P = some i) ∪
        (D.oddPts.filter fun P => D.wv P = some i) ⊆ D.oddPts :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have hcw := R.cW_eq_cZ i
    unfold cW at hcw
    unfold cZ at hcw ⊢
    omega
  have hcS1 : D.cZ S = 1 := by
    have := hle2 S
    omega
  -- the index `E`
  have hrest : ∃ E, E ≠ T ∧ E ≠ S ∧ D.cZ E = 2 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ i, i ≠ T ∧ i ≠ S → D.cZ i = 0 := fun i ⟨h1, h2⟩ => by
      rcases hcD i h1 h2 with h' | h'
      · exact h'
      · exact absurd h' (hno i h1 h2)
    have := Fintype.sum_eq_add T S hTS h0
    omega
  obtain ⟨E, hET, hES, hcE⟩ := hrest
  have hothers : ∀ i, i ≠ T → i ≠ S → i ≠ E → D.cZ i = 0 := by
    intro i h1 h2 h3
    rcases hcD i h1 h2 with h0 | h2'
    · exact h0
    · exfalso
      have hsub : ({T, S, E, i} : Finset (Option (Fin 7))) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := D.cZ) hsub
      rw [Finset.sum_insert (by simp [hTS, hET.symm, h1.symm]),
        Finset.sum_insert (by simp [hES.symm, h2.symm]), Finset.sum_insert (by simp [h3.symm]),
        Finset.sum_singleton] at hle
      omega
  -- the points of `Σ` over `E` for `w` are the points of `Σ` over `T` and over `S` for `z`
  have hsubWE : (D.oddPts.filter fun P => D.wv P = some E) ⊆
      (D.oddPts.filter fun P => D.zv P = some T) ∪ (D.oddPts.filter fun P => D.zv P = some S) := by
    intro P hP
    obtain ⟨hP, hwE⟩ := Finset.mem_filter.mp hP
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hzne P hP)
    have hiE : i ≠ E := fun e => hloop P hP i hi (by rw [e]; exact hwE)
    by_cases hiT : i = T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by rw [hi, hiT]⟩)
    · by_cases hiS : i = S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, by rw [hi, hiS]⟩)
      · exact absurd (hothers i hiT hiS hiE) (hpos P hP i hi)
  have hWE : (D.oddPts.filter fun P => D.wv P = some E) =
      (D.oddPts.filter fun P => D.zv P = some T) ∪ (D.oddPts.filter fun P => D.zv P = some S) := by
    refine Finset.eq_of_subset_of_card_le hsubWE ?_
    have h1 := Finset.card_union_le (D.oddPts.filter fun P => D.zv P = some T)
      (D.oddPts.filter fun P => D.zv P = some S)
    have h2 := R.cW_eq_cZ E
    unfold cW at h2
    rw [hcE] at h2
    unfold cZ at hcT hcS1
    omega
  refine ⟨E, hET, hES, hcT, hcS1, hcE, hothers, fun P hP => ?_⟩
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hzne P hP)
  by_cases hiT : i = T
  · have hmem : P ∈ D.oddPts.filter fun P => D.wv P = some E := by
      rw [hWE]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by rw [hi, hiT]⟩)
    exact Or.inl ⟨by rw [hi, hiT], (Finset.mem_filter.mp hmem).2⟩
  · by_cases hiS : i = S
    · have hmem : P ∈ D.oddPts.filter fun P => D.wv P = some E := by
        rw [hWE]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, by rw [hi, hiS]⟩)
      exact Or.inr (Or.inl ⟨by rw [hi, hiS], (Finset.mem_filter.mp hmem).2⟩)
    · by_cases hiE : i = E
      · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hwne P hP)
        have hjE : j ≠ E := fun e => hloop P hP i hi (by rw [hj, e, hiE])
        by_cases hjT : j = T
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [hi, hiE], by rw [hj, hjT]⟩))
        · by_cases hjS : j = S
          · exact Or.inr (Or.inr (Or.inr ⟨by rw [hi, hiE], by rw [hj, hjS]⟩))
          · exact absurd (hothers j hjT hjS hjE) (hposw P hP j hj)
      · exact absurd (hothers i hiT hiS hiE) (hpos P hP i hi)

end FibreData

/-! ### Non-vacuity for the type `3, 1, 2, …, 2`

Combinatorial data with `dz = dw = 4`, `g = 0`, `μ = 3` at index `0`, `μ = 1` at index `1` and
`μ = 2` at the other six indices, together with a real structure, that satisfy all fields of
`FibreData` and `RealStr`.  Points `0`–`2`: the three points over `p_0`; point `3`: the point over
`p_1`; points `4`–`15`: two points over each of `p_2, …, p_6, p_∞`; points `16`–`19`: the four
points of `Σ`, edges `0 → 2`, `2 → 0`, `1 → 2`, `2 → 1`; points `20`–`25`: one point with
`α = 2` in the fibre of `z` over `a_1, a_3, …, a_6, ∞`; points `26`–`31`: their images under `τ`.
These are combinatorial data only: they show that the theorems above apply to some data, and that
the fields of `FibreData` and `RealStr` do not exclude the type.  Whether a curve has these data is
the open question of Subsection 4.2 of the note. -/

namespace FourFourExample

open SevenExample

/-- The values of `z` at the 32 points. -/
def zv : Fin 32 → Option (Option (Fin 7)) :=
  ![av 0, av 0, av 0, av 1, av 2, av 2, av 3, av 3, av 4, av 4, av 5, av 5, av 6, av 6, inf, inf,
    av 0, av 2, av 1, av 2,
    av 1, av 3, av 4, av 5, av 6, inf,
    nb, nb, nb, nb, nb, nb]

/-- The values of `w` at the 32 points. -/
def wv : Fin 32 → Option (Option (Fin 7)) :=
  ![av 0, av 0, av 0, av 1, av 2, av 2, av 3, av 3, av 4, av 4, av 5, av 5, av 6, av 6, inf, inf,
    av 2, av 0, av 2, av 1,
    nb, nb, nb, nb, nb, nb,
    av 1, av 3, av 4, av 5, av 6, inf]

/-- The orders `α`. -/
def α : Fin 32 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]

/-- The orders `β`. -/
def β : Fin 32 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

/-- The multiplicities: `3` at index `0`, `1` at index `1`, `2` elsewhere. -/
def μ : Option (Fin 7) → ℕ
  | some k => if k.val = 0 then 3 else if k.val = 1 then 1 else 2
  | none => 2

/-- The involution. -/
def τ : Fin 32 → Fin 32 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 19, 18,
    26, 27, 28, 29, 30, 31, 20, 21, 22, 23, 24, 25]

end FourFourExample

/-- **Non-vacuity for bidegree `(4, 4)` and multiplicities `3, 1, 2, …, 2`.** -/
def FibreData.fourFourExample : FibreData 7 where
  Pt := Fin 32
  zv := FourFourExample.zv
  wv := FourFourExample.wv
  α := FourFourExample.α
  β := FourFourExample.β
  dz := 4
  dw := 4
  g := 0
  μ := FourFourExample.μ
  α_pos := by decide +kernel
  β_pos := by decide +kernel
  deg_z := by decide +kernel
  deg_w := by decide +kernel
  rh_z := by decide +kernel
  rh_w := by decide +kernel
  branches_le := by decide +kernel
  genus_formula := by decide +kernel
  dz_pos := by decide
  dw_pos := by decide

/-- The real structure of the example. -/
def FibreData.fourFourExampleReal : FibreData.fourFourExample.RealStr where
  τ := FourFourExample.τ
  τ_τ := by
    show ∀ P : Fin 32, FourFourExample.τ (FourFourExample.τ P) = P
    decide +kernel
  zv_τ := by
    show ∀ P : Fin 32, FourFourExample.zv (FourFourExample.τ P) = FourFourExample.wv P
    decide +kernel
  wv_τ := by
    show ∀ P : Fin 32, FourFourExample.wv (FourFourExample.τ P) = FourFourExample.zv P
    decide +kernel
  α_τ := by
    show ∀ P : Fin 32, FourFourExample.α (FourFourExample.τ P) = FourFourExample.β P
    decide +kernel
  β_τ := by
    show ∀ P : Fin 32, FourFourExample.β (FourFourExample.τ P) = FourFourExample.α P
    decide +kernel

/-- In the example `Σ` has four points. -/
theorem FibreData.fourFourExample_oddPts : FibreData.fourFourExample.oddPts.card = 4 := by
  decide +kernel

/-- The example satisfies the hypotheses of `FibreData.four_four_edges`. -/
theorem FibreData.fourFourExample_hyp :
    4 * FibreData.fourFourExample.g + FibreData.fourFourExample.oddPts.card ≤ 4 ∧
      FibreData.fourFourExample.dz = 4 ∧ FibreData.fourFourExample.dw = 4 ∧
      FibreData.fourFourExample.IsType312 (some 0) (some 1) := by
  refine ⟨by decide +kernel, rfl, rfl, by decide, rfl, rfl, ?_⟩
  intro i h0 h1
  rcases i with _ | ⟨k, hk⟩
  · rfl
  · show (if k = 0 then 3 else if k = 1 then 1 else 2) = 2
    have h0' : k ≠ 0 := fun e => h0 (by subst e; rfl)
    have h1' : k ≠ 1 := fun e => h1 (by subst e; rfl)
    simp [h0', h1']

/-- The conclusion of `FibreData.four_four_edges` for the example. -/
example :=
  FibreData.fourFourExample.four_four_edges FibreData.fourFourExample_hyp.1 rfl rfl
    FibreData.fourFourExample_hyp.2.2.2 FibreData.fourFourExampleReal

/-! ### Möbius transformations and the marked points (Lemma 4.12 (ii) of the note) -/

namespace Inversive

/-- `M u - M v = Δ (u - v) / ((m₃ u + m₄) (m₃ v + m₄))`. -/
theorem moebius_sub (a b c d u v : ℂ) (hu : c * u + d ≠ 0) (hv : c * v + d ≠ 0) :
    (a * u + b) / (c * u + d) - (a * v + b) / (c * v + d) =
      (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) := by
  rw [div_sub_div _ _ hu hv]
  congr 1
  ring

/-- `M u - m₁ / m₃ = -Δ / (m₃ (m₃ u + m₄))`: the value `M(∞) = m₁ / m₃`. -/
theorem moebius_sub_infty (a b c d u : ℂ) (hc : c ≠ 0) (hu : c * u + d ≠ 0) :
    (a * u + b) / (c * u + d) - a / c = -(a * d - b * c) / (c * (c * u + d)) := by
  rw [div_sub_div _ _ hu hc, mul_comm (c * u + d) c]
  congr 1
  ring

/-- The case `m₃ ≠ 0`, `m₃ v + m₄ ≠ 0` of Lemma 4.12 (ii):
`u - v = -((m₃ v + m₄) / m₃) · (M u - M v) / (M u - M ∞)`. -/
theorem moebius_ratio (a b c d u v : ℂ) (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0)
    (hu : c * u + d ≠ 0) (hv : c * v + d ≠ 0) :
    u - v = -((c * v + d) / c) *
      (((a * u + b) / (c * u + d) - (a * v + b) / (c * v + d)) /
        ((a * u + b) / (c * u + d) - a / c)) := by
  rw [moebius_sub a b c d u v hu hv, moebius_sub_infty a b c d u hc hu]
  have key : (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) /
      (-(a * d - b * c) / (c * (c * u + d))) = -(c * (u - v)) / (c * v + d) := by
    rw [div_div_div_eq,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hu hv) (neg_ne_zero.mpr hdet)) hv]
    ring
  rw [key, neg_div, mul_neg, neg_mul, neg_neg, div_mul_div_comm,
    eq_div_iff (mul_ne_zero hc hv)]
  ring

/-- The case `m₃ v + m₄ = 0` (`M v = ∞`) of Lemma 4.12 (ii): `u - v = -Δ m₃⁻² / (M u - M ∞)`. -/
theorem moebius_pole (a b c d u v : ℂ) (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0)
    (hu : c * u + d ≠ 0) (hv : c * v + d = 0) :
    u - v = -(a * d - b * c) / c ^ 2 / ((a * u + b) / (c * u + d) - a / c) := by
  rw [moebius_sub_infty a b c d u hc hu, div_div_div_eq,
    eq_div_iff (mul_ne_zero (pow_ne_zero 2 hc) (neg_ne_zero.mpr hdet))]
  have hd : d = -(c * v) := by linear_combination hv
  rw [hd]
  ring

/-- The case `m₃ = 0` of Lemma 4.12 (ii): `u - v = (m₄ / m₁) (M u - M v)`. -/
theorem moebius_affine (a b d u v : ℂ) (ha : a ≠ 0) (hd : d ≠ 0) :
    u - v = d / a * ((a * u + b) / d - (a * v + b) / d) := by
  rw [div_sub_div_same, div_mul_div_comm, eq_div_iff (mul_ne_zero ha hd)]
  ring

/-- Lemma 4.12 (i): `conj (M̄ w) = M (conj w)`, where `M̄` has the conjugate coefficients. -/
theorem moebius_conj (a b c d w : ℂ) :
    conj ((conj a * w + conj b) / (conj c * w + conj d)) = (a * conj w + b) / (c * conj w + d) := by
  simp [map_div₀]

end Inversive

end CrossDist
