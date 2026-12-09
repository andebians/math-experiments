/-
The combinatorial core of Lemmas 4.2, 4.3 and Proposition 4.5 of the note.
-/
import CrossDist.Counting

set_option autoImplicit false

namespace CrossDist

/-- The combinatorial data of an irreducible curve `C ⊂ ℙ¹ × ℙ¹` on which the coordinates `z` and
`w` are not constant (case (G) of the note), relative to `n` anchors.  The index set of the
branch values is `Option (Fin n)`: `some i` stands for `a_i` (respectively `conj a_i` for the
coordinate `w`) and `none` for `∞`.

* `Pt` is a finite set of points of the normalisation of `C` that contains every point at which
  `z` or `w` takes a branch value;
* `zv P = some i` means `z P = a_i` (or `∞`), and `zv P = none` that `z P` is not a branch value;
  `wv` is the same for `w`;
* `α P` is the order of vanishing at `P` of `z - a_i` (of `1 / z` for `∞`), `β P` that of
  `w - conj a_i` (of `1 / w`);
* `dz`, `dw` are the degrees of `z`, `w` as maps to `ℙ¹`, `g` is the genus of the normalisation,
  and `μ i` is the multiplicity of `C` at the point `(a_i, conj a_i)` (at `(∞, ∞)` for `none`).

The fields `deg_z` … `genus_formula` are the geometric facts used in Section 4 of the note; they
are standard, and they are NOT proved here (see the documentation of each field). -/
structure FibreData (n : ℕ) where
  Pt : Type
  [fintypePt : Fintype Pt]
  [decEqPt : DecidableEq Pt]
  zv : Pt → Option (Option (Fin n))
  wv : Pt → Option (Option (Fin n))
  α : Pt → ℕ
  β : Pt → ℕ
  dz : ℕ
  dw : ℕ
  g : ℕ
  μ : Option (Fin n) → ℕ
  /-- orders of vanishing are positive -/
  α_pos : ∀ P, zv P ≠ none → 1 ≤ α P
  β_pos : ∀ P, wv P ≠ none → 1 ≤ β P
  /-- a fibre of a map of degree `dz` has `dz` points, counted with multiplicity -/
  deg_z : ∀ i : Option (Fin n), ∑ P with zv P = some i, α P = dz
  deg_w : ∀ i : Option (Fin n), ∑ P with wv P = some i, β P = dw
  /-- Riemann–Hurwitz for `z : C̃ → ℙ¹`: the total ramification is `2 dz - 2 + 2 g`, and the
  special fibres contribute at most that much -/
  rh_z : ∑ P with zv P ≠ none, ((α P : ℤ) - 1) ≤ 2 * dz - 2 + 2 * g
  rh_w : ∑ P with wv P ≠ none, ((β P : ℤ) - 1) ≤ 2 * dw - 2 + 2 * g
  /-- the multiplicity of `C` at a point is at least the number of branches through it -/
  branches_le : ∀ i : Option (Fin n), (Finset.univ.filter fun P => zv P = some i ∧ wv P = some i).card ≤ μ i
  /-- genus formula on `ℙ¹ × ℙ¹`: the arithmetic genus of a curve of bidegree `(dz, dw)` is
  `(dz - 1) (dw - 1)`, and a point of multiplicity `μ` lowers the genus by at least
  `μ (μ - 1) / 2` -/
  genus_formula : ∑ i : Option (Fin n), (μ i : ℤ) * ((μ i : ℤ) - 1) ≤ 2 * ((dz : ℤ) - 1) * ((dw : ℤ) - 1) - 2 * g
  /-- the function `z` is not constant on the curve (case (G) of Section 4 of the note), so
  its degree is positive; without the fields `dz_pos` and `dw_pos` the theorem
  `bidegree_one_of_le` would be false (take the empty set of points and `dz = dw = 0`) -/
  dz_pos : 1 ≤ dz
  /-- the function `w` is not constant on the curve -/
  dw_pos : 1 ≤ dw

attribute [instance] FibreData.fintypePt FibreData.decEqPt

namespace FibreData

variable {n : ℕ} (D : FibreData n)

/-- The order at `P` of the function `z - a_j`. -/
def ordZ (P : D.Pt) (j : Fin n) : ℤ :=
  if D.zv P = some (some j) then (D.α P : ℤ) else if D.zv P = some none then -(D.α P : ℤ) else 0

/-- The order at `P` of the function `w - conj a_j`. -/
def ordW (P : D.Pt) (j : Fin n) : ℤ :=
  if D.wv P = some (some j) then (D.β P : ℤ) else if D.wv P = some none then -(D.β P : ℤ) else 0

/-- The set `Σ` of the note: the points at which some `f_j = (z - a_j) (w - conj a_j)` has odd
order. -/
def oddPts : Finset D.Pt :=
  Finset.univ.filter fun P => ∃ j : Fin n, Odd (D.ordZ P j + D.ordW P j)

end FibreData

-- ===================== TARGETS OF CurveCombinatorics.lean =====================
namespace FibreData

variable {n : ℕ} (D : FibreData n)

/-- Outside `oddPts` all the orders `ordZ P j + ordW P j` are even. -/
private theorem ord_emod_two (P : D.Pt) (hP : P ∉ D.oddPts) (j : Fin n) :
    (D.ordZ P j + D.ordW P j) % 2 = 0 := by
  rw [← Int.even_iff, ← Int.not_odd_iff_even]
  intro h
  exact hP (Finset.mem_filter.mpr ⟨Finset.mem_univ P, j, h⟩)

/-- **Lemma 4.2 of the note (parity)**, for the coordinate `z`. -/
theorem parity_z (hn : 2 ≤ n) (P : D.Pt) (hP : P ∉ D.oddPts) (i : Option (Fin n))
    (hz : D.zv P = some i) :
    (D.wv P ≠ some i → Even (D.α P)) ∧ (D.wv P = some i → Even (D.α P + D.β P)) := by
  have hev := D.ord_emod_two P hP
  have hne : ∀ k : Fin n, ∃ j : Fin n, k ≠ j := fun k => by
    by_cases hk : k = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hk]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, hk⟩
  simp only [Nat.even_iff]
  rcases i with _ | i₀
  · -- `z P = ∞`
    rcases hw : D.wv P with _ | _ | k
    · have h1 := hev ⟨0, by omega⟩
      simp only [ordZ, ordW, hz, hw, reduceCtorEq, Option.some.injEq, if_true, if_false] at h1
      exact ⟨fun _ => by omega, fun h => by simp at h⟩
    · have h1 := hev ⟨0, by omega⟩
      simp only [ordZ, ordW, hz, hw, reduceCtorEq, Option.some.injEq, if_true, if_false] at h1
      exact ⟨fun h => by simp at h, fun _ => by omega⟩
    · obtain ⟨j, hj⟩ := hne k
      have h1 := hev j
      simp only [ordZ, ordW, hz, hw, reduceCtorEq, Option.some.injEq, if_true, if_false, hj] at h1
      exact ⟨fun _ => by omega, fun h => by simp at h⟩
  · -- `z P = a_{i₀}`
    rcases hw : D.wv P with _ | _ | k
    · have h1 := hev i₀
      simp only [ordZ, ordW, hz, hw, reduceCtorEq, Option.some.injEq, if_true, if_false] at h1
      exact ⟨fun _ => by omega, fun h => by simp at h⟩
    · obtain ⟨j, hj⟩ := hne i₀
      have h1 := hev i₀
      have h2 := hev j
      simp only [ordZ, ordW, hz, hw, reduceCtorEq, Option.some.injEq, if_true, if_false, hj]
        at h1 h2
      exact ⟨fun _ => by omega, fun h => by simp at h⟩
    · have h1 := hev i₀
      simp only [ordZ, ordW, hz, hw, reduceCtorEq, Option.some.injEq, if_true, if_false] at h1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hk : k ≠ i₀ := fun e => h (by rw [e])
        simp only [hk, if_false] at h1
        omega
      · have hk : k = i₀ := by simpa using h
        simp only [hk, if_true] at h1
        omega

/-- Exchange of the two coordinates `z` and `w`.  The fields of `FibreData` are symmetric in the
two coordinates, so that the statements for `w` follow from those for `z`. -/
@[reducible] def swap : FibreData n where
  Pt := D.Pt
  zv := D.wv
  wv := D.zv
  α := D.β
  β := D.α
  dz := D.dw
  dw := D.dz
  g := D.g
  μ := D.μ
  α_pos := D.β_pos
  β_pos := D.α_pos
  deg_z := D.deg_w
  deg_w := D.deg_z
  rh_z := D.rh_w
  rh_w := D.rh_z
  branches_le := fun i => by simpa only [and_comm] using D.branches_le i
  genus_formula := by have := D.genus_formula; linarith
  dz_pos := D.dw_pos
  dw_pos := D.dz_pos

/-- The set `Σ` does not change if the coordinates are exchanged. -/
theorem swap_oddPts : D.swap.oddPts = D.oddPts := by
  refine Finset.filter_congr fun P _ => exists_congr fun j => ?_
  show Odd (D.ordW P j + D.ordZ P j) ↔ Odd (D.ordZ P j + D.ordW P j)
  rw [add_comm]

/-- The same for the coordinate `w`. -/
theorem parity_w (hn : 2 ≤ n) (P : D.Pt) (hP : P ∉ D.oddPts) (i : Option (Fin n))
    (hw : D.wv P = some i) :
    (D.zv P ≠ some i → Even (D.β P)) ∧ (D.zv P = some i → Even (D.α P + D.β P)) := by
  have h := D.swap.parity_z hn P (by rw [D.swap_oddPts]; exact hP) i hw
  exact ⟨h.1, fun hz => by rw [add_comm]; exact h.2 hz⟩

/-- The number `u_i` of the note: points outside `Σ` over `(a_i, conj a_i)` with `α = 1`. -/
def uZ (i : Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun P => P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.α P = 1).card

/-- The number `u_i'` of the note. -/
def uW (i : Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun P => P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.β P = 1).card

/-- The number `u_i` of the exchanged data is the number `u_i'`. -/
theorem swap_uZ (i : Option (Fin n)) : D.swap.uZ i = D.uW i := by
  refine congrArg Finset.card (Finset.filter_congr fun P _ => ?_)
  rw [D.swap_oddPts]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩⟩

/-- Summation over the fibres of a map `v` to `Option κ`: the fibres over the values `some k`
partition the set where `v ≠ none`. -/
private theorem sum_fibres {ι κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (s : Finset ι) (v : ι → Option κ) (f : ι → M) :
    ∑ k : κ, ∑ P ∈ s with v P = some k, f P = ∑ P ∈ s with v P ≠ none, f P := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rcases Option.eq_none_or_eq_some (v P) with h | ⟨k, h⟩
  · simp [h]
  · simp [h]

/-- The pointwise inequality behind Lemma 4.3: a point of a special fibre of `z` has `α ≥ 2`, or
lies in `Σ`, or is counted by one of the numbers `u_i`. -/
private theorem two_le_weight (hn : 2 ≤ n) (P : D.Pt) (hz : D.zv P ≠ none) :
    2 ≤ D.α P + (if P ∈ D.oddPts then 1 else 0) +
      (if P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 then 1 else 0) := by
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

/-- **Lemma 4.3 of the note (ramification)**: `∑ u_i ≥ (n - 3) dz + (4 - 4 g - |Σ|)`. -/
theorem ramification_z (hn : 2 ≤ n) :
    ((n : ℤ) - 3) * D.dz + 4 ≤ (∑ i : Option (Fin n), (D.uZ i : ℤ)) + D.oddPts.card + 4 * D.g := by
  obtain ⟨F, hF⟩ : ∃ F : Finset D.Pt, F = Finset.univ.filter fun P => D.zv P ≠ none := ⟨_, rfl⟩
  -- the special fibres of `z` have `(n + 1) dz` points, counted with multiplicity
  have hA : ∑ P ∈ F, D.α P = (n + 1) * D.dz := by
    rw [hF, ← sum_fibres Finset.univ D.zv D.α]
    simp only [D.deg_z, Finset.sum_const, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, smul_eq_mul]
  -- the numbers `u_i` count points of `F`
  have hU : ∑ i : Option (Fin n), D.uZ i =
      ∑ P ∈ F, (if P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 then 1 else 0) := by
    rw [hF, ← sum_fibres Finset.univ D.zv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [uZ, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hi : D.zv P = some i
    · simp [hi]
    · simp [hi]
  have hO : ∑ P ∈ F, (if P ∈ D.oddPts then 1 else 0) ≤ D.oddPts.card := by
    calc ∑ P ∈ F, (if P ∈ D.oddPts then 1 else 0)
        ≤ ∑ P : D.Pt, (if P ∈ D.oddPts then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = D.oddPts.card := by rw [← Finset.card_filter, Finset.filter_univ_mem]
  -- every point of `F` has weight at least two
  have hB : 2 * F.card ≤ ∑ P ∈ F, D.α P + D.oddPts.card + ∑ i : Option (Fin n), D.uZ i := by
    calc 2 * F.card = ∑ _P ∈ F, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ F, (D.α P + (if P ∈ D.oddPts then 1 else 0) +
            (if P ∉ D.oddPts ∧ D.wv P = D.zv P ∧ D.α P = 1 then 1 else 0)) :=
          Finset.sum_le_sum fun P hP =>
            D.two_le_weight hn P (by rw [hF] at hP; exact (Finset.mem_filter.mp hP).2)
      _ = ∑ P ∈ F, D.α P + ∑ P ∈ F, (if P ∈ D.oddPts then 1 else 0) +
            ∑ i : Option (Fin n), D.uZ i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hU]
      _ ≤ _ := by omega
  -- Riemann–Hurwitz
  have hC : (∑ P ∈ F, (D.α P : ℤ)) - F.card ≤ 2 * D.dz - 2 + 2 * D.g := by
    have h := D.rh_z
    rw [← hF] at h
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hA' : (∑ P ∈ F, (D.α P : ℤ)) = ((n : ℤ) + 1) * D.dz := by exact_mod_cast hA
  have hB' : 2 * (F.card : ℤ) ≤
      (∑ P ∈ F, (D.α P : ℤ)) + D.oddPts.card + ∑ i : Option (Fin n), (D.uZ i : ℤ) := by
    exact_mod_cast hB
  linarith

theorem ramification_w (hn : 2 ≤ n) :
    ((n : ℤ) - 3) * D.dw + 4 ≤ (∑ i : Option (Fin n), (D.uW i : ℤ)) + D.oddPts.card + 4 * D.g := by
  have h := D.swap.ramification_z hn
  simp only [swap_uZ, swap_oddPts] at h
  exact h

/-- First part of Lemma 4.4 of the note. -/
theorem uZ_le_mu (i : Option (Fin n)) : D.uZ i ≤ D.μ i := by
  refine le_trans (Finset.card_le_card ?_) (D.branches_le i)
  exact Finset.monotone_filter_right _ fun _ _ h => ⟨h.2.1, h.2.2.1⟩

theorem uW_le_mu (i : Option (Fin n)) : D.uW i ≤ D.μ i := by
  refine le_trans (Finset.card_le_card ?_) (D.branches_le i)
  exact Finset.monotone_filter_right _ fun _ _ h => ⟨h.2.1, h.2.2.1⟩

/-- The special fibres of `z` are pairwise disjoint: together they contain at most `#s` points of
a finite set `s`. -/
theorem sum_card_fibre_le (s : Finset D.Pt) :
    ∑ i : Option (Fin n), (s.filter fun P => D.zv P = some i).card ≤ s.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := D.zv) (s := s) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Fintype.sum_option] at h
  omega

/-- The inequality `u_i + μ_i ≤ #(Σ ∩ z⁻¹(a_i)) + μ_i ^ 2` for a coordinate `z` of degree two.
It contains two statements: if exactly one point of the fibre over `a_i` is counted by `u_i`, then
the other point of the fibre lies in `Σ` (the fibre has degree two, and by the parity lemma a point
outside `Σ` with `α = 1` is counted by `u_i`); and if `u_i ≥ 2`, then `μ_i ≥ 2`, whence
`u_i + μ_i ≤ 2 μ_i ≤ μ_i ^ 2`. -/
theorem uZ_add_mu_le (hn : 2 ≤ n) (hdz : D.dz = 2) (i : Option (Fin n)) :
    D.uZ i + D.μ i ≤ (D.oddPts.filter fun P => D.zv P = some i).card + D.μ i * D.μ i := by
  have hμ := D.uZ_le_mu i
  have hsq : D.μ i ≤ D.μ i * D.μ i := Nat.le_mul_self _
  rcases Nat.lt_or_ge (D.uZ i) 1 with h0 | h1
  · omega
  rcases Nat.lt_or_ge 1 (D.uZ i) with h2 | h2
  · -- `u_i ≥ 2`: then `μ_i ≥ 2`
    have : 2 * D.μ i ≤ D.μ i * D.μ i := Nat.mul_le_mul_right _ (by omega)
    omega
  · -- `u_i = 1`
    suffices hpos : 0 < (D.oddPts.filter fun P => D.zv P = some i).card by omega
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hu : (Finset.univ.filter fun P =>
        P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.α P = 1).card = 1 :=
      le_antisymm h2 h1
    obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp hu
    have hmem : P₀ ∈ Finset.univ.filter fun P =>
        P ∉ D.oddPts ∧ D.zv P = some i ∧ D.wv P = some i ∧ D.α P = 1 := by
      rw [hP₀]; exact Finset.mem_singleton_self _
    obtain ⟨-, -, hP₀z, -, hP₀α⟩ := Finset.mem_filter.mp hmem
    -- the rest of the fibre has degree one
    have hsum := D.deg_z i
    rw [hdz, ← Finset.add_sum_erase (Finset.univ.filter fun P => D.zv P = some i) D.α
      (a := P₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP₀z⟩), hP₀α] at hsum
    have hrest : ∑ P ∈ (Finset.univ.filter fun P => D.zv P = some i).erase P₀, D.α P = 1 := by
      omega
    obtain ⟨P', hP'mem, hP'ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hrest]; exact one_ne_zero)
    have hP'le : D.α P' ≤ 1 :=
      hrest ▸ Finset.single_le_sum (f := D.α) (fun _ _ => Nat.zero_le _) hP'mem
    have hP'α : D.α P' = 1 := by omega
    obtain ⟨hne, hP'fib⟩ := Finset.mem_erase.mp hP'mem
    have hP'z : D.zv P' = some i := (Finset.mem_filter.mp hP'fib).2
    have hP'odd : P' ∉ D.oddPts := fun hodd => by
      have : P' ∈ D.oddPts.filter fun P => D.zv P = some i :=
        Finset.mem_filter.mpr ⟨hodd, hP'z⟩
      rw [hemp] at this
      exact absurd this (Finset.notMem_empty _)
    have hP'w : D.wv P' = some i := by
      by_contra hw
      have := (D.parity_z hn P' hP'odd i hP'z).1 hw
      rw [hP'α] at this
      exact absurd this (by decide)
    have : P' ∈ ({P₀} : Finset D.Pt) := by
      rw [← hP₀]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'odd, hP'z, hP'w, hP'α⟩
    exact hne (Finset.mem_singleton.mp this)

end FibreData

/-- End of the proof of Proposition 4.5: the coordinate `z` does not have degree two.

Assume `dz = 2` (and `dw ≤ 2`).  Summing `uZ_add_mu_le` over the nine values `i` and using the
genus formula `∑ (μ_i ^ 2 - μ_i) ≤ 2 (dw - 1) - 2 g ≤ 2 - 2 g` gives `∑ u_i ≤ |Σ| + 2 - 2 g`.  With
Lemma 4.3, `14 ≤ ∑ u_i + |Σ| + 4 g`, this yields `6 ≤ |Σ| + g`, which contradicts `4 g + |Σ| ≤ 4`. -/
private theorem FibreData.dz_ne_two (D : FibreData 8) (h : 4 * D.g + D.oddPts.card ≤ 4)
    (hdw : D.dw ≤ 2) : D.dz ≠ 2 := by
  intro hdz
  have hram := D.ramification_z (by norm_num)
  have hsum : ∑ i, D.uZ i + ∑ i, D.μ i ≤ D.oddPts.card + ∑ i, D.μ i * D.μ i := by
    calc ∑ i, D.uZ i + ∑ i, D.μ i = ∑ i, (D.uZ i + D.μ i) := Finset.sum_add_distrib.symm
      _ ≤ ∑ i, ((D.oddPts.filter fun P => D.zv P = some i).card + D.μ i * D.μ i) :=
          Finset.sum_le_sum fun i _ => D.uZ_add_mu_le (by norm_num) hdz i
      _ = ∑ i, (D.oddPts.filter fun P => D.zv P = some i).card + ∑ i, D.μ i * D.μ i :=
          Finset.sum_add_distrib
      _ ≤ _ := Nat.add_le_add_right (D.sum_card_fibre_le D.oddPts) _
  have hsum' : (∑ i, (D.uZ i : ℤ)) + ∑ i, (D.μ i : ℤ) ≤
      D.oddPts.card + ∑ i, (D.μ i : ℤ) * D.μ i := by exact_mod_cast hsum
  have hgen : ∑ i, (D.μ i : ℤ) * D.μ i - ∑ i, (D.μ i : ℤ) ≤
      2 * ((D.dz : ℤ) - 1) * ((D.dw : ℤ) - 1) - 2 * D.g := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring)) D.genus_formula
  have hdz' : (D.dz : ℤ) = 2 := by exact_mod_cast hdz
  have hdw' : (D.dw : ℤ) ≤ 2 := by exact_mod_cast hdw
  have h' : 4 * (D.g : ℤ) + D.oddPts.card ≤ 4 := by exact_mod_cast h
  have hg0 : (0 : ℤ) ≤ D.g := Nat.cast_nonneg _
  rw [hdz'] at hgen hram
  push_cast at hram
  linarith

/-- **Proposition 4.5 of the note for eight anchors**: if `4 g + |Σ| ≤ 4`, then the curve has
bidegree `(1, 1)`. -/
theorem FibreData.bidegree_one (D : FibreData 8) (h : 4 * D.g + D.oddPts.card ≤ 4) :
    D.dz = 1 ∧ D.dw = 1 := by
  have hz := D.ramification_z (by norm_num)
  have hw := D.ramification_w (by norm_num)
  have h' : 4 * (D.g : ℤ) + D.oddPts.card ≤ 4 := by exact_mod_cast h
  have hUZ : ∑ i, (D.uZ i : ℤ) ≤ ∑ i, (D.μ i : ℤ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast D.uZ_le_mu i
  have hUW : ∑ i, (D.uW i : ℤ) ≤ ∑ i, (D.μ i : ℤ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast D.uW_le_mu i
  push_cast at hz hw
  -- the ramification bounds `5 dz ≤ ∑ μ_i` and `5 dw ≤ ∑ μ_i`
  have hz5 : 5 * D.dz ≤ ∑ i, D.μ i := by
    have : (5 : ℤ) * D.dz ≤ ∑ i, (D.μ i : ℤ) := by linarith
    exact_mod_cast this
  have hw5 : 5 * D.dw ≤ ∑ i, D.μ i := by
    have : (5 : ℤ) * D.dw ≤ ∑ i, (D.μ i : ℤ) := by linarith
    exact_mod_cast this
  -- the genus formula, over the reals
  have hgen : ∑ i, (D.μ i : ℝ) * ((D.μ i : ℝ) - 1) ≤
      2 * ((D.dz : ℝ) - 1) * ((D.dw : ℝ) - 1) - 2 * D.g := by
    have := D.genus_formula
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ D.g := Nat.cast_nonneg _
  have hdz1 : (1 : ℝ) ≤ D.dz := by exact_mod_cast D.dz_pos
  have hdw1 : (1 : ℝ) ≤ D.dw := by exact_mod_cast D.dw_pos
  -- Step 1: both degrees are at most two
  obtain ⟨e⟩ : Nonempty (Fin 9 ≃ Option (Fin 8)) := ⟨finSuccEquiv 8⟩
  have he1 : ∑ j, D.μ (e j) = ∑ i, D.μ i := Equiv.sum_comp e D.μ
  have he2 : ∑ j, (D.μ (e j) : ℝ) * ((D.μ (e j) : ℝ) - 1) =
      ∑ i, (D.μ i : ℝ) * ((D.μ i : ℝ) - 1) :=
    Equiv.sum_comp e fun i => (D.μ i : ℝ) * ((D.μ i : ℝ) - 1)
  have hle : D.dz ≤ 2 ∧ D.dw ≤ 2 := by
    rcases le_total D.dz D.dw with hzw | hwz
    · have hzw' : (D.dz : ℝ) ≤ D.dw := by exact_mod_cast hzw
      have hdw2 : D.dw ≤ 2 := by
        refine degree_le_two D.dw (fun j => D.μ (e j)) (by rw [he1]; exact hw5) ?_
        rw [he2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hzw') (sub_nonneg.mpr hdw1)]
      exact ⟨le_trans hzw hdw2, hdw2⟩
    · have hwz' : (D.dw : ℝ) ≤ D.dz := by exact_mod_cast hwz
      have hdz2 : D.dz ≤ 2 := by
        refine degree_le_two D.dz (fun j => D.μ (e j)) (by rw [he1]; exact hz5) ?_
        rw [he2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hwz') (sub_nonneg.mpr hdz1)]
      exact ⟨hdz2, le_trans hwz hdz2⟩
  -- Step 2: neither degree is two
  have hz2 : D.dz ≠ 2 := D.dz_ne_two h hle.2
  have hw2 : D.dw ≠ 2 := D.swap.dz_ne_two (by rw [D.swap_oddPts]; exact h) hle.1
  have := D.dz_pos
  have := D.dw_pos
  omega

/-- The value of a coordinate relative to the anchors selected by `e`: "not a branch value" and
the value `∞` are kept, the value `a_j` with `j = e k` becomes the `k`-th anchor, and a value `a_j`
with `j` outside the range of `e` is not a branch value any more. -/
private noncomputable def fibreRestrictVal {m n : ℕ} (e : Fin m ↪ Fin n) :
    Option (Option (Fin n)) → Option (Option (Fin m))
  | none => none
  | some none => some none
  | some (some j) => if h : ∃ k, e k = j then some (some h.choose) else none

/-- The characterisation of `fibreRestrictVal`. -/
private theorem fibreRestrictVal_eq_some_iff {m n : ℕ} (e : Fin m ↪ Fin n)
    (v : Option (Option (Fin n))) (i : Option (Fin m)) :
    fibreRestrictVal e v = some i ↔ v = some (i.map e) := by
  rcases v with _ | _ | j
  · simp [fibreRestrictVal]
  · cases i <;> simp [fibreRestrictVal]
  · by_cases h : ∃ k, e k = j
    · have hj : e h.choose = j := h.choose_spec
      cases i with
      | none => simp [fibreRestrictVal, h]
      | some k =>
        simp only [fibreRestrictVal, dif_pos h, Option.some.injEq, Option.map_some]
        exact ⟨fun hk => by rw [← hk, hj], fun hk => e.injective (by rw [hj, hk])⟩
    · cases i with
      | none => simp [fibreRestrictVal, h]
      | some k =>
        simp only [fibreRestrictVal, dif_neg h, reduceCtorEq, Option.map_some, Option.some.injEq,
          false_iff]
        exact fun hk => h ⟨k, hk.symm⟩

/-- A value that is a branch value relative to the selected anchors is a branch value. -/
private theorem fibreRestrictVal_ne_none {m n : ℕ} (e : Fin m ↪ Fin n)
    {v : Option (Option (Fin n))} (h : fibreRestrictVal e v ≠ none) : v ≠ none := by
  rintro rfl
  exact h rfl

/-- The terms of the genus formula are not negative. -/
private theorem fibreRestrict_mul_pred_nonneg (k : ℕ) : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (by exact_mod_cast h))

/-- **Restriction to a subset of the anchors.**  For an injective map `e : Fin m ↪ Fin n` the data
`D.restrict e` describe the same curve relative to the `m` anchors `a_{e k}`.  The set `Pt`, the
orders `α` and `β`, the degrees and the genus are those of `D`; the multiplicity at `i` is
`D.μ (i.map e)`; and `z` (respectively `w`) takes the branch value `i` of the restricted data at a
point if and only if it takes the branch value `i.map e` of `D` there, see
`FibreData.restrict_zv_eq_some_iff` and `FibreData.restrict_wv_eq_some_iff`.  In particular a
value `a_j` with `j` outside the range of `e` is not a branch value of the restricted data, and
the points over such a value remain in `Pt`: this is why `Pt` may contain points at which neither
coordinate takes a branch value. -/
noncomputable def FibreData.restrict {m n : ℕ} (D : FibreData n) (e : Fin m ↪ Fin n) :
    FibreData m where
  Pt := D.Pt
  zv := fun P => fibreRestrictVal e (D.zv P)
  wv := fun P => fibreRestrictVal e (D.wv P)
  α := D.α
  β := D.β
  dz := D.dz
  dw := D.dw
  g := D.g
  μ := fun i => D.μ (i.map e)
  α_pos := fun P h => D.α_pos P (fibreRestrictVal_ne_none e h)
  β_pos := fun P h => D.β_pos P (fibreRestrictVal_ne_none e h)
  deg_z := fun i => by
    rw [← D.deg_z (i.map e)]
    exact Finset.sum_congr
      (Finset.filter_congr fun P _ => fibreRestrictVal_eq_some_iff e (D.zv P) i) fun _ _ => rfl
  deg_w := fun i => by
    rw [← D.deg_w (i.map e)]
    exact Finset.sum_congr
      (Finset.filter_congr fun P _ => fibreRestrictVal_eq_some_iff e (D.wv P) i) fun _ _ => rfl
  rh_z := le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ h => fibreRestrictVal_ne_none e h)
      fun P hP _ => sub_nonneg.mpr (by exact_mod_cast D.α_pos P (Finset.mem_filter.mp hP).2))
    D.rh_z
  rh_w := le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ h => fibreRestrictVal_ne_none e h)
      fun P hP _ => sub_nonneg.mpr (by exact_mod_cast D.β_pos P (Finset.mem_filter.mp hP).2))
    D.rh_w
  branches_le := fun i => by
    refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun P _ => ?_))
      (D.branches_le (i.map e))
    rw [fibreRestrictVal_eq_some_iff, fibreRestrictVal_eq_some_iff]
  genus_formula :=
    calc ∑ i : Option (Fin m), (D.μ (i.map e) : ℤ) * ((D.μ (i.map e) : ℤ) - 1)
        = ∑ j ∈ Finset.univ.map e.optionMap, (D.μ j : ℤ) * ((D.μ j : ℤ) - 1) :=
          (Finset.sum_map Finset.univ e.optionMap fun j => (D.μ j : ℤ) * ((D.μ j : ℤ) - 1)).symm
      _ ≤ ∑ j : Option (Fin n), (D.μ j : ℤ) * ((D.μ j : ℤ) - 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => fibreRestrict_mul_pred_nonneg (D.μ j)
      _ ≤ 2 * ((D.dz : ℤ) - 1) * ((D.dw : ℤ) - 1) - 2 * D.g := D.genus_formula
  dz_pos := D.dz_pos
  dw_pos := D.dw_pos

/-- The defining property of the restriction: `z` takes the branch value `i` of the restricted
data at `P` if and only if it takes the branch value `i.map e` of `D` there.  Hence
`(D.restrict e).zv P` is `some none` if `D.zv P` is `some none`, it is `some (some k)` if `D.zv P`
is `some (some (e k))`, and it is `none` if `D.zv P` is `none` or `some (some j)` with `j` outside
the range of `e`. -/
theorem FibreData.restrict_zv_eq_some_iff {m n : ℕ} (D : FibreData n) (e : Fin m ↪ Fin n)
    (P : D.Pt) (i : Option (Fin m)) :
    (D.restrict e).zv P = some i ↔ D.zv P = some (i.map e) :=
  fibreRestrictVal_eq_some_iff e (D.zv P) i

/-- The same for the coordinate `w`. -/
theorem FibreData.restrict_wv_eq_some_iff {m n : ℕ} (D : FibreData n) (e : Fin m ↪ Fin n)
    (P : D.Pt) (i : Option (Fin m)) :
    (D.restrict e).wv P = some i ↔ D.wv P = some (i.map e) :=
  fibreRestrictVal_eq_some_iff e (D.wv P) i

/-- The order of `z - a_{e k}` does not change under restriction. -/
private theorem FibreData.restrict_ordZ {m n : ℕ} (D : FibreData n) (e : Fin m ↪ Fin n)
    (P : D.Pt) (k : Fin m) : (D.restrict e).ordZ P k = D.ordZ P (e k) := by
  unfold FibreData.ordZ
  rw [if_congr (D.restrict_zv_eq_some_iff e P (some k)) rfl
    (if_congr (D.restrict_zv_eq_some_iff e P none) rfl rfl)]
  rfl

/-- The order of `w - conj a_{e k}` does not change under restriction. -/
private theorem FibreData.restrict_ordW {m n : ℕ} (D : FibreData n) (e : Fin m ↪ Fin n)
    (P : D.Pt) (k : Fin m) : (D.restrict e).ordW P k = D.ordW P (e k) := by
  unfold FibreData.ordW
  rw [if_congr (D.restrict_wv_eq_some_iff e P (some k)) rfl
    (if_congr (D.restrict_wv_eq_some_iff e P none) rfl rfl)]
  rfl

/-- The set `Σ` of the restricted data is contained in the set `Σ` of `D`: the functions `f_k` of
the restricted data are the functions `f_{e k}` of `D`, with the same orders. -/
theorem FibreData.restrict_oddPts_subset {m n : ℕ} (D : FibreData n) (e : Fin m ↪ Fin n) :
    (D.restrict e).oddPts ⊆ D.oddPts := by
  intro P hP
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hP).2
  rw [D.restrict_ordZ e P k, D.restrict_ordW e P k] at hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ P, e k, hk⟩

/-- **Proposition 4.5 of the note for `n ≥ 8` anchors**: if `4 g + |Σ| ≤ 4`, then the curve has
bidegree `(1, 1)`.  This follows from the statement for eight anchors, `FibreData.bidegree_one`,
applied to the restriction of the data to the first eight anchors: the restriction has the same
degrees and the same genus, and its set `Σ` is contained in that of `D`. -/
theorem FibreData.bidegree_one_of_le {n : ℕ} (D : FibreData n) (hn : 8 ≤ n)
    (h : 4 * D.g + D.oddPts.card ≤ 4) : D.dz = 1 ∧ D.dw = 1 :=
  (D.restrict (Fin.castLEEmb hn)).bidegree_one
    (le_trans (Nat.add_le_add_left
      (Finset.card_le_card (D.restrict_oddPts_subset (Fin.castLEEmb hn))) _) h)

/-- **Non-vacuity.**  The data of the graph of the Schwarz reflection in a line through all eight
anchors: the nine points over `a_1, …, a_8, ∞`, at which `z` and `w` are both unramified. -/
def FibreData.lineExample : FibreData 8 where
  Pt := Option (Fin 8)
  zv := fun P => some P
  wv := fun P => some P
  α := fun _ => 1
  β := fun _ => 1
  dz := 1
  dw := 1
  g := 0
  μ := fun _ => 1
  α_pos := fun _ _ => le_refl 1
  β_pos := fun _ _ => le_refl 1
  deg_z := fun i => by simp [Finset.filter_eq']
  deg_w := fun i => by simp [Finset.filter_eq']
  rh_z := by simp
  rh_w := by simp
  branches_le := fun i => by simp [Finset.filter_eq']
  genus_formula := by simp
  dz_pos := le_refl 1
  dw_pos := le_refl 1

/-- In the example no order is odd. -/
theorem FibreData.lineExample_oddPts : FibreData.lineExample.oddPts = ∅ := by
  rw [FibreData.oddPts, Finset.filter_eq_empty_iff]
  rintro P - ⟨j, hj⟩
  have hsame : FibreData.lineExample.ordW P j = FibreData.lineExample.ordZ P j := rfl
  rw [hsame, ← Int.not_even_iff_odd] at hj
  exact hj ⟨_, rfl⟩

/-- The example satisfies the hypothesis of `FibreData.bidegree_one`. -/
theorem FibreData.lineExample_hyp :
    4 * FibreData.lineExample.g + FibreData.lineExample.oddPts.card ≤ 4 := by
  rw [FibreData.lineExample_oddPts]
  decide

/-- The conclusion of `FibreData.bidegree_one` for the example. -/
example : FibreData.lineExample.dz = 1 ∧ FibreData.lineExample.dw = 1 :=
  FibreData.lineExample.bidegree_one FibreData.lineExample_hyp

end CrossDist
