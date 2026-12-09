import PowerMaps.Defs
import PowerMaps.Family

/-!
# `G m` and `H m` are not `∼₂`-equivalent (target T2)

For odd `m ≥ 3` the property `Psi m` of `PowerMaps.Defs` (invariant under `∼₂` for odd `m`,
`Psi.of_rel₂`) holds in `G m` (`psi_G`) and fails in `H m` (`not_psi_H`).  Hence
`not_rel₂ : Odd m → 3 ≤ m → ¬ Rel₂ (G m) (H m)`.

The facts about the two groups of order 32 that enter are closed statements proved by
`decide +kernel` (kernel evaluation of a Boolean; see `PowerMaps.Q32`).
-/

namespace PowerMaps

open Q32 Grp

variable {v : Variant} {m : ℕ}

/-- Powers of an element with trivial `A`-part. -/
theorem Grp.pow_mk_zero (q : Q32 v) (n : ℕ) : (⟨0, 0, q⟩ : Grp v m) ^ n = ⟨0, 0, q ^ n⟩ := by
  rw [pow_eq]
  refine Grp.ext ?_ ?_ ?_ <;> simp

/-! ### `Ψ` holds in `G m` -/

/-- `(k2 τ)² = c²` in `Q_G`. -/
theorem qG_u_sq : (⟨0, 0, 1, 1⟩ : Q32 Variant.G) ^ 2 = ⟨2, 0, 0, 0⟩ := by decide +kernel

/-- `c²` in `Q_G` is the element `(2, 0, 0, 0)`. -/
theorem qG_c_sq : (⟨1, 0, 0, 0⟩ : Q32 Variant.G) ^ 2 = ⟨2, 0, 0, 0⟩ := by decide +kernel

theorem qG_c2_ne : (⟨2, 0, 0, 0⟩ : Q32 Variant.G) ≠ 1 := by decide +kernel

/-- `τ² = 1` in `Q_G`. -/
theorem qG_tau_sq : (⟨0, 0, 0, 1⟩ : Q32 Variant.G) ^ 2 = 1 := by decide +kernel

theorem qG_tau_ne : (⟨0, 0, 0, 1⟩ : Q32 Variant.G) ≠ 1 := by decide +kernel

/-- `Ψ` holds in `G m` for odd `m ≥ 3`, with
`u = (0,0; k2 τ)`, `a = (1,0; 1)`, `j = (0,0; τ)`, `b = (0,1; 1)`, `v = (0,0; c)`. -/
theorem psi_G (hm : Odd m) (h3 : 3 ≤ m) : Psi m (G m) := by
  have : Fact (1 < m) := ⟨by omega⟩
  refine ⟨⟨0, 0, ⟨0, 0, 1, 1⟩⟩, ⟨1, 0, 1⟩, ⟨0, 0, ⟨0, 0, 0, 1⟩⟩, ⟨0, 1, 1⟩, ⟨0, 0, ⟨1, 0, 0, 0⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- u ^ 4 = 1
    rw [pow_mk_zero, Q32.pow_four]
    rfl
  · -- u ^ 2 ≠ 1
    rw [pow_mk_zero, qG_u_sq]
    exact fun h => qG_c2_ne (congrArg Grp.q h)
  · -- a ≠ 1
    intro h
    have h' : (1 : ZMod m) = 0 := congrArg Grp.x1 h
    exact one_ne_zero h'
  · -- a ^ m = 1
    exact pow_eq_one_of_q_eq_one rfl
  · -- u and a commute
    rw [commute_iff_of_q_eq_one rfl]
    exact ⟨rfl, act_zero _⟩
  · -- j ≠ 1
    exact fun h => qG_tau_ne (congrArg Grp.q h)
  · -- j ^ 2 = 1
    rw [pow_mk_zero, qG_tau_sq]
    rfl
  · -- j and a commute
    rw [commute_iff_of_q_eq_one rfl]
    exact ⟨rfl, act_zero _⟩
  · -- b ^ m = 1
    exact pow_eq_one_of_q_eq_one rfl
  · -- j and b do not commute
    rw [commute_iff_of_q_eq_one rfl]
    rintro ⟨-, h2⟩
    have h2' : -(1 : ZMod m) = 1 := h2
    exact one_ne_zero (eq_zero_of_neg_eq_self hm h2')
  · -- v ^ 2 = u ^ 2
    rw [pow_mk_zero, pow_mk_zero, qG_c_sq, qG_u_sq]
  · -- no nontrivial d with d ^ m = 1 commutes with v
    intro d hd hc
    have hq : d.q = 1 := q_eq_one_of_pow_eq_one hm hd
    rw [commute_iff_of_q_eq_one hq] at hc
    obtain ⟨h1, h2⟩ := hc
    have h1' : -d.x1 = d.x1 := h1
    have h2' : -d.x2 = d.x2 := h2
    exact Grp.ext (eq_zero_of_neg_eq_self hm h1') (eq_zero_of_neg_eq_self hm h2') hq

/-! ### `Ψ` fails in `H m` -/

/-- In `Q_H`, an element acting by `(-1, -1)` on `A` has square `c²`. -/
theorem qH_sq_of_neg :
    ∀ q : Q32 Variant.H, neg₁ q = true → neg₂ q = true → q ^ 2 = ⟨2, 0, 0, 0⟩ := by
  decide +kernel

/-- In `Q_H`, an element with square `c²` acts by `-1` on the first coordinate of `A`. -/
theorem qH_neg₁_of_sq : ∀ q : Q32 Variant.H, q ^ 2 = ⟨2, 0, 0, 0⟩ → neg₁ q = true := by
  decide +kernel

/-- In `Q_H`, an element acting by `(-1, +1)` on `A` is not an involution. -/
theorem qH_sq_ne_one : ∀ q : Q32 Variant.H, neg₁ q = true → neg₂ q = false → q ^ 2 ≠ 1 := by
  decide +kernel

/-- `Ψ` fails in `H m` for odd `m ≥ 3`. -/
theorem not_psi_H (hm : Odd m) (h3 : 3 ≤ m) : ¬ Psi m (H m) := by
  have : Fact (1 < m) := ⟨by omega⟩
  rintro ⟨u, a, j, b, v, -, -, ha1, ham, hua, -, hj2, hja, hbm, hjb, hvu, hv⟩
  have hqa : a.q = 1 := q_eq_one_of_pow_eq_one hm ham
  have hqb : b.q = 1 := q_eq_one_of_pow_eq_one hm hbm
  -- the `Q`-part of `v` acts by `(-1, -1)`
  have hv1 : neg₁ v.q = true := by
    by_contra hneg
    have hneg' : neg₁ v.q = false := by simpa using hneg
    have hd : (⟨1, 0, 1⟩ : H m) = 1 := by
      apply hv
      · exact pow_eq_one_of_q_eq_one rfl
      · rw [commute_iff_of_q_eq_one rfl, hneg']
        exact ⟨rfl, act_zero _⟩
    have h' : (1 : ZMod m) = 0 := congrArg Grp.x1 hd
    exact one_ne_zero h'
  have hv2 : neg₂ v.q = true := by
    by_contra hneg
    have hneg' : neg₂ v.q = false := by simpa using hneg
    have hd : (⟨0, 1, 1⟩ : H m) = 1 := by
      apply hv
      · exact pow_eq_one_of_q_eq_one rfl
      · rw [commute_iff_of_q_eq_one rfl, hneg']
        exact ⟨act_zero _, rfl⟩
    have h' : (1 : ZMod m) = 0 := congrArg Grp.x2 hd
    exact one_ne_zero h'
  -- hence `v² = (0; c²)`, so the `Q`-part of `u` has square `c²` and inverts the first coordinate
  have hvq : v.q ^ 2 = ⟨2, 0, 0, 0⟩ := qH_sq_of_neg v.q hv1 hv2
  have huq : u.q ^ 2 = ⟨2, 0, 0, 0⟩ := by rw [← pow_q, ← hvu, pow_q, hvq]
  have hu1 : neg₁ u.q = true := qH_neg₁_of_sq u.q huq
  -- `a = (0, α₂; 1)` with `α₂ ≠ 0`
  rw [commute_iff_of_q_eq_one hqa] at hua hja
  have ha_x1 : a.x1 = 0 := by
    have h := hua.1
    rw [hu1, act_true] at h
    exact eq_zero_of_neg_eq_self hm h
  have ha_x2 : a.x2 ≠ 0 := fun h => ha1 (Grp.ext ha_x1 h hqa)
  -- the `Q`-part of `j` acts by `(-1, +1)`
  have hj2' : neg₂ j.q = false := by
    rcases (act_eq_self_iff hm _ _).mp hja.2 with h | h
    · exact h
    · exact absurd h ha_x2
  have hj1' : neg₁ j.q = true := by
    by_contra hneg
    have hneg' : neg₁ j.q = false := by simpa using hneg
    apply hjb
    rw [commute_iff_of_q_eq_one hqb, hneg', hj2']
    exact ⟨rfl, rfl⟩
  -- but then `j` is not an involution
  have hjq : j.q ^ 2 = 1 := by
    rw [← pow_q, hj2]
    rfl
  exact qH_sq_ne_one j.q hj1' hj2' hjq

/-- **T2.**  For odd `m ≥ 3` the groups `G m` and `H m` are not related by `∼₂`: there is no
bijection `φ : G m → H m` with `φ (g ^ t) = φ g ^ t` for all `g` and all `t : ℤ`. -/
theorem not_rel₂ (hm : Odd m) (h3 : 3 ≤ m) : ¬ Rel₂ (G m) (H m) :=
  fun h => not_psi_H hm h3 (Psi.of_rel₂ hm h (psi_G hm h3))

end PowerMaps
