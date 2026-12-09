import PowerMaps.NotRelTwo
import PowerMaps.RelFive

/-!
# Main statements (target T4)

* `main`: for every odd `m ≥ 3`, `G m ∼₅ H m` and `¬ G m ∼₂ H m`
  (an infinite family separating the relations `∼₂` and `∼₅` of arXiv:2609.20516);
* `card_G`, `card_H`: both groups have order `32 m²`;
* `problem_6_1`: the instance `m = 3`, two groups of order 288 (the existence statement of the
  first open problem of Section 6 of arXiv:2609.20516v1);
* `not_isomorphic`: in particular `G m` and `H m` are not isomorphic.
-/

namespace PowerMaps

/-- `G m` has order `32 m²`. -/
theorem card_G (m : ℕ) [NeZero m] : Fintype.card (G m) = 32 * m ^ 2 := Grp.card_eq

/-- `H m` has order `32 m²`. -/
theorem card_H (m : ℕ) [NeZero m] : Fintype.card (H m) = 32 * m ^ 2 := Grp.card_eq

/-- `G m` has order `32 m²`, stated with `Nat.card` (no hypothesis on `m`). -/
theorem natCard_G (m : ℕ) : Nat.card (G m) = 32 * m ^ 2 := Grp.natCard_eq

/-- `H m` has order `32 m²`, stated with `Nat.card` (no hypothesis on `m`). -/
theorem natCard_H (m : ℕ) : Nat.card (H m) = 32 * m ^ 2 := Grp.natCard_eq

/-- **The infinite family.**  For every odd `m ≥ 3`, the groups `G m` and `H m` (of order
`32 m²`) are related by `∼₅` (for every `t : ℤ` the digraphs of the power maps `g ↦ g ^ t` are
isomorphic) but not by `∼₂` (no single bijection is compatible with all power maps). -/
theorem main (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) : Rel₅ (G m) (H m) ∧ ¬ Rel₂ (G m) (H m) :=
  ⟨rel₅ hm, not_rel₂ hm h3⟩

/-- Isomorphic groups are related by `∼₂`. -/
theorem rel₂_of_mulEquiv {K L : Type*} [Group K] [Group L] (φ : K ≃* L) : Rel₂ K L :=
  ⟨φ.toEquiv, fun g t => map_zpow φ g t⟩

/-- In particular `G m` and `H m` are not isomorphic (`m ≥ 3` odd). -/
theorem not_isomorphic (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) : IsEmpty (G m ≃* H m) :=
  ⟨fun φ => not_rel₂ hm h3 (rel₂_of_mulEquiv φ)⟩

/-- **T4.**  There are two finite groups of order 288 that are related by `∼₅` and not by `∼₂`
(namely `G 3` and `H 3`).  This is the existence statement of the first open problem of Section 6
(Problem 6.1) of arXiv:2609.20516v1, "Prove or disprove: there exist finite groups `G`, `H` such
that `G ∼₅ H` but `G ≁₂ H`", with `∼₂` and `∼₅` rendered as `Rel₂` and `Rel₅` of
`PowerMaps.Defs`. -/
theorem problem_6_1 : ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
    Fintype.card G = 288 ∧ Fintype.card H = 288 ∧ Rel₅ G H ∧ ¬ Rel₂ G H :=
  ⟨PowerMaps.G 3, PowerMaps.H 3, inferInstance, inferInstance, inferInstance, inferInstance,
    by rw [Grp.card_eq]; norm_num, by rw [Grp.card_eq]; norm_num, rel₅ (by decide),
    not_rel₂ (by decide) le_rfl⟩

end PowerMaps
