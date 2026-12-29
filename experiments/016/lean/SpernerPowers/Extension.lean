import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extending partial bijections that respect all powers

A `p`-primary system is a set on which the multiplicative monoid `ℕ` acts, such that
`s • x = t • x` iff `s ≡ t` modulo the order of `x`, and all orders are powers of `p`.
The elements of `p`-power order of a finite group are the example that is used.
-/

namespace SpernerPowers

/-- A primary system for `p`: an order function with the properties of `orderOf` on the elements
of `p`-power order of a group. -/
structure IsPrimarySystem (p : ℕ) (X : Type*) [MulAction ℕ X] (ord : X → ℕ) : Prop where
  smul_eq_iff : ∀ (x : X) (s t : ℕ), s • x = t • x ↔ s ≡ t [MOD ord x]
  ord_pow : ∀ x : X, ∃ n : ℕ, ord x = p ^ n

namespace IsPrimarySystem

variable {p : ℕ} {X : Type*} [MulAction ℕ X] {ord : X → ℕ}

/-- Raising to a power prime to `p` can be undone by another such power. -/
theorem exists_inv (h : IsPrimarySystem p X ord) (hp : p.Prime) {u : ℕ} (hu : u.Coprime p)
    (x : X) : ∃ v : ℕ, v.Coprime p ∧ v * u ≡ 1 [MOD ord x] := by
  obtain ⟨n, hn⟩ := h.ord_pow x
  have hc : u.Coprime (p ^ n) := Nat.Coprime.pow_right _ hu
  have hpos : 0 < (p ^ n).totient := Nat.totient_pos.2 (pow_pos hp.pos _)
  refine ⟨u ^ ((p ^ n).totient - 1), hu.pow_left _, ?_⟩
  rw [← pow_succ, Nat.sub_add_cancel hpos, hn]
  exact Nat.ModEq.pow_totient hc

theorem inv_smul (h : IsPrimarySystem p X ord) {x : X} {u v : ℕ} (hv : v * u ≡ 1 [MOD ord x]) :
    v • u • x = x := by
  rw [← mul_smul]
  exact ((h.smul_eq_iff x _ 1).2 hv).trans (one_smul _ _)

/-- A multiple of `p` lowers the order of every element that is not a root. -/
theorem ord_smul_lt (h : IsPrimarySystem p X ord) (hp : p.Prime) (w : ℕ) {x : X}
    (hx : ord x ≠ 1) : ord ((p * w) • x) < ord x := by
  obtain ⟨n, hn⟩ := h.ord_pow x
  cases n with
  | zero => exact absurd (by simpa using hn) hx
  | succ n =>
    have h1 : p ^ n • (p * w) • x = 0 • (p * w) • x := by
      rw [← mul_smul, ← mul_smul]
      refine (h.smul_eq_iff x _ _).2 ?_
      rw [hn, zero_mul]
      exact (Nat.modEq_zero_iff_dvd).2 ⟨w, by ring⟩
    have h2 := (Nat.modEq_zero_iff_dvd).1 ((h.smul_eq_iff _ _ _).1 h1)
    calc ord ((p * w) • x) ≤ p ^ n := Nat.le_of_dvd (pow_pos hp.pos _) h2
      _ < p ^ (n + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)
      _ = ord x := hn.symm

end IsPrimarySystem

/-- A partial map on `S` that respects all powers, is injective and satisfies `R`. -/
structure IsPartial {X Y : Type*} [MulAction ℕ X] [MulAction ℕ Y] (R : X → Y → Prop)
    (S : Finset X) (φ : X → Y) : Prop where
  closed : ∀ x ∈ S, ∀ t : ℕ, t • x ∈ S
  map_smul : ∀ x ∈ S, ∀ t : ℕ, φ (t • x) = t • φ x
  inj : Set.InjOn φ S
  rel : ∀ x ∈ S, R x (φ x)

/-- **Extension principle.** If every partial map can be extended by one element whose image under
`q • ·` is already in the domain, then there is a total one. Here `p` divides `q` exactly once. -/
theorem exists_total {p w : ℕ} (hp : p.Prime) (hw : w.Coprime p)
    {X Y : Type*} [Fintype X] [MulAction ℕ X] [MulAction ℕ Y]
    {ordX : X → ℕ} {ordY : Y → ℕ}
    (hX : IsPrimarySystem p X ordX) (hY : IsPrimarySystem p Y ordY)
    (R : X → Y → Prop)
    (R_ord : ∀ x y, R x y → ordY y = ordX x)
    (R_unit : ∀ x y (u : ℕ), u.Coprime p → R x y → R (u • x) (u • y))
    (base : ∃ φ : X → Y, (∀ x, ordX x = 1 → R x (φ x)) ∧ Set.InjOn φ {x | ordX x = 1})
    (ext : ∀ (S : Finset X) (φ : X → Y), IsPartial R S φ → ∀ z ∉ S, (p * w) • z ∈ S →
      ∃ y, R z y ∧ (p * w) • y = φ ((p * w) • z) ∧ ∀ s ∈ S, φ s ≠ y) :
    ∃ φ : X → Y, Function.Injective φ ∧ (∀ (t : ℕ) x, φ (t • x) = t • φ x) ∧ ∀ x, R x (φ x) := by
  classical
  -- one step of the extension
  have step : ∀ (S : Finset X) (φ : X → Y), IsPartial R S φ → (∀ x, ordX x = 1 → x ∈ S) →
      S ≠ Finset.univ → ∃ (S' : Finset X) (φ' : X → Y), IsPartial R S' φ' ∧
        (∀ x, ordX x = 1 → x ∈ S') ∧ S.card < S'.card := by
    intro S φ hφ hroot hS
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun h => hS (Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x))
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ ordX hne
    have hzS : z ∉ S := (Finset.mem_sdiff.1 hz).2
    have hz1 : ordX z ≠ 1 := fun h => hzS (hroot z h)
    have hqz : (p * w) • z ∈ S := by
      by_contra hcon
      have := hmin _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hcon⟩)
      exact absurd (hX.ord_smul_lt hp w hz1) (not_lt.2 this)
    obtain ⟨y, hzy, hqy, hyS⟩ := ext S φ hφ z hzS hqz
    have hord := R_ord z y hzy
    -- multiples of `p` lead into `S`
    have hmul : ∀ t : ℕ, p ∣ t → t • z ∈ S ∧ φ (t • z) = t • y := by
      rintro t ⟨r, rfl⟩
      obtain ⟨v, -, hv⟩ := hX.exists_inv hp hw z
      have e1 : r * v * (p * w) ≡ p * r [MOD ordX z] := by
        have := (Nat.ModEq.refl (p * r)).mul hv
        calc r * v * (p * w) = p * r * (v * w) := by ring
          _ ≡ p * r * 1 [MOD ordX z] := this
          _ = p * r := mul_one _
      have e2 : (p * r) • z = (r * v) • (p * w) • z := by
        rw [← mul_smul]; exact ((hX.smul_eq_iff z _ _).2 e1).symm
      have e3 : (p * r) • y = (r * v) • (p * w) • y := by
        rw [← mul_smul]; exact ((hY.smul_eq_iff y _ _).2 (hord ▸ e1)).symm
      refine ⟨e2 ▸ hφ.closed _ hqz _, ?_⟩
      rw [e2, hφ.map_smul _ hqz, e3, hqy]
    have hunit : ∀ u : ℕ, u.Coprime p → u • z ∉ S := by
      intro u hu hcon
      obtain ⟨v, -, hv⟩ := hX.exists_inv hp hu z
      exact hzS (hX.inv_smul hv ▸ hφ.closed _ hcon v)
    have hunit' : ∀ u : ℕ, u.Coprime p → ∀ s ∈ S, φ s ≠ u • y := by
      intro u hu s hs hcon
      obtain ⟨v, -, hv⟩ := hX.exists_inv hp hu z
      refine hyS _ (hφ.closed s hs v) ?_
      rw [hφ.map_smul s hs, hcon, hY.inv_smul (hord ▸ hv)]
    have heq : ∀ s t : ℕ, s • z = t • z ↔ s • y = t • y := by
      intro s t
      rw [hX.smul_eq_iff, hY.smul_eq_iff, hord]
    have hcop : ∀ t : ℕ, ¬ p ∣ t → t.Coprime p := fun t ht =>
      ((Nat.Prime.coprime_iff_not_dvd hp).2 ht).symm
    let S' : Finset X := Finset.univ.filter fun x => x ∈ S ∨ ∃ u : ℕ, x = u • z
    let φ' : X → Y := fun x => if h : ∃ u : ℕ, x = u • z then h.choose • y else φ x
    have φ'z : ∀ u : ℕ, φ' (u • z) = u • y := by
      intro u
      have h : ∃ v : ℕ, u • z = v • z := ⟨u, rfl⟩
      have : φ' (u • z) = h.choose • y := dite_eq_left h
      rw [this]
      exact ((heq _ _).1 h.choose_spec).symm
    have φ'S : ∀ x ∈ S, φ' x = φ x := by
      intro x hx
      by_cases h : ∃ u : ℕ, x = u • z
      · obtain ⟨u, rfl⟩ := h
        rw [φ'z]
        by_cases hpu : p ∣ u
        · exact (hmul u hpu).2.symm
        · exact absurd hx (hunit u (hcop u hpu))
      · exact dite_eq_right h
    have memS' : ∀ x, x ∈ S' ↔ x ∈ S ∨ ∃ u : ℕ, x = u • z := by
      intro x; simp [S']
    refine ⟨S', φ', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx t
      rcases (memS' x).1 hx with h | ⟨u, rfl⟩
      · exact (memS' _).2 (Or.inl (hφ.closed x h t))
      · exact (memS' _).2 (Or.inr ⟨t * u, (mul_smul _ _ _).symm⟩)
    · intro x hx t
      rcases (memS' x).1 hx with h | ⟨u, rfl⟩
      · rw [φ'S _ (hφ.closed x h t), φ'S x h, hφ.map_smul x h]
      · rw [← mul_smul, φ'z, φ'z, mul_smul]
    · have key : ∀ a ∈ S, ∀ u : ℕ, φ' a = φ' (u • z) → a = u • z := by
        intro a ha u h
        by_cases hpu : p ∣ u
        · obtain ⟨h1, h2⟩ := hmul u hpu
          rw [φ'S a ha, φ'S _ h1] at h
          exact hφ.inj ha h1 h
        · rw [φ'S a ha, φ'z] at h
          exact absurd h (hunit' u (hcop u hpu) a ha)
      intro a ha b hb h
      rcases (memS' a).1 ha with ha' | ⟨u, rfl⟩ <;> rcases (memS' b).1 hb with hb' | ⟨v, rfl⟩
      · rw [φ'S a ha', φ'S b hb'] at h; exact hφ.inj ha' hb' h
      · exact key a ha' v h
      · exact (key b hb' u h.symm).symm
      · rw [φ'z, φ'z] at h; exact (heq u v).2 h
    · intro x hx
      rcases (memS' x).1 hx with h | ⟨u, rfl⟩
      · rw [φ'S x h]; exact hφ.rel x h
      · by_cases hpu : p ∣ u
        · rw [φ'S _ (hmul u hpu).1]; exact hφ.rel _ (hmul u hpu).1
        · rw [φ'z]; exact R_unit z y u (hcop u hpu) hzy
    · intro x hx; exact (memS' x).2 (Or.inl (hroot x hx))
    · refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨z, ?_, hzS⟩)
      · intro x hx; exact (memS' x).2 (Or.inl hx)
      · exact (memS' z).2 (Or.inr ⟨1, (one_smul _ _).symm⟩)
  -- iterate
  obtain ⟨φ₀, hR₀, hinj₀⟩ := base
  have fixX : ∀ x, ordX x = 1 → ∀ t : ℕ, t • x = x := by
    intro x hx t
    have := (hX.smul_eq_iff x t 1).2 (by rw [hx]; exact Nat.modEq_one)
    rwa [one_smul] at this
  have fixY : ∀ y, ordY y = 1 → ∀ t : ℕ, t • y = y := by
    intro y hy t
    have := (hY.smul_eq_iff y t 1).2 (by rw [hy]; exact Nat.modEq_one)
    rwa [one_smul] at this
  have iter : ∀ n : ℕ, ∃ (S : Finset X) (φ : X → Y), IsPartial R S φ ∧
      (∀ x, ordX x = 1 → x ∈ S) ∧ (S = Finset.univ ∨ n ≤ S.card) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Finset.univ.filter fun x => ordX x = 1, φ₀, ⟨?_, ?_, ?_, ?_⟩, ?_, Or.inr (Nat.zero_le _)⟩
      · intro x hx t
        rw [fixX x (by simpa using hx)]; exact hx
      · intro x hx t
        have hx' : ordX x = 1 := by simpa using hx
        rw [fixX x hx', fixY _ ((R_ord _ _ (hR₀ x hx')).trans hx')]
      · intro a ha b hb h
        exact hinj₀ (by simpa using ha) (by simpa using hb) h
      · intro x hx; exact hR₀ x (by simpa using hx)
      · intro x hx; simpa using hx
    | succ n ih =>
      obtain ⟨S, φ, h1, h2, h3⟩ := ih
      by_cases hS : S = Finset.univ
      · exact ⟨S, φ, h1, h2, Or.inl hS⟩
      · obtain ⟨S', φ', h1', h2', h3'⟩ := step S φ h1 h2 hS
        rcases h3 with h3 | h3
        · exact absurd h3 hS
        · exact ⟨S', φ', h1', h2', Or.inr (by omega)⟩
  obtain ⟨S, φ, h1, -, h3⟩ := iter (Fintype.card X + 1)
  have hS : S = Finset.univ := by
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd (Finset.card_le_univ S) (by omega)
  subst hS
  exact ⟨φ, fun a b h => h1.inj (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) h,
    fun t x => h1.map_smul x (Finset.mem_univ x) t, fun x => h1.rel x (Finset.mem_univ x)⟩

end SpernerPowers
