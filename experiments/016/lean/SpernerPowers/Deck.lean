import SpernerPowers.Rigidity

/-!
# Theorem 4(b): the parity deck
-/

namespace SpernerPowers.PowerSystem

open Finset

/-- The pairs `i < j` of parts. -/
abbrev Pair (m : ℕ) : Type := {e : Fin m × Fin m // e.1 < e.2}

/-- The number of ones of a bit vector, modulo two. -/
def parity {m : ℕ} (s : Pair m → Bool) : ZMod 2 := ∑ e, if s e then 1 else 0

/-- The vertices on each part: a bit vector of the given parity, a half, and a label. -/
abbrev DeckVertex (m : ℕ) (c : ZMod 2) : Type := {s : Pair m → Bool // parity s = c} × Bool × Fin 4

/-- The two bipartite graphs on `4 + 4` vertices: an `8`-cycle for `false`, two `4`-cycles for
`true`. -/
def gadget (bit : Bool) (x y : Fin 4) : Prop :=
  y = x ∨ y = if bit then ![1, 0, 3, 2] x else x + 1

instance (bit : Bool) (x y : Fin 4) : Decidable (gadget bit x y) := by unfold gadget; infer_instance

/-- Adjacency in the deck. -/
def deckAdj {m : ℕ} {c : ZMod 2} (u v : Σ _ : Fin m, DeckVertex m c) : Prop :=
  u.2.1 = v.2.1 ∧ u.2.2.1 ≠ v.2.2.1 ∧
    ((∃ h : u.1 < v.1, gadget (u.2.1.1 ⟨(u.1, v.1), h⟩) u.2.2.2 v.2.2.2) ∨
      ∃ h : v.1 < u.1, gadget (u.2.1.1 ⟨(v.1, u.1), h⟩) v.2.2.2 u.2.2.2)

/-- The disjoint union of the graphs `C(s)` over all bit vectors `s` of parity `c`. -/
def deck (m : ℕ) (c : ZMod 2) : SimpleGraph (Σ _ : Fin m, DeckVertex m c) where
  Adj := deckAdj
  symm := ⟨by
    rintro ⟨i, s, a, x⟩ ⟨j, s', a', y⟩ ⟨h1, h2, h3⟩
    have h1 : s = s' := h1
    subst h1
    exact ⟨rfl, Ne.symm h2, Or.symm h3⟩⟩
  loopless := ⟨fun u h => h.2.1 rfl⟩

theorem deck_partite {m : ℕ} {c : ZMod 2} {u v : Σ _ : Fin m, DeckVertex m c}
    (h : (deck m c).Adj u v) : u.1 ≠ v.1 := by
  rcases h.2.2 with ⟨h, -⟩ | ⟨h, -⟩
  exacts [h.ne, h.ne']

theorem deck_cliqueFree (m : ℕ) (c : ZMod 2) : (deck m c).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  have h1 := huv.2.1; have h2 := huw.2.1; have h3 := hvw.2.1
  revert h1 h2 h3
  cases u.2.2.1 <;> cases v.2.2.1 <;> cases w.2.2.1 <;> simp

theorem deck_adj_lt {m : ℕ} {c : ZMod 2} {i j : Fin m} (hij : i < j) (u v : DeckVertex m c) :
    (deck m c).Adj ⟨i, u⟩ ⟨j, v⟩ ↔
      u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ gadget (u.1.1 ⟨(i, j), hij⟩) u.2.2 v.2.2 := by
  constructor
  · rintro ⟨h1, h2, ⟨_, h⟩ | ⟨h, _⟩⟩
    · exact ⟨h1, h2, h⟩
    · exact absurd h (not_lt.2 hij.le)
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inl ⟨hij, h3⟩⟩

/-- Flipping one bit. -/
def flipBit {m : ℕ} (e : Pair m) (s : Pair m → Bool) : Pair m → Bool := Function.update s e (!s e)

theorem flipBit_flipBit {m : ℕ} (e : Pair m) (s : Pair m → Bool) : flipBit e (flipBit e s) = s := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [flipBit]
  · simp [flipBit, Function.update_of_ne h]

theorem parity_flipBit {m : ℕ} (e : Pair m) (s : Pair m → Bool) : parity (flipBit e s) = parity s + 1 := by
  classical
  unfold parity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have h1 : ∑ x ∈ Finset.univ.erase e, (if flipBit e s x then (1 : ZMod 2) else 0) =
      ∑ x ∈ Finset.univ.erase e, if s x then 1 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [flipBit, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h1, flipBit, Function.update_self]
  cases s e
  · simp [add_comm]
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    linear_combination -this

/-- Flipping the bit `e` maps even vectors to odd vectors. -/
def flipEquiv {m : ℕ} (e : Pair m) :
    {s : Pair m → Bool // parity s = 0} ≃ {s : Pair m → Bool // parity s = 1} where
  toFun s := ⟨flipBit e s.1, by rw [parity_flipBit, s.2, zero_add]⟩
  invFun s := ⟨flipBit e s.1, by rw [parity_flipBit, s.2]; decide⟩
  left_inv s := Subtype.ext (flipBit_flipBit e s.1)
  right_inv s := Subtype.ext (flipBit_flipBit e s.1)

theorem exists_label_right : ∀ (bit : Bool) (x : Fin 4), ∃ π : Equiv.Perm (Fin 4),
    ∀ y, gadget bit x y ↔ gadget (!bit) x (π y) := by decide

theorem exists_label_left : ∀ (bit : Bool) (x : Fin 4), ∃ π : Equiv.Perm (Fin 4),
    ∀ y, gadget bit y x ↔ gadget (!bit) (π y) x := by decide

variable {m : ℕ}

/-- The fibre data for a pair of parts. -/
theorem exists_fibreData {a b : Fin m} (hab : a ≠ b) :
    ∃ (φ : Fin m → (DeckVertex m 0 ≃ DeckVertex m 1))
      (η : DeckVertex m 0 → (DeckVertex m 0 ≃ DeckVertex m 1)),
      FibreData (deck m 0) (deck m 1) φ a b η := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Pair m, (e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = b ∧ e.1.2 = a) := by
    rcases lt_or_gt_of_ne hab with h | h
    exacts [⟨⟨(a, b), h⟩, Or.inl ⟨rfl, rfl⟩⟩, ⟨⟨(b, a), h⟩, Or.inr ⟨rfl, rfl⟩⟩]
  let φ₀ : DeckVertex m 0 ≃ DeckVertex m 1 := (flipEquiv e).prodCongr (Equiv.refl _)
  have hflip : ∀ s : {s : Pair m → Bool // parity s = 0}, (flipEquiv e s).1 e = !s.1 e := fun s =>
    Function.update_self _ _ _
  have hflip' : ∀ (s : {s : Pair m → Bool // parity s = 0}) e', e' ≠ e → (flipEquiv e s).1 e' = s.1 e' :=
    fun s e' h => Function.update_of_ne h _ _
  have hother : ∀ i j (hij : i < j), ¬(i = a ∧ j = b) → ¬(i = b ∧ j = a) → ∀ u v : DeckVertex m 0,
      (deck m 0).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ (deck m 1).Adj ⟨i, φ₀ u⟩ ⟨j, φ₀ v⟩ := by
    intro i j hij h1 h2 u v
    have hne : (⟨(i, j), hij⟩ : Pair m) ≠ e := by
      rintro rfl
      rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
      exacts [h1 ⟨h3, h4⟩, h2 ⟨h3, h4⟩]
    rw [deck_adj_lt hij, deck_adj_lt hij]
    change _ ↔ flipEquiv e u.1 = flipEquiv e v.1 ∧ u.2.1 ≠ v.2.1 ∧
      gadget ((flipEquiv e u.1).1 ⟨(i, j), hij⟩) u.2.2 v.2.2
    rw [(flipEquiv e).injective.eq_iff, hflip' _ _ hne]
  choose πr hπr using exists_label_right
  choose πl hπl using exists_label_left
  let π : DeckVertex m 0 → Equiv.Perm (Fin 4) := fun u =>
    if a < b then πr (u.1.1 e) u.2.2 else πl (u.1.1 e) u.2.2
  refine ⟨fun _ => φ₀, fun u => (flipEquiv e).prodCongr ((Equiv.refl Bool).prodCongr (π u)), hab,
    fun i j hij h1 h2 u v => ?_, fun u v => ?_⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hother i j h h1 h2 u v
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (deck m 1)]
      exact hother j i h (fun e => h2 ⟨e.2, e.1⟩) (fun e => h1 ⟨e.2, e.1⟩) v u
  · rcases lt_or_gt_of_ne hab with h | h
    · have hee : e = ⟨(a, b), h⟩ := by
        apply Subtype.ext
        rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Prod.ext h3 h4
        · exact absurd e.2 (by rw [h3, h4]; exact not_lt.2 h.le)
      rw [deck_adj_lt h, deck_adj_lt h, ← hee]
      change _ ↔ flipEquiv e u.1 = flipEquiv e v.1 ∧ u.2.1 ≠ v.2.1 ∧
        gadget ((flipEquiv e u.1).1 e) u.2.2 (π u v.2.2)
      have : π u = πr (u.1.1 e) u.2.2 := ite_eq_left h
      rw [(flipEquiv e).injective.eq_iff, hflip, this, ← hπr]
    · have hee : e = ⟨(b, a), h⟩ := by
        apply Subtype.ext
        rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact absurd e.2 (by rw [h3, h4]; exact not_lt.2 h.le)
        · exact Prod.ext h3 h4
      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (deck m 1), deck_adj_lt h, deck_adj_lt h, ← hee]
      change _ ↔ flipEquiv e v.1 = flipEquiv e u.1 ∧ v.2.1 ≠ u.2.1 ∧
        gadget ((flipEquiv e v.1).1 e) (π u v.2.2) u.2.2
      have : π u = πl (u.1.1 e) u.2.2 := ite_eq_right (not_lt.2 h.le)
      rw [(flipEquiv e).injective.eq_iff, hflip, this]
      constructor
      · rintro ⟨h5, h6, h7⟩; exact ⟨h5, h6, by rw [h5] at h7 ⊢; exact (hπl _ _ _).1 h7⟩
      · rintro ⟨h5, h6, h7⟩; exact ⟨h5, h6, by rw [h5] at h7 ⊢; exact (hπl _ _ _).2 h7⟩

/-- In the gadget with two `4`-cycles every vertex has a partner with the same neighbours; in the
`8`-cycle no vertex has. -/
theorem gadget_true_right : ∀ y : Fin 4, ∃ y' ≠ y, ∀ x, gadget true x y ↔ gadget true x y' := by decide
theorem gadget_true_left : ∀ x : Fin 4, ∃ x' ≠ x, ∀ y, gadget true x y ↔ gadget true x' y := by decide
theorem gadget_false_right : ∀ y y' : Fin 4, y' ≠ y → ∃ x, gadget false x y ∧ ¬ gadget false x y' := by
  decide
theorem gadget_false_left : ∀ x x' : Fin 4, x' ≠ x → ∃ y, gadget false x y ∧ ¬ gadget false x' y := by
  decide
theorem gadget_self (bit : Bool) (x : Fin 4) : gadget bit x x := Or.inl rfl

/-- `u` has a different vertex on its part with the same neighbours on the part `j`. -/
def HasTwin {c : ZMod 2} (i j : Fin m) (u : DeckVertex m c) : Prop :=
  ∃ u', u' ≠ u ∧ ∀ v, (deck m c).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ (deck m c).Adj ⟨i, u'⟩ ⟨j, v⟩

theorem hasTwin_iff_lt {c : ZMod 2} {i j : Fin m} (hij : i < j) (u : DeckVertex m c) :
    HasTwin i j u ↔ u.1.1 ⟨(i, j), hij⟩ = true := by
  constructor
  · rintro ⟨u', hne, h⟩
    by_contra hbit
    have hbit : u.1.1 ⟨(i, j), hij⟩ = false := by simpa using hbit
    have h1 := (h (u.1, !u.2.1, u.2.2)).1 ((deck_adj_lt hij _ _).2 ⟨rfl, by simp, gadget_self _ _⟩)
    obtain ⟨h2, h3, -⟩ := (deck_adj_lt hij _ _).1 h1
    have h2 : u'.1 = u.1 := h2
    have h3' : u'.2.1 = u.2.1 := by
      have h3 : u'.2.1 ≠ !u.2.1 := h3
      revert h3; cases u'.2.1 <;> cases u.2.1 <;> simp
    have h4 : u'.2.2 ≠ u.2.2 := fun h4 => hne (Prod.ext h2 (Prod.ext h3' h4))
    obtain ⟨y, h5, h6⟩ := gadget_false_left _ _ h4
    have h7 := (h (u.1, !u.2.1, y)).1 ((deck_adj_lt hij _ _).2 ⟨rfl, by simp, by rw [hbit]; exact h5⟩)
    have h8 := ((deck_adj_lt hij _ _).1 h7).2.2
    rw [h2, hbit] at h8
    exact h6 h8
  · intro hbit
    obtain ⟨x', hx, h⟩ := gadget_true_left u.2.2
    refine ⟨(u.1, u.2.1, x'), fun h' => hx (congrArg (fun z => z.2.2) h'), fun v => ?_⟩
    rw [deck_adj_lt hij, deck_adj_lt hij, hbit]
    exact and_congr_right fun _ => and_congr_right fun _ => h _

theorem hasTwin_iff_gt {c : ZMod 2} {i j : Fin m} (hij : j < i) (u : DeckVertex m c) :
    HasTwin i j u ↔ u.1.1 ⟨(j, i), hij⟩ = true := by
  have hadj : ∀ (u v : DeckVertex m c), (deck m c).Adj ⟨i, u⟩ ⟨j, v⟩ ↔
      v.1 = u.1 ∧ v.2.1 ≠ u.2.1 ∧ gadget (v.1.1 ⟨(j, i), hij⟩) v.2.2 u.2.2 := fun u v => by
    rw [SimpleGraph.adj_comm, deck_adj_lt hij]
  constructor
  · rintro ⟨u', hne, h⟩
    by_contra hbit
    have hbit : u.1.1 ⟨(j, i), hij⟩ = false := by simpa using hbit
    have h1 := (h (u.1, !u.2.1, u.2.2)).1 ((hadj _ _).2 ⟨rfl, by simp, gadget_self _ _⟩)
    obtain ⟨h2, h3, -⟩ := (hadj _ _).1 h1
    have h2 : u'.1 = u.1 := h2.symm
    have h3' : u'.2.1 = u.2.1 := by
      have h3 : (!u.2.1) ≠ u'.2.1 := h3
      revert h3; cases u'.2.1 <;> cases u.2.1 <;> simp
    have h4 : u'.2.2 ≠ u.2.2 := fun h4 => hne (Prod.ext h2 (Prod.ext h3' h4))
    obtain ⟨y, h5, h6⟩ := gadget_false_right _ _ h4
    have h7 := (h (u.1, !u.2.1, y)).1 ((hadj _ _).2 ⟨rfl, by simp, by
      change gadget (u.1.1 _) y u.2.2; rw [hbit]; exact h5⟩)
    have h8 : gadget (u.1.1 ⟨(j, i), hij⟩) y u'.2.2 := ((hadj _ _).1 h7).2.2
    rw [hbit] at h8
    exact h6 h8
  · intro hbit
    obtain ⟨x', hx, h⟩ := gadget_true_right u.2.2
    refine ⟨(u.1, u.2.1, x'), fun h' => hx (congrArg (fun z => z.2.2) h'), fun v => ?_⟩
    rw [hadj, hadj]
    refine and_congr_right fun h1 => and_congr_right fun _ => ?_
    change gadget (v.1.1 _) v.2.2 u.2.2 ↔ gadget (v.1.1 _) v.2.2 x'
    rw [h1, hbit]; exact h _

theorem deck_not_allPowerEquiv {p : Fin m → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hm : 2 ≤ m) :
    ¬ AllPowerEquiv p (V := fun _ => DeckVertex m 0) (W := fun _ => DeckVertex m 1) (deck m 0) (deck m 1) := by
  intro h
  obtain ⟨ψ, hsurj, hψinj, hadj⟩ := exists_graph_iso hp hinj h
  let z : {s : Pair m → Bool // parity s = 0} := ⟨fun _ => false, by simp [parity]⟩
  have twin : ∀ i j, i ≠ j → ∀ u, HasTwin i j (ψ i u) → HasTwin i j u := by
    rintro i j hij u ⟨w, hw, h1⟩
    obtain ⟨u', rfl⟩ := hsurj i w
    refine ⟨u', fun h => hw (by rw [h]), fun v => ?_⟩
    rw [hadj i j hij, hadj i j hij]; exact h1 _
  -- bits of the image component
  have bits : ∀ i j (hij : i < j) (a : Bool), (ψ i (z, a, 0)).1.1 ⟨(i, j), hij⟩ = false ∧
      (ψ j (z, a, 0)).1.1 ⟨(i, j), hij⟩ = false := by
    intro i j hij a
    constructor
    · by_contra hb
      have h1 := twin i j hij.ne _ ((hasTwin_iff_lt hij _).2 (by simpa using hb))
      have h2 := (hasTwin_iff_lt hij _).1 h1
      exact absurd h2 (by simp [z])
    · by_contra hb
      have h1 := twin j i hij.ne' _ ((hasTwin_iff_gt hij _).2 (by simpa using hb))
      have h2 := (hasTwin_iff_gt hij _).1 h1
      exact absurd h2 (by simp [z])
  have comp : ∀ i j, i ≠ j → ∀ a : Bool, (ψ i (z, a, 0)).1 = (ψ j (z, !a, 0)).1 := by
    intro i j hij a
    have h1 : (deck m 0).Adj ⟨i, (z, a, 0)⟩ ⟨j, (z, !a, 0)⟩ := by
      refine ⟨rfl, by simp, ?_⟩
      rcases lt_or_gt_of_ne hij with h | h
      exacts [Or.inl ⟨h, gadget_self _ _⟩, Or.inr ⟨h, gadget_self _ _⟩]
    exact ((hadj i j hij _ _).1 h1).1
  let i₀ : Fin m := ⟨0, by omega⟩
  let s := (ψ i₀ (z, true, 0)).1
  have hs : ∀ e, s.1 e = false := by
    rintro ⟨⟨i, j⟩, hij⟩
    by_cases hi : i = i₀
    · subst hi; exact (bits _ j hij true).1
    · have h1 : s = (ψ i (z, false, 0)).1 := comp i₀ i (Ne.symm hi) true
      rw [h1]; exact (bits i j hij false).1
  have h2 : parity s.1 = 1 := s.2
  have h3 : parity s.1 = 0 := by simp [parity, hs]
  rw [h3] at h2; exact absurd h2 (by decide)

/-- **Theorem 4(b).** If the number `m ≥ 2` of primes exceeds the middle binomial coefficient of `k`,
there are finite triangle-free `m`-partite graphs whose power systems have a common witness for every
implication monoid, hence for every `k` integers, but none for all integers. -/
theorem exists_separating_systems {k : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hm : k.choose (k / 2) < m) (hm2 : 2 ≤ m) :
    ∃ (V W : Fin m → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Finite (W i))
      (Γ : SimpleGraph (Σ i, V i)) (Δ : SimpleGraph (Σ i, W i)),
      (∀ u v, Γ.Adj u v → u.1 ≠ v.1) ∧ (∀ u v, Δ.Adj u v → u.1 ≠ v.1) ∧
      Γ.CliqueFree 3 ∧ Δ.CliqueFree 3 ∧
      (∀ a b, a ≠ b → ∃ f : PowerSystem p Γ ≃ PowerSystem p Δ,
        ∀ t ∈ ImplicationMonoid (p a) (p b), ∀ x, f (pow t x) = pow t (f x)) ∧
      KWisePowerEquiv k p Γ Δ ∧ ¬ AllPowerEquiv p Γ Δ := by
  have hw : ∀ a b : Fin m, a ≠ b →
      ∃ f : PowerSystem p (V := fun _ => DeckVertex m 0) (deck m 0) ≃
        PowerSystem p (V := fun _ => DeckVertex m 1) (deck m 1),
        ∀ t ∈ ImplicationMonoid (p a) (p b), ∀ x, f (pow t x) = pow t (f x) := by
    intro a b hab
    obtain ⟨φ, η, h⟩ := exists_fibreData hab
    exact exists_witness hp h (deck_cliqueFree m 0) (deck_cliqueFree m 1)
  refine ⟨fun _ => DeckVertex m 0, fun _ => DeckVertex m 1, fun _ => inferInstance,
    fun _ => inferInstance, deck m 0, deck m 1, fun _ _ => deck_partite, fun _ _ => deck_partite,
    deck_cliqueFree m 0, deck_cliqueFree m 1, hw, fun S => ?_, deck_not_allPowerEquiv hp hinj hm2⟩
  obtain ⟨a, b, hab, h⟩ := sperner_implication_covering p hm S
  obtain ⟨f, hf⟩ := hw a b hab
  exact ⟨f, fun j => hf _ (h j)⟩

end SpernerPowers.PowerSystem
