import SpernerPowers.PowerSystem

/-!
# An all-power bijection of abstract power systems comes from the graphs
-/

namespace SpernerPowers.PowerSystem

open Finset

variable {m : ℕ} {p : Fin m → ℕ} {V W : Fin m → Type}
  {Γ : SimpleGraph (Σ i, V i)} {Δ : SimpleGraph (Σ i, W i)}

/-- The element with the single coordinate `c` on the part `i`. -/
def single (Γ : SimpleGraph (Σ i, V i)) (i : Fin m) (c : V i × {r : ZMod (p i) // r ≠ 0}) :
    PowerSystem p Γ :=
  ⟨Function.update (fun _ => none) i (some c), by
    intro j l hjl a ha b hb
    exfalso
    by_cases hj : j = i
    · have hl : l ≠ i := fun h => hjl (hj.trans h.symm)
      rw [Function.update_of_ne hl] at hb; simp at hb
    · rw [Function.update_of_ne hj] at ha; simp at ha⟩

theorem single_self (i : Fin m) (c : V i × {r : ZMod (p i) // r ≠ 0}) :
    (single Γ i c).1 i = some c := by
  change Function.update (β := fun i => Option (V i × {r : ZMod (p i) // r ≠ 0})) (fun _ => none) i (some c) i = _
  exact Function.update_self _ _ _

theorem single_of_ne {i j : Fin m} (h : j ≠ i) (c : V i × {r : ZMod (p i) // r ≠ 0}) :
    (single Γ i c).1 j = none := by
  change Function.update (β := fun i => Option (V i × {r : ZMod (p i) // r ≠ 0})) (fun _ => none) i (some c) j = _
  exact Function.update_of_ne h _ _

theorem powCoord_none {q : ℕ} {X : Type} {t : ℤ} (h : (t : ZMod q) = 0)
    (a : X × {r : ZMod q // r ≠ 0}) : powCoord t a = none := by
  unfold powCoord; rw [h]; simp

theorem powCoord_some {q : ℕ} {X : Type} {t : ℤ} {a : X × {r : ZMod q // r ≠ 0}}
    {r : {r : ZMod q // r ≠ 0}} (h : (t : ZMod q) * a.2.1 = r.1) : powCoord t a = some (a.1, r) := by
  unfold powCoord
  have h0 : (t : ZMod q) * a.2.1 ≠ 0 := by rw [h]; exact r.2
  rw [dite_eq_left h0]
  exact congrArg some (Prod.ext rfl (Subtype.ext h))

/-- Exponents that keep one coordinate and delete the others. -/
theorem exists_projection (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ e : Fin m → ℤ, (∀ i, (e i : ZMod (p i)) = 1) ∧ ∀ i j, j ≠ i → (e i : ZMod (p j)) = 0 := by
  classical
  have hN : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne_zero
  have hs := isSplitting_pow hN (u := fun i => ∏ j ∈ Finset.univ.erase i, p j) hp
    (fun r hr hd => by
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hd
      exact ⟨i, (Nat.prime_dvd_prime_iff_eq hr (hp i)).1 hi⟩)
    (fun i h => by
      obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff (hp i).prime _).1 h
      exact Finset.ne_of_mem_erase hj (hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).1 hd)).symm)
    fun i l hl => Finset.dvd_prod_of_mem p (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  have hd : ∀ i, p i ∣ ∏ i, p i := fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  generalize (fun i => (∏ j ∈ Finset.univ.erase i, p j) ^ ((∏ i, p i) * (∏ i, p i).totient)) = e at hs
  have h0 : ∀ i j, j ≠ i → p j ∣ e i := fun i j hj =>
    hs.dvd i (p j) (hp j) (hd j) fun h => hj (hinj h)
  refine ⟨fun i => (e i : ℤ), fun i => ?_, fun i j hj => ?_⟩
  · have h1 := hs.sum.of_dvd (hd i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : p i ∣ ∑ j ∈ Finset.univ.erase i, e j :=
      Finset.dvd_sum fun j hj => h0 j i (Finset.ne_of_mem_erase hj).symm
    have h3 := ((Nat.modEq_zero_iff_dvd.2 h2).add_left (e i)).symm.trans h1
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
    push_cast at this ⊢; simpa using this
  · rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 (h0 i j hj)

theorem pow_projection {e : Fin m → ℤ} (h1 : ∀ i, (e i : ZMod (p i)) = 1)
    (h0 : ∀ i j, j ≠ i → (e i : ZMod (p j)) = 0) (i : Fin m) (x : PowerSystem p Γ) :
    (pow (e i) x).1 i = x.1 i ∧ ∀ j, j ≠ i → (pow (e i) x).1 j = none := by
  constructor
  · rw [pow_val]
    cases x.1 i with
    | none => rfl
    | some c =>
      change powCoord (e i) c = some c
      rw [powCoord_some (r := c.2) (by rw [h1, one_mul])]
  · intro j hj
    rw [pow_val]
    cases x.1 j with
    | none => rfl
    | some c => exact powCoord_none (h0 i j hj) c

theorem pow_single (i : Fin m) (c : V i × {r : ZMod (p i) // r ≠ 0}) {t : ℤ}
    {r : {r : ZMod (p i) // r ≠ 0}} (h : (t : ZMod (p i)) * c.2.1 = r.1) :
    pow t (single Γ i c) = single Γ i (c.1, r) := by
  apply PowerSystem.ext; intro j
  by_cases hj : j = i
  · subst hj
    rw [pow_val, single_self, single_self]; exact powCoord_some h
  · rw [pow_val, single_of_ne hj, single_of_ne hj]; rfl

/-- Two vertices on different parts are adjacent iff they occur in a common element. -/
theorem adj_iff_exists {e : Fin m → ℤ} (h1 : ∀ i, (e i : ZMod (p i)) = 1)
    (h0 : ∀ i j, j ≠ i → (e i : ZMod (p j)) = 0) {i j : Fin m} (hij : i ≠ j)
    (c : V i × {r : ZMod (p i) // r ≠ 0}) (d : V j × {r : ZMod (p j) // r ≠ 0}) :
    Γ.Adj ⟨i, c.1⟩ ⟨j, d.1⟩ ↔
      ∃ x : PowerSystem p Γ, pow (e i) x = single Γ i c ∧ pow (e j) x = single Γ j d := by
  constructor
  · intro hadj
    let y : ∀ l, Option (V l × {r : ZMod (p l) // r ≠ 0}) :=
      Function.update (Function.update (fun _ => none) i (some c)) j (some d)
    have yj : y j = some d := Function.update_self _ _ _
    have yi : y i = some c := by
      change Function.update _ j _ i = _
      rw [Function.update_of_ne hij, Function.update_self]
    have yl : ∀ l, l ≠ i → l ≠ j → y l = none := fun l hi hj => by
      change Function.update _ j _ l = _
      rw [Function.update_of_ne hj, Function.update_of_ne hi]
    have hy : ∀ k l, k ≠ l → ∀ a ∈ y k, ∀ b ∈ y l, Γ.Adj ⟨k, a.1⟩ ⟨l, b.1⟩ := by
      intro k l hkl a ha b hb
      by_cases hki : k = i
      · subst hki
        by_cases hlj : l = j
        · subst hlj
          rw [yi, Option.mem_some_iff] at ha; rw [yj, Option.mem_some_iff] at hb
          subst ha; subst hb; exact hadj
        · rw [yl l (Ne.symm hkl) hlj] at hb; simp at hb
      · by_cases hkj : k = j
        · subst hkj
          by_cases hli : l = i
          · subst hli
            rw [yj, Option.mem_some_iff] at ha; rw [yi, Option.mem_some_iff] at hb
            subst ha; subst hb; exact hadj.symm
          · rw [yl l hli (Ne.symm hkl)] at hb; simp at hb
        · rw [yl k hki hkj] at ha; simp at ha
    have single_eq : ∀ (k : Fin m) (a : V k × {r : ZMod (p k) // r ≠ 0}), y k = some a →
        pow (e k) (⟨y, hy⟩ : PowerSystem p Γ) = single Γ k a := by
      intro k a ha
      obtain ⟨h2, h3⟩ := pow_projection h1 h0 k (⟨y, hy⟩ : PowerSystem p Γ)
      apply PowerSystem.ext; intro l
      by_cases hl : l = k
      · subst hl; rw [h2, single_self]; exact ha
      · rw [h3 l hl, single_of_ne hl]
    exact ⟨⟨y, hy⟩, single_eq i c yi, single_eq j d yj⟩
  · rintro ⟨x, hx, hy⟩
    have a1 := (pow_projection h1 h0 i x).1
    have a2 := (pow_projection h1 h0 j x).1
    rw [hx, single_self] at a1
    rw [hy, single_self] at a2
    exact x.2 i j hij c a1.symm d a2.symm

/-- **Rigidity.** A bijection that respects all powers induces bijections of the parts that
preserve adjacency. -/
theorem exists_graph_iso (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (h : AllPowerEquiv p Γ Δ) :
    ∃ ψ : ∀ i, V i → W i, (∀ i, Function.Surjective (ψ i)) ∧ (∀ i, Function.Injective (ψ i)) ∧
      ∀ i j, i ≠ j → ∀ u v, Γ.Adj ⟨i, u⟩ ⟨j, v⟩ ↔ Δ.Adj ⟨i, ψ i u⟩ ⟨j, ψ j v⟩ := by
  obtain ⟨f, hf⟩ := h
  have hfact : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  obtain ⟨e, h1, h0⟩ := exists_projection hp hinj
  have hf' : ∀ (t : ℤ) y, f.symm (pow t y) = pow t (f.symm y) := fun t y => by
    apply f.injective; rw [hf, f.apply_symm_apply, f.apply_symm_apply]
  -- images of elements with one coordinate
  have key : ∀ {V W : Fin m → Type} {Γ : SimpleGraph (Σ i, V i)} {Δ : SimpleGraph (Σ i, W i)}
      (g : PowerSystem p Γ ≃ PowerSystem p Δ), (∀ (t : ℤ) x, g (pow t x) = pow t (g x)) →
      ∀ i c, ∃ d, g (single Γ i c) = single Δ i d := by
    intro V W Γ Δ g hg i c
    have hfix : pow (e i) (single Γ i c) = single Γ i c :=
      pow_single i c (r := c.2) (by rw [h1, one_mul])
    have h2 := pow_projection h1 h0 i (g (single Γ i c))
    rw [← hg, hfix] at h2
    cases hd : (g (single Γ i c)).1 i with
    | some d =>
      refine ⟨d, PowerSystem.ext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [hd, single_self]
      · rw [h2.2 j hj, single_of_ne hj]
    | none =>
      exfalso
      -- the image would be fixed by the zeroth power
      have h3 : pow 0 (g (single Γ i c)) = g (single Γ i c) := by
        apply PowerSystem.ext; intro j
        have : (g (single Γ i c)).1 j = none := by
          by_cases hj : j = i
          · subst hj; exact hd
          · exact h2.2 j hj
        rw [pow_val, this]; rfl
      rw [← hg] at h3
      have h4 := congrArg (fun x => x.1 i) (g.injective h3)
      change (pow 0 (single Γ i c)).1 i = (single Γ i c).1 i at h4
      rw [pow_val, single_self] at h4
      have h5 : powCoord 0 c = none := powCoord_none (by simp) c
      change powCoord 0 c = some c at h4
      rw [h5] at h4; exact absurd h4 (by simp)
  let one : ∀ i, {r : ZMod (p i) // r ≠ 0} := fun i => ⟨1, one_ne_zero⟩
  choose d hd using fun i (v : V i) => key f hf i (v, one i)
  have singleInj : ∀ {W : Fin m → Type} {Δ : SimpleGraph (Σ i, W i)} (i : Fin m)
      (a b : W i × {r : ZMod (p i) // r ≠ 0}), single Δ i a = single Δ i b → a = b := by
    intro W Δ i a b hab
    have := congrArg (fun x => x.1 i) hab
    change (single Δ i a).1 i = (single Δ i b).1 i at this
    rw [single_self, single_self] at this
    exact Option.some.inj this
  -- any two non-zero residues are related by a power
  have trans : ∀ i (r r' : {r : ZMod (p i) // r ≠ 0}), ∃ t : ℤ, (t : ZMod (p i)) * r.1 = r'.1 := by
    intro i r r'
    refine ⟨((r'.1 * r.1⁻¹).val : ℤ), ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ r.2, mul_one]
  refine ⟨fun i v => (d i v).1, fun i w => ?_, fun i u v huv => ?_, fun i j hij u v => ?_⟩
  · obtain ⟨c, hc⟩ := key f.symm hf' i (w, one i)
    refine ⟨c.1, ?_⟩
    obtain ⟨t, ht⟩ := trans i (one i) c.2
    have h2 : pow t (single Γ i (c.1, one i)) = single Γ i c := pow_single i _ ht
    have h3 : f (single Γ i c) = single Δ i (w, one i) := by rw [← hc, f.apply_symm_apply]
    rw [← h2, hf, hd] at h3
    obtain ⟨r, hr⟩ : ∃ r : {r : ZMod (p i) // r ≠ 0}, (t : ZMod (p i)) * (d i c.1).2.1 = r.1 := by
      refine ⟨⟨_, mul_ne_zero ?_ (d i c.1).2.2⟩, rfl⟩
      intro h4; rw [h4, zero_mul] at ht; exact c.2.2 ht.symm
    rw [pow_single i _ hr] at h3
    exact congrArg Prod.fst (singleInj i _ _ h3)
  · obtain ⟨t, ht⟩ := trans i (d i u).2 (d i v).2
    have h2 := pow_single (Γ := Δ) i (d i u) ht
    have huv : (d i u).1 = (d i v).1 := huv
    rw [huv, ← hd, ← hd, ← hf] at h2
    have h3 := congrArg (fun x => x.1 i) (f.injective h2)
    change (pow t (single Γ i (u, one i))).1 i = (single Γ i (v, one i)).1 i at h3
    rw [pow_val, single_self, single_self] at h3
    have h4 : (v, one i) ∈ powCoord t (u, one i) := h3
    exact (powCoord_fst h4).symm
  · rw [adj_iff_exists h1 h0 hij (u, one i) (v, one j), adj_iff_exists h1 h0 hij (d i u) (d j v),
      ← hd, ← hd]
    constructor
    · rintro ⟨x, a, b⟩; exact ⟨f x, by rw [← hf, a], by rw [← hf, b]⟩
    · rintro ⟨x, a, b⟩
      exact ⟨f.symm x, by rw [← hf', a, f.symm_apply_apply], by rw [← hf', b, f.symm_apply_apply]⟩

end SpernerPowers.PowerSystem
