import SpernerPowers.Extension
import Mathlib.Logic.Equiv.Basic

/-!
# From one power map to all power maps on a primary system

If a bijection between two `p`-primary systems respects the single map `x ↦ (p * w) • x`, with `w`
prime to `p`, and preserves colours that are constant under powers prime to `p`, then there is a
bijection that respects all powers and preserves the colours.
-/

namespace SpernerPowers

theorem modulus_unique {a b : ℕ} (h : ∀ s t : ℕ, s ≡ t [MOD a] ↔ s ≡ t [MOD b]) : a = b := by
  apply Nat.dvd_antisymm
  · exact (Nat.modEq_zero_iff_dvd).1 ((h b 0).2 ((Nat.modEq_zero_iff_dvd).2 dvd_rfl))
  · exact (Nat.modEq_zero_iff_dvd).1 ((h a 0).1 ((Nat.modEq_zero_iff_dvd).2 dvd_rfl))

namespace IsPrimarySystem

variable {p : ℕ} {X : Type*} [MulAction ℕ X] {ord : X → ℕ}

theorem ord_unit_smul (h : IsPrimarySystem p X ord) {u : ℕ} (hu : u.Coprime p) (x : X) :
    ord (u • x) = ord x := by
  apply modulus_unique
  intro s t
  obtain ⟨n, hn⟩ := h.ord_pow x
  rw [← h.smul_eq_iff, ← mul_smul, ← mul_smul, h.smul_eq_iff]
  constructor
  · intro h1
    refine Nat.ModEq.cancel_right_of_coprime ?_ h1
    rw [hn]; exact (Nat.Coprime.pow_right n hu).symm
  · intro h1; exact h1.mul_right u

theorem unit_smul_injective (h : IsPrimarySystem p X ord) (hp : p.Prime) {u : ℕ}
    (hu : u.Coprime p) : Function.Injective fun x : X => u • x := by
  intro a b hab
  have hab : u • a = u • b := hab
  obtain ⟨v, -, hv⟩ := h.exists_inv hp hu a
  have ho : ord a = ord b := by rw [← h.ord_unit_smul hu a, hab, h.ord_unit_smul hu b]
  rw [← h.inv_smul hv, hab, h.inv_smul (ho ▸ hv)]

end IsPrimarySystem

theorem exists_recolour {p w : ℕ} (hp : p.Prime) (hw : w.Coprime p)
    {X Y C : Type*} [Fintype X] [Fintype Y] [MulAction ℕ X] [MulAction ℕ Y]
    {ordX : X → ℕ} {ordY : Y → ℕ}
    (hX : IsPrimarySystem p X ordX) (hY : IsPrimarySystem p Y ordY)
    (h : X ≃ Y) (hq : ∀ x, h ((p * w) • x) = (p * w) • h x) (hord : ∀ x, ordY (h x) = ordX x)
    (cX : X → C) (cY : Y → C) (hc : ∀ x, cY (h x) = cX x)
    (hcX : ∀ (u : ℕ) x, u.Coprime p → cX (u • x) = cX x)
    (hcY : ∀ (u : ℕ) y, u.Coprime p → cY (u • y) = cY y) :
    ∃ g : X ≃ Y, (∀ (t : ℕ) x, g (t • x) = t • g x) ∧ ∀ x, cY (g x) = cX x := by
  classical
  -- colour preserving automorphisms of the single map
  let Aut : (X ≃ X) → Prop := fun σ =>
    (∀ x, σ ((p * w) • x) = (p * w) • σ x) ∧ (∀ x, cX (σ x) = cX x) ∧ ∀ x, ordX (σ x) = ordX x
  have aut_symm : ∀ σ, Aut σ → Aut σ.symm := by
    rintro σ ⟨h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · apply σ.injective; rw [h1, σ.apply_symm_apply, σ.apply_symm_apply]
    · rw [← h2 (σ.symm x), σ.apply_symm_apply]
    · rw [← h3 (σ.symm x), σ.apply_symm_apply]
  have aut_trans : ∀ σ τ, Aut σ → Aut τ → Aut (σ.trans τ) := by
    rintro σ τ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    exact ⟨fun x => by simp [h1, k1], fun x => by simp [h2, k2], fun x => by simp [h3, k3]⟩
  let R : X → Y → Prop := fun x y => ∃ σ : X ≃ X, Aut σ ∧ h (σ x) = y
  have R_unit : ∀ x y (u : ℕ), u.Coprime p → R x y → R (u • x) (u • y) := by
    rintro x y u hu ⟨σ, hσ, rfl⟩
    let a : X ≃ X := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hX.unit_smul_injective hp hu))
    let b : Y ≃ Y := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hY.unit_smul_injective hp hu))
    have ha : ∀ x, a x = u • x := fun _ => rfl
    have hb : ∀ y, b y = u • y := fun _ => rfl
    have ha' : Aut a := ⟨fun x => by rw [ha, ha, ← mul_smul, ← mul_smul, mul_comm],
      fun x => hcX u x hu, fun x => hX.ord_unit_smul hu x⟩
    have hb' : Aut ((h.trans b).trans h.symm) := by
      refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
      · apply h.injective
        simp only [Equiv.trans_apply, h.apply_symm_apply, hq, hb]
        rw [← mul_smul, ← mul_smul, mul_comm]
      · rw [← hc, Equiv.trans_apply, h.apply_symm_apply, Equiv.trans_apply, hb, hcY u _ hu, hc]
      · rw [← hord, Equiv.trans_apply, h.apply_symm_apply, Equiv.trans_apply, hb,
          hY.ord_unit_smul hu, hord]
    refine ⟨(a.symm.trans σ).trans ((h.trans b).trans h.symm),
      aut_trans _ _ (aut_trans _ _ (aut_symm _ ha') hσ) hb', ?_⟩
    have : a.symm (u • x) = x := by rw [← ha, a.symm_apply_apply]
    simp [this, hb]
  have R_refl : ∀ x, R x (h x) :=
    fun x => ⟨Equiv.refl X, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
  obtain ⟨φ, hinj, hsm, hR⟩ := exists_total (w := w) hp hw hX hY R
    (by rintro x y ⟨σ, hσ, rfl⟩; rw [hord, hσ.2.2]) R_unit
    ⟨h, fun x _ => R_refl x, h.injective.injOn⟩ (by
      intro S φ hφ z hz hqz
      obtain ⟨σ, hσ, hσx⟩ := hφ.rel _ hqz
      let O : X → X → Prop := fun a b => ∃ τ : X ≃ X, Aut τ ∧ τ a = b
      let F : Finset X := Finset.univ.filter fun a => (p * w) • a = (p * w) • z ∧ O z a
      let F' : Finset X := Finset.univ.filter fun a => (p * w) • a = σ ((p * w) • z) ∧ O z a
      have hFF' : F.card ≤ F'.card := by
        refine Finset.card_le_card_of_injOn σ ?_ σ.injective.injOn
        intro a ha
        obtain ⟨h1, τ, hτ, h2⟩ := (Finset.mem_filter.1 ha).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, τ.trans σ, aut_trans _ _ hτ hσ, ?_⟩)
        · rw [← hσ.1, h1]
        · simp [h2]
      have hzF : z ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, Equiv.refl X,
        ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩
      by_contra hcon
      push Not at hcon
      have hsub : F' ⊆ (F.erase z).image fun s => h.symm (φ s) := by
        intro a ha
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
        have hRa : R z (h a) := by
          obtain ⟨τ, hτ, rfl⟩ := h2; exact ⟨τ, hτ, rfl⟩
        obtain ⟨s, hs, hsa⟩ := hcon (h a) hRa (by rw [← hq, h1, hσx])
        have h3 : (p * w) • s = (p * w) • z := by
          apply hφ.inj (hφ.closed s hs _) hqz
          rw [hφ.map_smul s hs, hsa, ← hq, h1, hσx]
        refine Finset.mem_image.2 ⟨s, Finset.mem_erase.2 ⟨fun e => hz (e ▸ hs), ?_⟩, by rw [hsa, h.symm_apply_apply]⟩
        obtain ⟨τ, hτ, hτz⟩ := h2
        obtain ⟨ρ, hρ, hρs⟩ := hφ.rel s hs
        have : ρ s = a := h.injective (hρs.trans hsa)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, τ.trans ρ.symm, aut_trans _ _ hτ (aut_symm _ hρ), ?_⟩
        simp [hτz, ← this]
      have h4 := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h5 := Finset.card_erase_lt_of_mem hzF
      omega)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, Fintype.card_congr h⟩
  refine ⟨Equiv.ofBijective φ hbij, hsm, fun x => ?_⟩
  obtain ⟨σ, hσ, hx⟩ := hR x
  change cY (φ x) = cX x
  rw [← hx, hc, hσ.2.1]

end SpernerPowers
