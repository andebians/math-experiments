import SpernerPowers.Compression
import SpernerPowers.Proofs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Function.Basic

/-!
# Theorem 4: implication monoids and abstract power systems
-/

namespace SpernerPowers

open Finset

/-- **Theorem 4(a).** Every set of `k` integers lies in a common implication monoid iff the number
of primes exceeds the middle binomial coefficient. -/
theorem implication_covering_iff {m k : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    (∀ S : Finset ℤ, S.card = k → ∃ a b : Fin m, a ≠ b ∧ ∀ t ∈ S, t ∈ ImplicationMonoid (p a) (p b)) ↔
      k.choose (k / 2) < m := by
  classical
  constructor
  · intro h
    by_contra hm
    push Not at hm
    obtain ⟨A⟩ : Nonempty (Fin m ↪ Finset.powersetCard (k / 2) (Finset.univ : Finset (Fin k))) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hm)
    have hAc : ∀ i, (A i : Finset (Fin k)).card = k / 2 := fun i =>
      (Finset.mem_powersetCard.1 (A i).2).2
    let B : Fin m → Finset (Fin k) := fun i => A i
    obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (∑ i, p i + 1)
    have hQne : ∀ i, p i ≠ Q := fun i h => by
      have := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hQt : ∀ j, ¬ Q ∣ spernerExponent p B j := by
      intro j hd
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hQp.prime _).1 hd
      exact hQne i ((Nat.prime_dvd_prime_iff_eq hQp (hp i)).1 hi).symm
    let t : Fin k → ℕ := fun j => Q ^ (j : ℕ) * spernerExponent p B j
    have aux : ∀ i j : Fin k, (i : ℕ) < j → t i ≠ t j := by
      intro i j hij h
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hij
      have h1 : Q ^ (i : ℕ) * spernerExponent p B i = Q ^ (i : ℕ) * (Q * (Q ^ c * spernerExponent p B j)) := by
        change Q ^ (i : ℕ) * _ = Q ^ (j : ℕ) * _ at h
        rw [h, hc]; ring
      exact hQt i ⟨_, Nat.eq_of_mul_eq_mul_left (pow_pos hQp.pos _) h1⟩
    have ht : Function.Injective fun j => (t j : ℤ) := by
      intro i j h
      have h : t i = t j := Nat.cast_injective (R := ℤ) h
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (i : ℕ) ≠ j) with h' | h'
      · exact aux i j h' h
      · exact aux j i h' h.symm
    obtain ⟨a, b, hab, hS⟩ := h (Finset.univ.image fun j => (t j : ℤ))
      (by rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin])
    have hdiv : ∀ i j, p i ∣ t j ↔ j ∈ B i := by
      intro i j
      rw [← dvd_spernerExponent hp hinj i j]
      have hc : (p i).Coprime (Q ^ (j : ℕ)) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_primes (hp i) hQp).2 (hQne i))
      exact hc.dvd_mul_left
    have hsub : B a ⊆ B b := by
      intro j hj
      have h1 := hS (t j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have h2 : (p b : ℤ) ∣ (t j : ℤ) := h1 (Int.natCast_dvd_natCast.2 ((hdiv a j).2 hj))
      exact (hdiv b j).1 (Int.natCast_dvd_natCast.1 h2)
    exact hab (A.injective (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hAc]))))
  · intro hm S hS
    subst hS
    obtain ⟨a, b, hab, h⟩ := sperner_implication_covering p hm fun j => (S.equivFin.symm j : ℤ)
    refine ⟨a, b, hab, fun t ht => ?_⟩
    simpa using h (S.equivFin ⟨t, ht⟩)

/-- The abstract power system of an `m`-partite graph with vertex sets `V i` and primes `p i`: an
element chooses on some of the parts a vertex and a non-zero residue modulo `p i`, and the chosen
vertices are pairwise adjacent. -/
def PowerSystem {m : ℕ} (p : Fin m → ℕ) {V : Fin m → Type} (Γ : SimpleGraph (Σ i, V i)) : Type :=
  {x : ∀ i, Option (V i × {r : ZMod (p i) // r ≠ 0}) //
    ∀ i j, i ≠ j → ∀ a ∈ x i, ∀ b ∈ x j, Γ.Adj ⟨i, a.1⟩ ⟨j, b.1⟩}

namespace PowerSystem
variable {m : ℕ} {p : Fin m → ℕ} {V W : Fin m → Type}
  {Γ : SimpleGraph (Σ i, V i)} {Δ : SimpleGraph (Σ i, W i)}

@[ext] theorem ext {x y : PowerSystem p Γ} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

instance [∀ i, Finite (V i)] [∀ i, NeZero (p i)] : Finite (PowerSystem p Γ) := by
  unfold PowerSystem; infer_instance

/-- One coordinate of the power map: multiply the residue by `t`, or delete the coordinate if the
product is zero. -/
noncomputable def powCoord {q : ℕ} {X : Type} (t : ℤ) (a : X × {r : ZMod q // r ≠ 0}) :
    Option (X × {r : ZMod q // r ≠ 0}) :=
  open Classical in if h : (t : ZMod q) * a.2.1 ≠ 0 then some (a.1, ⟨t * a.2.1, h⟩) else none

theorem powCoord_fst {q : ℕ} {X : Type} {t : ℤ} {a b : X × {r : ZMod q // r ≠ 0}}
    (h : b ∈ powCoord t a) : b.1 = a.1 := by
  unfold powCoord at h
  split at h
  · rw [Option.mem_some_iff] at h; rw [← h]
  · simp at h

/-- The `t`-th power map. -/
noncomputable def pow (t : ℤ) (x : PowerSystem p Γ) : PowerSystem p Γ :=
  ⟨fun i => (x.1 i).bind (powCoord t), by
    intro i j hij a ha b hb
    obtain ⟨a', ha', h1⟩ := Option.mem_bind_iff.1 ha
    obtain ⟨b', hb', h2⟩ := Option.mem_bind_iff.1 hb
    rw [powCoord_fst h1, powCoord_fst h2]
    exact x.2 i j hij a' ha' b' hb'⟩

theorem pow_val (t : ℤ) (x : PowerSystem p Γ) (i : Fin m) :
    (pow t x).1 i = (x.1 i).bind (powCoord t) := rfl

/-- One bijection respects all powers. -/
def AllPowerEquiv (p : Fin m → ℕ) (Γ : SimpleGraph (Σ i, V i)) (Δ : SimpleGraph (Σ i, W i)) : Prop :=
  ∃ f : PowerSystem p Γ ≃ PowerSystem p Δ, ∀ (t : ℤ) x, f (pow t x) = pow t (f x)

/-- Every `k` powers are respected by a common bijection. -/
def KWisePowerEquiv (k : ℕ) (p : Fin m → ℕ) (Γ : SimpleGraph (Σ i, V i))
    (Δ : SimpleGraph (Σ i, W i)) : Prop :=
  ∀ S : Fin k → ℤ, ∃ f : PowerSystem p Γ ≃ PowerSystem p Δ, ∀ j x, f (pow (S j) x) = pow (S j) (f x)

/-! ### The witness for an implication monoid -/

section witness
variable (φ : ∀ i, V i ≃ W i) (a b : Fin m) (η : V a → (V b ≃ W b))

/-- Vertex maps depending on the vertex chosen on part `a`. -/
def twist : Option (V a) → ∀ i, V i ≃ W i
  | none => φ
  | some u => Function.update (β := fun i => V i ≃ W i) φ b (η u)

theorem twist_of_ne {i : Fin m} (h : i ≠ b) (o : Option (V a)) : twist φ a b η o i = φ i := by
  cases o with
  | none => rfl
  | some u => exact Function.update_of_ne h _ _

theorem twist_some (u : V a) : twist φ a b η (some u) b = η u := Function.update_self _ _ _

variable {φ a b η}

/-- The hypotheses of the fibre criterion. -/
structure FibreData (Γ : SimpleGraph (Σ i, V i)) (Δ : SimpleGraph (Σ i, W i)) (φ : ∀ i, V i ≃ W i)
    (a b : Fin m) (η : V a → (V b ≃ W b)) : Prop where
  ne : a ≠ b
  adj : ∀ i j, i ≠ j → ¬(i = a ∧ j = b) → ¬(i = b ∧ j = a) → ∀ u v,
    Γ.Adj ⟨i, u⟩ ⟨j, v⟩ ↔ Δ.Adj ⟨i, φ i u⟩ ⟨j, φ j v⟩
  adj_ab : ∀ u v, Γ.Adj ⟨a, u⟩ ⟨b, v⟩ ↔ Δ.Adj ⟨a, φ a u⟩ ⟨b, η u v⟩

theorem FibreData.symm (h : FibreData Γ Δ φ a b η) :
    FibreData Δ Γ (fun i => (φ i).symm) a b (fun w => (η ((φ a).symm w)).symm) where
  ne := h.ne
  adj i j hij h1 h2 u v := by
    rw [h.adj i j hij h1 h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  adj_ab u v := by rw [h.adj_ab, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The map of the fibre criterion. -/
def twistMap (h : FibreData Γ Δ φ a b η) (hΓ : Γ.CliqueFree 3) (x : PowerSystem p Γ) :
    PowerSystem p Δ :=
  ⟨fun i => (x.1 i).map fun c => (twist φ a b η ((x.1 a).map Prod.fst) i c.1, c.2), by
    intro i j hij c hc d hd
    obtain ⟨c', hc', rfl⟩ := Option.mem_map.1 hc
    obtain ⟨d', hd', rfl⟩ := Option.mem_map.1 hd
    have hadj := x.2 i j hij c' hc' d' hd'
    have tri : ∀ l, l ≠ a → l ≠ b → ∀ e ∈ x.1 l, ∀ u ∈ x.1 a, ∀ v ∈ x.1 b, False := by
      intro l hla hlb e he u hu v hv
      classical
      exact hΓ _ (SimpleGraph.is3Clique_triple_iff.2
        ⟨x.2 l a hla e he u hu, x.2 l b hlb e he v hv, x.2 a b h.ne u hu v hv⟩)
    change Δ.Adj ⟨i, twist φ a b η _ i c'.1⟩ ⟨j, twist φ a b η _ j d'.1⟩
    by_cases hib : i = b
    · subst hib
      rw [twist_of_ne φ a i η (Ne.symm hij)]
      by_cases hja : j = a
      · subst hja
        have : x.1 j = some d' := hd'
        rw [this, Option.map_some, twist_some]
        exact ((h.adj_ab _ _).1 hadj.symm).symm
      · cases hxa : x.1 a with
        | none => exact (h.adj i j hij (fun e => h.ne e.1.symm) (fun e => hja e.2) _ _).1 hadj
        | some u => exact (tri j hja (Ne.symm hij) d' hd' u hxa c' hc').elim
    · rw [twist_of_ne φ a b η hib]
      by_cases hjb : j = b
      · subst hjb
        by_cases hia : i = a
        · subst hia
          have : x.1 i = some c' := hc'
          rw [this, Option.map_some, twist_some]
          exact (h.adj_ab _ _).1 hadj
        · cases hxa : x.1 a with
          | none => exact (h.adj i j hij (fun e => hia e.1) (fun e => hib e.1) _ _).1 hadj
          | some u => exact (tri i hia hij c' hc' u hxa d' hd').elim
      · rw [twist_of_ne φ a b η hjb]
        exact (h.adj i j hij (fun e => hjb e.2) (fun e => hib e.1) _ _).1 hadj⟩

theorem twistMap_val (h : FibreData Γ Δ φ a b η) (hΓ : Γ.CliqueFree 3) (x : PowerSystem p Γ)
    (i : Fin m) : (twistMap h hΓ x).1 i =
      (x.1 i).map fun c => (twist φ a b η ((x.1 a).map Prod.fst) i c.1, c.2) := rfl

theorem twistMap_injective (h : FibreData Γ Δ φ a b η) (hΓ : Γ.CliqueFree 3) :
    Function.Injective (twistMap (p := p) h hΓ) := by
  intro x y hxy
  have h0 : ∀ i, (twistMap h hΓ x).1 i = (twistMap h hΓ y).1 i := fun i => by rw [hxy]
  have inj : ∀ (o : Option (V a)) (i : Fin m), Function.Injective
      (fun c : V i × {r : ZMod (p i) // r ≠ 0} => (twist φ a b η o i c.1, c.2)) := by
    intro o i c d hcd
    have h1 := Prod.mk.inj hcd
    exact Prod.ext ((twist φ a b η o i).injective h1.1) h1.2
  have ha : x.1 a = y.1 a := by
    have := h0 a
    rw [twistMap_val, twistMap_val, twist_of_ne φ a b η h.ne, twist_of_ne φ a b η h.ne] at this
    exact Option.map_injective (inj none a) this
  apply PowerSystem.ext
  intro i
  have := h0 i
  rw [twistMap_val, twistMap_val, ← ha] at this
  exact Option.map_injective (inj _ i) this

theorem twistMap_pow (hp : ∀ i, (p i).Prime) (h : FibreData Γ Δ φ a b η) (hΓ : Γ.CliqueFree 3)
    {t : ℤ} (ht : t ∈ ImplicationMonoid (p a) (p b)) (x : PowerSystem p Γ) :
    twistMap h hΓ (pow t x) = pow t (twistMap h hΓ x) := by
  apply PowerSystem.ext
  intro i
  have comm : ∀ (ψ : V i ≃ W i) (c : V i × {r : ZMod (p i) // r ≠ 0}),
      (powCoord t c).map (fun d => (ψ d.1, d.2)) = powCoord t (ψ c.1, c.2) := by
    intro ψ c; unfold powCoord; split <;> rfl
  have hl : (twistMap h hΓ (pow t x)).1 i = ((x.1 i).bind (powCoord t)).map fun c =>
      (twist φ a b η (((pow t x).1 a).map Prod.fst) i c.1, c.2) := rfl
  have hr : (pow t (twistMap h hΓ x)).1 i = ((x.1 i).map fun c =>
      (twist φ a b η ((x.1 a).map Prod.fst) i c.1, c.2)).bind (powCoord t) := rfl
  rw [hl, hr]
  cases hxi : x.1 i with
  | none => rfl
  | some c =>
    change (powCoord t c).map _ = powCoord t _
    rw [← comm]
    by_cases hib : i = b
    · by_cases htb : (p b : ℤ) ∣ t
      · -- the coordinate is deleted on both sides
        have : powCoord t c = none := by
          have h0 : (t : ZMod (p i)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t (p i)).2 (hib ▸ htb)
          unfold powCoord; rw [h0]; simp
        rw [this]; rfl
      · have hta : ¬ (p a : ℤ) ∣ t := fun hd => htb (ht hd)
        have hkeep : ((pow t x).1 a).map Prod.fst = (x.1 a).map Prod.fst := by
          rw [pow_val]
          cases x.1 a with
          | none => rfl
          | some u =>
            have : Fact (p a).Prime := ⟨hp a⟩
            have h0 : (t : ZMod (p a)) ≠ 0 := fun h0 =>
              hta ((ZMod.intCast_zmod_eq_zero_iff_dvd t (p a)).1 h0)
            have h1 : (t : ZMod (p a)) * u.2.1 ≠ 0 := mul_ne_zero h0 u.2.2
            change (powCoord t u).map Prod.fst = _
            unfold powCoord; rw [dite_eq_left h1]; rfl
        rw [hkeep]
    · rw [twist_of_ne φ a b η hib, twist_of_ne φ a b η hib]

/-- **Fibre criterion** (Lemma for Theorem 4(b)). -/
theorem exists_witness [∀ i, Finite (V i)] [∀ i, Finite (W i)] (hp : ∀ i, (p i).Prime)
    (h : FibreData Γ Δ φ a b η) (hΓ : Γ.CliqueFree 3) (hΔ : Δ.CliqueFree 3) :
    ∃ f : PowerSystem p Γ ≃ PowerSystem p Δ,
      ∀ t ∈ ImplicationMonoid (p a) (p b), ∀ x, f (pow t x) = pow t (f x) := by
  have : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  have h1 := twistMap_injective (p := p) h hΓ
  have h2 := twistMap_injective (p := p) h.symm hΔ
  have hc : Nat.card (PowerSystem p Γ) = Nat.card (PowerSystem p Δ) :=
    le_antisymm (Nat.card_le_card_of_injective _ h1) (Nat.card_le_card_of_injective _ h2)
  exact ⟨Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).2 ⟨h1, hc⟩),
    fun t ht x => twistMap_pow hp h hΓ ht x⟩

end witness
end PowerSystem
end SpernerPowers
