import SpernerPowers.Star
import SpernerPowers.Flag
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.NumberTheory.Divisors

/-!
# Theorem 3: exponents, orders and pairs of powers

The exponents of Theorem 3 exist, agreement for single exponents implies equal numbers of elements
of each order, and hence agreement for pairs of exponents suffices.
-/

namespace SpernerPowers

open Finset

/-- Every prime has a primitive root. -/
theorem exists_primitive {q : ℕ} (hq : q.Prime) : ∃ g : ℕ, orderOf (g : ZMod q) = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  refine ⟨((u : (ZMod q)ˣ) : ZMod q).val, ?_⟩
  rw [ZMod.natCast_zmod_val, orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]

/-- **Theorem 3, exponents.** For every hub and every finite set of other primes there are positive
exponents with the required congruences. -/
theorem exists_starExponents (spokes : Finset ℕ) (hub : ℕ) (hsp : ∀ q ∈ spokes, q.Prime)
    (hhub : hub.Prime) (hnot : hub ∉ spokes) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ StarExponents spokes hub s t := by
  classical
  let S := insert hub spokes
  have hS : ∀ q ∈ S, q.Prime := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | h
    exacts [hhub, hsp q h]
  let E := ∏ q ∈ S, q
  have hE : 0 < E := Finset.prod_pos fun q hq => (hS q hq).pos
  have hd : ∀ q ∈ S, q ∣ E := fun q hq => Finset.dvd_prod_of_mem (fun q => q) hq
  obtain ⟨e, he⟩ := exists_splitting hE.ne' S (Nat.primeFactors_prod hS)
  choose! g hg using fun q (hq : q ∈ S) => exists_primitive (hS q hq)
  have he0 : ∀ i j : S, i ≠ j → ((e i : ℕ) : ZMod (j : ℕ)) = 0 := fun i j hij =>
    (ZMod.natCast_eq_zero_iff _ _).2
      (he.dvd i j (hS j j.2) (hd j j.2) fun h => hij (Subtype.ext h.symm))
  have he1 : ∀ i : S, ((e i : ℕ) : ZMod (i : ℕ)) = 1 := by
    intro i
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (he.sum.of_dvd (hd i i.2))
    push_cast at h1
    rwa [Finset.sum_eq_single i (fun j _ hj => he0 j i hj) (fun h => absurd (Finset.mem_univ i) h)] at h1
  have hE0 : ∀ q ∈ S, ((E : ℕ) : ZMod q) = 0 := fun q hq => (ZMod.natCast_eq_zero_iff _ _).2 (hd q hq)
  let h₀ : S := ⟨hub, Finset.mem_insert_self _ _⟩
  let s := (∑ i ∈ Finset.univ.erase h₀, g i * e i) + E
  let t := g hub * e h₀ + E
  have hsq : ∀ q (hq : q ∈ spokes), ((s : ℕ) : ZMod q) = g q := by
    intro q hq
    let i : S := ⟨q, Finset.mem_insert_of_mem hq⟩
    have hi : i ≠ h₀ := fun h => hnot (by
      have h' : q = hub := congrArg Subtype.val h
      exact h' ▸ hq)
    change (((∑ i ∈ Finset.univ.erase h₀, g i * e i) + E : ℕ) : ZMod q) = _
    push_cast
    rw [hE0 q i.2, add_zero, Finset.sum_eq_single i]
    · have := he1 i
      change ((e i : ℕ) : ZMod q) = 1 at this
      rw [this, mul_one]
    · intro j _ hj
      have := he0 j i hj
      change ((e j : ℕ) : ZMod q) = 0 at this
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) h
  refine ⟨s, t, Nat.add_pos_right _ hE, Nat.add_pos_right _ hE, hsp, hhub, hnot, ?_, ?_, ?_, ?_⟩
  · refine Nat.dvd_add (Finset.dvd_sum fun j hj => ?_) (hd hub h₀.2)
    exact ((ZMod.natCast_eq_zero_iff _ _).1 (he0 j h₀ (Finset.ne_of_mem_erase hj))).mul_left _
  · intro q hq; rw [hsq q hq]; exact hg q (Finset.mem_insert_of_mem hq)
  · intro q hq
    let i : S := ⟨q, Finset.mem_insert_of_mem hq⟩
    have hi : h₀ ≠ i := fun h => hnot (by
      have h' : hub = q := congrArg Subtype.val h
      exact h'.symm ▸ hq)
    exact Nat.dvd_add (((ZMod.natCast_eq_zero_iff _ _).1 (he0 h₀ i hi)).mul_left _) (hd q i.2)
  · have : ((t : ℕ) : ZMod hub) = g hub := by
      change ((g hub * e h₀ + E : ℕ) : ZMod hub) = _
      push_cast
      have h1 := he1 h₀
      change ((e h₀ : ℕ) : ZMod hub) = 1 at h1
      rw [hE0 hub h₀.2, h1, mul_one, add_zero]
    rw [this]; exact hg hub h₀.2

/-- The solutions of `x ^ d = 1`, sorted by their orders. -/
theorem card_pow_eq_one_eq_sum {K : Type*} [Group K] [Fintype K] {d : ℕ}
    [DecidablePred fun x : K => x ^ d = 1] (hd : 0 < d) : (Finset.univ.filter fun x : K => x ^ d = 1).card =
      ∑ e ∈ d.divisors, (Finset.univ.filter fun x : K => orderOf x = e).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : K => orderOf x) (t := d.divisors)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    refine ⟨fun h => h.2, fun h => ⟨orderOf_dvd_iff_pow_eq_one.1 (h ▸ Nat.dvd_of_mem_divisors he), h⟩⟩
  · intro x hx
    exact Finset.mem_coe.2 (Nat.mem_divisors.2
      ⟨orderOf_dvd_of_pow_eq_one (Finset.mem_filter.1 hx).2, hd.ne'⟩)

/-- **Theorem 3, element orders.** If every single power map has a witness, the groups have the same
number of elements of each order. -/
theorem card_orderOf_eq {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (h : KWisePowerEquiv 1 G H) (d : ℕ) :
    Nat.card {x : G // orderOf x = d} = Nat.card {x : H // orderOf x = d} := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  -- fixed points of the `(n + 1)`-st power map
  have h1 : ∀ n : ℕ, (Finset.univ.filter fun x : G => x ^ n = 1).card =
      (Finset.univ.filter fun x : H => x ^ n = 1).card := by
    intro n
    obtain ⟨f, hf⟩ := h fun _ => ((n + 1 : ℕ) : ℤ)
    have hf : ∀ x, f (x ^ (n + 1)) = f x ^ (n + 1) := fun x => by
      have := hf 0 x; rwa [zpow_natCast, zpow_natCast] at this
    refine Finset.card_equiv f fun x => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    have hG : x ^ n = 1 ↔ x ^ (n + 1) = x := by rw [pow_succ, mul_eq_right]
    have hH : f x ^ n = 1 ↔ f x ^ (n + 1) = f x := by rw [pow_succ, mul_eq_right]
    rw [hG, hH, ← hf, f.injective.eq_iff]
    simp
  have main : ∀ d : ℕ, (Finset.univ.filter fun x : G => orderOf x = d).card =
      (Finset.univ.filter fun x : H => orderOf x = d).card := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [Finset.filter_false_of_mem fun x _ => (orderOf_pos x).ne',
          Finset.filter_false_of_mem fun x _ => (orderOf_pos x).ne', Finset.card_empty, Finset.card_empty]
      · have a := h1 d
        rw [card_pow_eq_one_eq_sum hd, card_pow_eq_one_eq_sum hd,
          ← Nat.insert_self_properDivisors hd.ne', Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_congr rfl fun e he => ih e (Nat.mem_properDivisors.1 he).2] at a
        exact Nat.add_right_cancel a
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  exact main d

/-- **Theorem 3, pairs of exponents.** Under the star condition, agreement for every pair of
exponents implies all-power equivalence, for any number of spoke primes. -/
theorem star_pairs {spokes : Finset ℕ} {hub : ℕ} (hsp : ∀ q ∈ spokes, q.Prime) (hhub : hub.Prime)
    (hnot : hub ∉ spokes) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ^ (hub * ∏ q ∈ spokes, q) = 1) (hH : ∀ x : H, x ^ (hub * ∏ q ∈ spokes, q) = 1)
    (hstar : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : G, orderOf x ≠ q * r)
    (h : KWisePowerEquiv 2 G H) : AllPowerEquiv G H := by
  obtain ⟨s, t, -, -, hE⟩ := exists_starExponents spokes hub hsp hhub hnot
  have h1 : KWisePowerEquiv 1 G H := fun S => by
    obtain ⟨f, hf⟩ := h fun _ => S 0
    exact ⟨f, fun j => by rw [Subsingleton.elim j 0]; exact hf 0⟩
  obtain ⟨f, hf⟩ := h ![(s : ℤ), (t : ℤ)]
  exact star_two_powers hE hG hH (card_orderOf_eq h1) hstar f (hf 0) (hf 1)

/-- **Theorem 2, sets.** Pairwise incomparable non-empty subsets `A 1, …, A m` of a `k`-element set
exist iff `m` is at most the middle binomial coefficient. -/
theorem exists_sets_iff {m k : ℕ} (hk : 1 ≤ k) :
    (∃ A : Fin m → Finset (Fin k), (∀ i j, i ≠ j → ¬ A i ⊆ A j) ∧ ∀ i, (A i).Nonempty) ↔
      m ≤ k.choose (k / 2) := by
  classical
  constructor
  · rintro ⟨A, hA, -⟩
    have hinj : Function.Injective A := fun i j h => by
      by_contra hne; exact hA i j hne h.le
    have hanti : IsAntichain (· ⊆ ·) ((Finset.univ.image A : Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
      intro x hx y hy hxy hsub
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hA i j (fun h => hxy (by rw [h])) hsub
    have := hanti.sperner
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin] at this
  · intro hm
    have hle : m ≤ (Finset.powersetCard ((k + 1) / 2) (Finset.univ : Finset (Fin k))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_symm_of_eq_add (show k = (k + 1) / 2 + k / 2 by omega)]
      exact hm
    obtain ⟨A⟩ : Nonempty (Fin m ↪ Finset.powersetCard ((k + 1) / 2) (Finset.univ : Finset (Fin k))) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hle)
    have hAc : ∀ i, (A i : Finset (Fin k)).card = (k + 1) / 2 := fun i =>
      (Finset.mem_powersetCard.1 (A i).2).2
    refine ⟨fun i => A i, fun i j hij hsub => ?_, fun i => Finset.card_pos.1 (by rw [hAc]; omega)⟩
    exact hij (A.injective (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hAc]))))

end SpernerPowers
