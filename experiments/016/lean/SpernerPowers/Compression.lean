import SpernerPowers.Primary
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-!
# Theorem 2: Sperner compression
-/

namespace SpernerPowers

open Finset

theorem modEq_of_prime_pow {N a b : ℕ}
    (h : ∀ r k : ℕ, r.Prime → r ^ k ∣ N → a ≡ b [MOD r ^ k]) : a ≡ b [MOD N] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (fun r k hr hk => (h r k hr hk).symm) (le_of_not_ge hab)).symm
  rw [Nat.modEq_iff_dvd' hab, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r k hr hk
  exact (Nat.modEq_iff_dvd' hab).1 (h r k hr hk)

theorem exponent_le {N r k : ℕ} (hN : N ≠ 0) (hr : r.Prime) (hk : r ^ k ∣ N) :
    k ≤ N * N.totient := by
  have h1 : k < r ^ k := Nat.lt_pow_self hr.one_lt
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hk
  have h3 : N * 1 ≤ N * N.totient :=
    Nat.mul_le_mul_left _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero hN))
  omega

/-- Numbers `u i` divisible by all the primes except `p i` give projections onto the primary
parts. -/
theorem isSplitting_pow {ι : Type*} [Fintype ι] {N : ℕ} (hN : N ≠ 0) {p u : ι → ℕ}
    (hp : ∀ i, (p i).Prime)
    (hall : ∀ r, r.Prime → r ∣ N → ∃ i, r = p i)
    (hu : ∀ i, ¬ p i ∣ u i) (hu' : ∀ i l, l ≠ i → p l ∣ u i) :
    IsSplitting N p fun i => u i ^ (N * N.totient) := by
  classical
  have h0 : ∀ i l k, l ≠ i → p l ^ k ∣ N → p l ^ k ∣ u i ^ (N * N.totient) := fun i l k hl hk =>
    (pow_dvd_pow_of_dvd (hu' i l hl) k).trans (pow_dvd_pow _ (exponent_le hN (hp l) hk))
  refine ⟨hp, fun i j hij => ?_, ?_, fun i r hr hrN hne => ?_⟩
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro r k hr hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    obtain ⟨l, rfl⟩ := hall r hr ((dvd_pow_self r hk0.ne').trans hk)
    by_cases hl : l = i
    · subst hl; exact (h0 j l k hij hk).mul_left _
    · exact (h0 i l k hl hk).mul_right _
  · refine modEq_of_prime_pow fun r k hr hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero]; exact Nat.modEq_one
    obtain ⟨l, rfl⟩ := hall r hr ((dvd_pow_self r hk0.ne').trans hk)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have h1 : p l ^ k ∣ ∑ i ∈ Finset.univ.erase l, u i ^ (N * N.totient) :=
      Finset.dvd_sum fun i hi => h0 i l k (Finset.ne_of_mem_erase hi).symm hk
    have h2 : u l ^ (N * N.totient) ≡ 1 [MOD p l ^ k] := by
      have hc : (u l).Coprime (p l ^ k) :=
        Nat.Coprime.pow_right _ (((hp l).coprime_iff_not_dvd).2 (hu l)).symm
      obtain ⟨c, hc'⟩ := (Nat.totient_dvd_of_dvd hk).mul_left N
      rw [hc', pow_mul]
      simpa using (Nat.ModEq.pow_totient hc).pow c
    simpa using h2.add (Nat.modEq_zero_iff_dvd.2 h1)
  · obtain ⟨l, rfl⟩ := hall r hr hrN
    have := h0 i l 1 (fun h => hne (by rw [h])) (by simpa using hrN)
    simpa using this

/-- The exponents of Theorem 2: `t j` is the product of the primes `p i` with `j ∈ A i`. -/
def spernerExponent {m k : ℕ} (p : Fin m → ℕ) (A : Fin m → Finset (Fin k)) (j : Fin k) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i => j ∈ A i), p i

section
variable {m k : ℕ} {p : Fin m → ℕ} {A : Fin m → Finset (Fin k)}

theorem dvd_spernerExponent (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (i : Fin m)
    (j : Fin k) : p i ∣ spernerExponent p A j ↔ j ∈ A i := by
  unfold spernerExponent
  constructor
  · intro h
    obtain ⟨l, hl, hd⟩ := (Prime.dvd_finsetProd_iff (hp i).prime _).1 h
    have : i = l := hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp l)).1 hd)
    subst this
    simpa using hl
  · intro h
    exact Finset.dvd_prod_of_mem p (by simpa using h)

theorem spernerExponent_eq (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {i : Fin m}
    {j : Fin k} (hj : j ∈ A i) :
    ∃ w, w.Coprime (p i) ∧ spernerExponent p A j = p i * w := by
  classical
  refine ⟨∏ l ∈ (Finset.univ.filter (fun i => j ∈ A i)).erase i, p l, ?_, ?_⟩
  · refine Nat.Coprime.prod_left fun l hl => ?_
    exact (Nat.coprime_primes (hp l) (hp i)).2 fun h => (Finset.ne_of_mem_erase hl) (hinj h)
  · exact (Finset.mul_prod_erase _ p (by simpa using hj)).symm

end

theorem pow_eq_one_iff_le {K : Type*} [Group K] {p w : ℕ} (hp : p.Prime) (hw : w.Coprime p)
    {y : K} {c : ℕ} (hy : orderOf y = p ^ c) (n : ℕ) : y ^ (p * w) ^ n = 1 ↔ c ≤ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, hy, mul_pow]
  have hco : (p ^ c).Coprime (w ^ n) := hw.symm.pow _ _
  rw [hco.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

/-- If `f` respects the power `p * w` and fixes the identity, it preserves orders that are powers
of `p`. -/
theorem orderOf_eq_of_pow {G H : Type*} [Group G] [Group H] {f : G → H}
    (hinj : Function.Injective f) (h1 : f 1 = 1) {p w : ℕ} (hp : p.Prime) (hw : w.Coprime p)
    (hf : ∀ x, f (x ^ (p * w)) = f x ^ (p * w)) {x : G} {a b : ℕ}
    (ha : orderOf x = p ^ a) (hb : orderOf (f x) = p ^ b) : orderOf (f x) = orderOf x := by
  have hk : ∀ n : ℕ, f (x ^ (p * w) ^ n) = f x ^ (p * w) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, hf, ih, ← pow_mul]
  have key : ∀ n : ℕ, a ≤ n ↔ b ≤ n := by
    intro n
    rw [← pow_eq_one_iff_le hp hw ha, ← pow_eq_one_iff_le hp hw hb, ← hk]
    exact ⟨fun h => by rw [h, h1], fun h => hinj (h.trans h1.symm)⟩
  rw [ha, hb, le_antisymm ((key a).1 le_rfl) ((key b).2 le_rfl)]

/-- **Theorem 2.** Let `A` assign pairwise incomparable non-empty subsets of `{1, …, k}` to `m`
primes, and let `G`, `H` be finite groups whose orders have no other prime divisors. If one
bijection respects the `k` powers `t j = ∏ {p i | j ∈ A i}`, then some bijection respects all
integer powers. -/
theorem sperner_compression {m k : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (A : Fin m → Finset (Fin k))
    (hA : ∀ i j, i ≠ j → ¬ A i ⊆ A j) (hne : ∀ i, (A i).Nonempty)
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ r, r.Prime → r ∣ Nat.card G → ∃ i, r = p i)
    (f : G ≃ H) (hf : ∀ j, Intertwines f (spernerExponent p A j : ℤ)) : AllPowerEquiv G H := by
  classical
  have hcard : Nat.card H = Nat.card G := (Nat.card_congr f).symm
  set N := Nat.card G with hN
  have hN0 : N ≠ 0 := Nat.card_pos.ne'
  have hGN : ∀ x : G, x ^ N = 1 := fun x => pow_card_eq_one'
  have hHN : ∀ x : H, x ^ N = 1 := fun x => by rw [← hcard]; exact pow_card_eq_one'
  -- exponents respected by `f`
  let M : ℕ → Prop := fun u => ∀ x, f (x ^ u) = f x ^ u
  have M_t : ∀ j, M (spernerExponent p A j) := fun j x => by
    have := hf j x; rwa [zpow_natCast, zpow_natCast] at this
  have M_mul : ∀ a b, M a → M b → M (a * b) := fun a b ha hb x => by
    rw [pow_mul, hb, ha, ← pow_mul]
  have M_one : M 1 := fun x => by rw [pow_one, pow_one]
  have M_pow : ∀ a n, M a → M (a ^ n) := fun a n ha => by
    induction n with
    | zero => rw [pow_zero]; exact M_one
    | succ n ih => rw [pow_succ]; exact M_mul _ _ ih ha
  have M_prod : ∀ s : Finset (Fin k), M (∏ j ∈ s, spernerExponent p A j) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact M_one
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact M_mul _ _ (M_t a) ih
  -- the identity is fixed
  have hf1 : f 1 = 1 := by
    have hdvd : N ∣ (∏ j, spernerExponent p A j) ^ (N * N.totient) := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro r n hr hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      obtain ⟨i, rfl⟩ := hG r hr ((dvd_pow_self r hn0.ne').trans hn)
      obtain ⟨j, hj⟩ := hne i
      have h1 : p i ∣ ∏ j, spernerExponent p A j :=
        ((dvd_spernerExponent hp hinj i j).2 hj).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      exact (pow_dvd_pow_of_dvd h1 n).trans (pow_dvd_pow _ (exponent_le hN0 hr hn))
    obtain ⟨c, hc⟩ := hdvd
    have := M_pow _ (N * N.totient) (M_prod Finset.univ) 1
    rwa [one_pow, hc, pow_mul, hHN, one_pow] at this
  -- projections onto the primary parts
  let u : Fin m → ℕ := fun i => ∏ j ∈ (A i)ᶜ, spernerExponent p A j
  have hs : IsSplitting N p fun i => u i ^ (N * N.totient) := by
    refine isSplitting_pow hN0 hp hG (fun i h => ?_) fun i l hl => ?_
    · obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff (hp i).prime _).1 h
      exact (Finset.mem_compl.1 hj) ((dvd_spernerExponent hp hinj i j).1 hd)
    · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 (hA l i hl)
      exact ((dvd_spernerExponent hp hinj l j).2 hj).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_compl.2 hj'))
  have hMe : ∀ i, M (u i ^ (N * N.totient)) := fun i => M_pow _ _ (M_prod _)
  choose j hj using hne
  choose w hw hwt using fun i => spernerExponent_eq hp hinj (hj i)
  let h : ∀ i, Part G (u i ^ (N * N.totient)) ≃ Part H (u i ^ (N * N.totient)) := fun i =>
    f.subtypeEquiv fun x => by rw [← hMe i x, f.injective.eq_iff]
  have hh : ∀ i x, (h i x : H) = f x := fun _ _ => rfl
  have hMq : ∀ i, M (p i * w i) := fun i => hwt i ▸ M_t (j i)
  refine reconstruction hs hGN hHN w hw h (fun i x => Part.ext ?_) (fun i x => ?_)
    fun i l hil x z => ?_
  · rw [hh, Part.coe_smul, Part.coe_smul, hh]; exact hMq i x
  · obtain ⟨a, ha⟩ := orderOf_part hs hGN i x
    obtain ⟨b, hb⟩ := orderOf_part hs hHN i (h i x)
    exact orderOf_eq_of_pow f.injective hf1 (hp i) (hw i) (hMq i) ha hb
  · rw [commute_iff_exists hs hGN hil, commute_iff_exists hs hHN hil]
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨f y, by rw [← hMe i, h1, hh], by rw [← hMe l, h2, hh]⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨f.symm y, f.injective ?_, f.injective ?_⟩
      · rw [hMe i, f.apply_symm_apply, h1, hh]
      · rw [hMe l, f.apply_symm_apply, h2, hh]

/-- **Theorem 2, consequence.** If the order of `G` has at most `k.choose (k / 2)` prime divisors
and every `k` integers have a common witness, then some bijection respects all integer powers. -/
theorem kwise_implies_allPower {k : ℕ} (hk : 1 ≤ k) {G H : Type*} [Group G] [Group H] [Finite G]
    [Finite H] (hcard : (Nat.card G).primeFactors.card ≤ k.choose (k / 2))
    (h : KWisePowerEquiv k G H) : AllPowerEquiv G H := by
  classical
  let s := (Nat.card G).primeFactors
  let p : Fin s.card → ℕ := s.orderEmbOfFin rfl
  have hps : ∀ i, p i ∈ s := fun i => Finset.orderEmbOfFin_mem s rfl i
  have hle : s.card ≤ (Finset.powersetCard ((k + 1) / 2) (Finset.univ : Finset (Fin k))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_symm_of_eq_add (show k = (k + 1) / 2 + k / 2 by omega)]
    exact hcard
  obtain ⟨A⟩ : Nonempty (Fin s.card ↪ Finset.powersetCard ((k + 1) / 2) (Finset.univ : Finset (Fin k))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hle)
  have hAc : ∀ i, (A i : Finset (Fin k)).card = (k + 1) / 2 := fun i =>
    (Finset.mem_powersetCard.1 (A i).2).2
  obtain ⟨f, hf⟩ := h fun j => (spernerExponent p (fun i => (A i : Finset (Fin k))) j : ℤ)
  refine sperner_compression p (fun i => Nat.prime_of_mem_primeFactors (hps i))
    (s.orderEmbOfFin rfl).injective (fun i => (A i : Finset (Fin k))) (fun i j hij hsub => ?_)
    (fun i => Finset.card_pos.1 (by rw [hAc]; omega)) (fun r hr hd => ?_) f hf
  · exact hij (A.injective (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hAc]))))
  · have : r ∈ Set.range p := by
      rw [show Set.range p = s from Finset.range_orderEmbOfFin s rfl]
      exact Nat.mem_primeFactors.2 ⟨hr, hd, Nat.card_pos.ne'⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩

end SpernerPowers
