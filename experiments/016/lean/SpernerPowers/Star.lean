import SpernerPowers.Compression
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Theorem 3: star-shaped commutation
-/

namespace SpernerPowers

open Finset

/-- The arithmetic data of Theorem 3: `s` is divisible by the hub prime and a primitive root modulo
each spoke prime, `t` is divisible by the spoke primes and a primitive root modulo the hub. -/
structure StarExponents (spokes : Finset ℕ) (hub s t : ℕ) : Prop where
  spoke_prime : ∀ q ∈ spokes, q.Prime
  hub_prime : hub.Prime
  hub_notMem : hub ∉ spokes
  hub_dvd : hub ∣ s
  primitive_s : ∀ q ∈ spokes, orderOf (s : ZMod q) = q - 1
  spoke_dvd : ∀ q ∈ spokes, q ∣ t
  primitive_t : orderOf (t : ZMod hub) = hub - 1

section
variable {spokes : Finset ℕ} {hub s t : ℕ} (hE : StarExponents spokes hub s t)

theorem not_dvd_of_primitive {q a : ℕ} (hq : q.Prime) (h : orderOf (a : ZMod q) = q - 1) :
    ¬ q ∣ a := by
  intro hd
  have : Fact q.Prime := ⟨hq⟩
  have h0 : (a : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff a q).2 hd
  have h1 : 0 < orderOf (a : ZMod q) := by rw [h]; have := hq.two_le; omega
  have h2 := pow_orderOf_eq_one (a : ZMod q)
  rw [h0] at h2 h1
  rw [zero_pow h1.ne'] at h2
  exact zero_ne_one h2

theorem pow_modEq_one_iff {q a : ℕ} (h : orderOf (a : ZMod q) = q - 1) (n : ℕ) :
    a ^ n ≡ 1 [MOD q] ↔ q - 1 ∣ n := by
  rw [← h, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  push_cast; rfl

include hE in
theorem star_squarefree : Squarefree (hub * ∏ q ∈ spokes, q) := by
  classical
  have : hub * ∏ q ∈ spokes, q = ∏ q ∈ insert hub spokes, q :=
    (Finset.prod_insert (f := fun q : ℕ => q) hE.hub_notMem).symm
  rw [this]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro a ha b hb hab
    have pa : a.Prime := by
      rcases Finset.mem_insert.1 ha with rfl | h
      exacts [hE.hub_prime, hE.spoke_prime a h]
    have pb : b.Prime := by
      rcases Finset.mem_insert.1 hb with rfl | h
      exacts [hE.hub_prime, hE.spoke_prime b h]
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes pa pb).2 hab)
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | h
    exacts [hE.hub_prime.prime.squarefree, (hE.spoke_prime a h).prime.squarefree]

include hE in
theorem star_prime_dvd {r : ℕ} (hr : r.Prime) (h : r ∣ hub * ∏ q ∈ spokes, q) :
    r = hub ∨ r ∈ spokes := by
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hE.hub_prime).1 h)
  · obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (hE.spoke_prime q hq)).1 hd ▸ hq)

variable {K : Type*} [Group K] (hK : ∀ x : K, x ^ (hub * ∏ q ∈ spokes, q) = 1)

include hE hK in
theorem star_fixed {x : K} (h1 : x ^ s = x) (h2 : x ^ t = x) : x = 1 := by
  rw [← orderOf_eq_one_iff]
  by_contra hne
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne
  have key : ∀ a : ℕ, r ∣ a → x ^ a = x → False := by
    intro a ha hx
    have h3 : a ≡ 1 [MOD orderOf x] := pow_eq_pow_iff_modEq.1 (by rw [hx, pow_one])
    have h4 := (h3.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.2 ha)
    exact hr.one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h4))
  rcases star_prime_dvd hE hr (hd.trans (orderOf_dvd_of_pow_eq_one (hK x))) with rfl | h
  · exact key s hE.hub_dvd h1
  · exact key t (hE.spoke_dvd r h) h2

include hE hK in
/-- An element whose order has only one prime divisor has prime order. -/
theorem star_orderOf_eq {x : K} {q : ℕ} (hq : q.Prime) (hx : x ≠ 1)
    (h : ∀ r, r.Prime → r ∣ orderOf x → r = q) : orderOf x = q := by
  have h1 : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.1 h)
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h1
  obtain rfl := h r hr hd
  obtain ⟨c, hc⟩ := hd
  by_cases hc1 : c = 1
  · rw [hc, hc1, mul_one]
  · obtain ⟨r', hr', hd'⟩ := Nat.exists_prime_and_dvd hc1
    obtain rfl := h r' hr' (hc ▸ hd'.mul_left r)
    have : r' * r' ∣ hub * ∏ q ∈ spokes, q :=
      ((mul_dvd_mul_left r' hd').trans (hc ▸ dvd_rfl)).trans (orderOf_dvd_of_pow_eq_one (hK x))
    exact absurd (Nat.isUnit_iff.1 (star_squarefree hE _ this)) hr'.one_lt.ne'

include hE hK in
theorem star_hub {x : K} (hx : x ≠ 1) (h : x ^ s = 1) : orderOf x = hub := by
  refine star_orderOf_eq hE hK hE.hub_prime hx fun r hr hd => ?_
  rcases star_prime_dvd hE hr (hd.trans (orderOf_dvd_of_pow_eq_one (hK x))) with h' | h'
  · exact h'
  · exact absurd (hd.trans (orderOf_dvd_of_pow_eq_one h)) (not_dvd_of_primitive hr (hE.primitive_s r h'))

include hE hK in
theorem star_spoke [Finite K]
    (hstar : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : K, orderOf x ≠ q * r)
    {x : K} (hx : x ≠ 1) (h : x ^ t = 1) : orderOf x ∈ spokes := by
  have hsp : ∀ r, r.Prime → r ∣ orderOf x → r ∈ spokes := by
    intro r hr hd
    rcases star_prime_dvd hE hr (hd.trans (orderOf_dvd_of_pow_eq_one (hK x))) with rfl | h'
    · exact absurd (hd.trans (orderOf_dvd_of_pow_eq_one h)) (not_dvd_of_primitive hr hE.primitive_t)
    · exact h'
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (fun h => hx (orderOf_eq_one_iff.1 h))
  rw [star_orderOf_eq hE hK hq hx fun r hr hd' => ?_]
  · exact hsp q hq hd
  · by_contra hne
    have hdvd : q * r ∣ orderOf x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hq hr).2 (Ne.symm hne)) hd hd'
    refine hstar q (hsp q hq hd) r (hsp r hr hd') (Ne.symm hne) (x ^ (orderOf x / (q * r))) ?_
    exact orderOf_pow_orderOf_div (orderOf_pos x).ne' hdvd

include hE in
/-- A spoke element and a hub element commute iff they are iterated powers of a common element. -/
theorem star_commute_iff {q : ℕ} (hq : q ∈ spokes) {x z : K} (hx : x ^ q = 1) (hz : z ^ hub = 1) :
    Commute x z ↔ ∃ y : K, y ^ s ^ (q - 1) = x ∧ y ^ t ^ (hub - 1) = z := by
  have q2 := (hE.spoke_prime q hq).two_le
  have h2 := hE.hub_prime.two_le
  constructor
  · intro h
    refine ⟨x * z, ?_, ?_⟩
    · have e1 : x ^ s ^ (q - 1) = x := by
        have := pow_eq_pow_iff_modEq.2 (((pow_modEq_one_iff (hE.primitive_s q hq) _).2 dvd_rfl).of_dvd
          (orderOf_dvd_of_pow_eq_one hx))
        rwa [pow_one] at this
      have e2 : z ^ s ^ (q - 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one hz).trans
          (hE.hub_dvd.trans (dvd_pow_self s (by omega))))
      rw [h.mul_pow, e1, e2, mul_one]
    · have e1 : z ^ t ^ (hub - 1) = z := by
        have := pow_eq_pow_iff_modEq.2 (((pow_modEq_one_iff hE.primitive_t _).2 dvd_rfl).of_dvd
          (orderOf_dvd_of_pow_eq_one hz))
        rwa [pow_one] at this
      have e2 : x ^ t ^ (hub - 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one hx).trans
          ((hE.spoke_dvd q hq).trans (dvd_pow_self t (by omega))))
      rw [h.mul_pow, e1, e2, one_mul]
  · rintro ⟨y, rfl, rfl⟩
    exact (Commute.refl y).pow_pow _ _

end

section
variable {spokes : Finset ℕ} {hub s t : ℕ} (hE : StarExponents spokes hub s t)
  {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
  (hG : ∀ x : G, x ^ (hub * ∏ q ∈ spokes, q) = 1) (hH : ∀ x : H, x ^ (hub * ∏ q ∈ spokes, q) = 1)
  (hstarH : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : H, orderOf x ≠ q * r)
  (f : G ≃ H) (hfs : ∀ x, f (x ^ s) = f x ^ s) (hft : ∀ x, f (x ^ t) = f x ^ t)

omit [Finite G] [Finite H] in
include hE hH hfs hft in
theorem star_map_one : f 1 = 1 :=
  star_fixed hE hH (by rw [← hfs, one_pow]) (by rw [← hft, one_pow])

omit [Finite G] [Finite H] in
theorem map_iterate {a : ℕ} (h : ∀ x, f (x ^ a) = f x ^ a) (n : ℕ) (x : G) :
    f (x ^ a ^ n) = f x ^ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, h, ih, ← pow_mul]

omit [Finite G] in
include hE hH hstarH hfs hft in
theorem star_map_orderOf {x : G} {q : ℕ} (hq : q ∈ insert hub spokes) (hx : orderOf x = q) :
    orderOf (f x) = q := by
  have hf1 := star_map_one hE hH f hfs hft
  have hqp : q.Prime := by
    rcases Finset.mem_insert.1 hq with rfl | h
    exacts [hE.hub_prime, hE.spoke_prime q h]
  have hx1 : f x ≠ 1 := fun h => by
    have : x = 1 := f.injective (h.trans hf1.symm)
    rw [this, orderOf_one] at hx
    exact hqp.one_lt.ne hx
  rcases Finset.mem_insert.1 hq with rfl | hqs
  · refine star_hub hE hH hx1 ?_
    rw [← hfs, orderOf_dvd_iff_pow_eq_one.1 (hx ▸ hE.hub_dvd), hf1]
  · have h1 : orderOf (f x) ∈ spokes := by
      refine star_spoke hE hH hstarH hx1 ?_
      rw [← hft, orderOf_dvd_iff_pow_eq_one.1 (hx ▸ hE.spoke_dvd q hqs), hf1]
    have h2 : ∀ n, q - 1 ∣ n ↔ orderOf (f x) - 1 ∣ n := by
      intro n
      rw [← pow_modEq_one_iff (hE.primitive_s q hqs), ← pow_modEq_one_iff (hE.primitive_s _ h1)]
      have a1 : s ^ n ≡ 1 [MOD q] ↔ x ^ s ^ n = x := by
        rw [← hx, ← pow_eq_pow_iff_modEq, pow_one]
      have a2 : s ^ n ≡ 1 [MOD orderOf (f x)] ↔ f x ^ s ^ n = f x := by
        rw [← pow_eq_pow_iff_modEq, pow_one]
      rw [a1, a2, ← map_iterate f hfs, f.injective.eq_iff]
    have h3 := Nat.dvd_antisymm ((h2 _).2 dvd_rfl) ((h2 _).1 dvd_rfl)
    have := hqp.two_le
    have := (hE.spoke_prime _ h1).two_le
    omega

end

/-- **Theorem 3.** Finite groups of squarefree exponent in which elements of different spoke prime
orders never commute, with equal numbers of elements of each order, are all-power equivalent as soon
as one bijection respects the two powers `s` and `t`. -/
theorem star_two_powers {spokes : Finset ℕ} {hub s t : ℕ} (hE : StarExponents spokes hub s t)
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ^ (hub * ∏ q ∈ spokes, q) = 1) (hH : ∀ x : H, x ^ (hub * ∏ q ∈ spokes, q) = 1)
    (hcount : ∀ d, Nat.card {x : G // orderOf x = d} = Nat.card {x : H // orderOf x = d})
    (hstar : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : G, orderOf x ≠ q * r)
    (f : G ≃ H) (hfs : Intertwines f (s : ℤ)) (hft : Intertwines f (t : ℤ)) :
    AllPowerEquiv G H := by
  classical
  replace hfs : ∀ x, f (x ^ s) = f x ^ s := fun x => by
    have := hfs x; rwa [zpow_natCast, zpow_natCast] at this
  replace hft : ∀ x, f (x ^ t) = f x ^ t := fun x => by
    have := hft x; rwa [zpow_natCast, zpow_natCast] at this
  have gs : ∀ y, f.symm (y ^ s) = f.symm y ^ s := fun y => by
    apply f.injective; rw [hfs, f.apply_symm_apply, f.apply_symm_apply]
  have gt : ∀ y, f.symm (y ^ t) = f.symm y ^ t := fun y => by
    apply f.injective; rw [hft, f.apply_symm_apply, f.apply_symm_apply]
  have hstarH : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : H, orderOf x ≠ q * r := by
    intro q hq r hr hqr y hy
    have h1 : 0 < Nat.card {x : H // orderOf x = q * r} :=
      have : Nonempty {x : H // orderOf x = q * r} := ⟨⟨y, hy⟩⟩
      Nat.card_pos
    rw [← hcount] at h1
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 h1).1
    exact hstar q hq r hr hqr x hx
  have hf1 : f 1 = 1 := star_map_one hE hH f hfs hft
  set E := hub * ∏ q ∈ spokes, q with hEdef
  have hE0 : E ≠ 0 := (star_squarefree hE).ne_zero
  let ι := {q // q ∈ insert hub spokes}
  let p : ι → ℕ := Subtype.val
  have hp : ∀ i, (p i).Prime := fun i => by
    rcases Finset.mem_insert.1 i.2 with h | h
    · change (i : ℕ).Prime; rw [h]; exact hE.hub_prime
    · exact hE.spoke_prime _ h
  let u : ι → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, p j
  have hs : IsSplitting E p fun i => u i ^ (E * E.totient) := by
    refine isSplitting_pow hE0 hp (fun r hr hd => ?_) (fun i h => ?_) fun i l hl => ?_
    · refine ⟨⟨r, ?_⟩, rfl⟩
      exact Finset.mem_insert.2 (star_prime_dvd hE hr hd)
    · obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff (hp i).prime _).1 h
      exact Finset.ne_of_mem_erase hj (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).1 hd)).symm
    · exact Finset.dvd_prod_of_mem p (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  -- the primary parts consist of the elements of order `1` or `p i`
  have mem1 : ∀ i (x : Part G (u i ^ (E * E.totient))), (x : G) = 1 ∨ orderOf (x : G) = p i := by
    intro i x
    by_cases hx : (x : G) = 1
    · exact Or.inl hx
    · refine Or.inr (star_orderOf_eq hE hG (hp i) hx fun r hr hd => ?_)
      obtain ⟨n, hn⟩ := orderOf_part hs hG i x
      exact (Nat.prime_dvd_prime_iff_eq hr (hp i)).1 (hr.dvd_of_dvd_pow (hn ▸ hd))
  have mem1' : ∀ i (x : Part H (u i ^ (E * E.totient))), (x : H) = 1 ∨ orderOf (x : H) = p i := by
    intro i x
    by_cases hx : (x : H) = 1
    · exact Or.inl hx
    · refine Or.inr (star_orderOf_eq hE hH (hp i) hx fun r hr hd => ?_)
      obtain ⟨n, hn⟩ := orderOf_part hs hH i x
      exact (Nat.prime_dvd_prime_iff_eq hr (hp i)).1 (hr.dvd_of_dvd_pow (hn ▸ hd))
  have emod : ∀ i, u i ^ (E * E.totient) ≡ 1 [MOD p i] := by
    intro i
    have hd : p i ∣ E := by
      rcases Finset.mem_insert.1 i.2 with h | h
      · exact Dvd.intro _ (by rw [hEdef, ← h])
      · exact (Finset.dvd_prod_of_mem (fun q => q) h).mul_left hub
    have h1 := hs.sum.of_dvd hd
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : p i ∣ ∑ j ∈ Finset.univ.erase i, u j ^ (E * E.totient) :=
      Finset.dvd_sum fun j hj => hs.dvd j (p i) (hp i) hd fun h =>
        Finset.ne_of_mem_erase hj (Subtype.ext h).symm
    exact ((Nat.modEq_zero_iff_dvd.2 h2).add_left _).symm.trans h1
  have hcar : ∀ i (x : G), x ^ u i ^ (E * E.totient) = x ↔ f x ^ u i ^ (E * E.totient) = f x := by
    intro i x
    constructor
    · intro hx
      rcases mem1 i ⟨x, hx⟩ with h | h
      · have : x = 1 := h
        rw [this, hf1, one_pow]
      · have h2 := star_map_orderOf hE hH hstarH f hfs hft i.2 h
        have := pow_eq_pow_iff_modEq.2 ((emod i).of_dvd (Eq.dvd h2))
        rwa [pow_one] at this
    · intro hx
      rcases mem1' i ⟨f x, hx⟩ with h | h
      · have : x = 1 := f.injective (Eq.trans h hf1.symm)
        rw [this, one_pow]
      · have h2 := star_map_orderOf hE hG hstar f.symm gs gt i.2 h
        have h3 : orderOf x = p i := by simpa using h2
        have := pow_eq_pow_iff_modEq.2 ((emod i).of_dvd (Eq.dvd h3))
        rwa [pow_one] at this
  let h : ∀ i, Part G (u i ^ (E * E.totient)) ≃ Part H (u i ^ (E * E.totient)) := fun i =>
    f.subtypeEquiv fun x => hcar i x
  have hh : ∀ i x, (h i x : H) = f x := fun _ _ => rfl
  have ptriv : ∀ i (x : Part G (u i ^ (E * E.totient))), (x : G) ^ p i = 1 := fun i x => by
    rcases mem1 i x with h | h
    · rw [h, one_pow]
    · rw [← h, pow_orderOf_eq_one]
  have ptriv' : ∀ i (x : Part H (u i ^ (E * E.totient))), (x : H) ^ p i = 1 := fun i x => by
    rcases mem1' i x with h | h
    · rw [h, one_pow]
    · rw [← h, pow_orderOf_eq_one]
  have iterS := map_iterate f hfs
  have iterT := map_iterate f hft
  -- commutation between a spoke and the hub
  have hubcase : ∀ i j : ι, (i : ℕ) ∈ spokes → (j : ℕ) = hub →
      ∀ (x : Part G (u i ^ (E * E.totient))) (z : Part G (u j ^ (E * E.totient))),
      Commute (x : G) z ↔ Commute (h i x : H) (h j z) := by
    intro i j hi hj x z
    have hz := ptriv j z
    have hz' := ptriv' j (h j z)
    change (z : G) ^ (j : ℕ) = 1 at hz
    change (h j z : H) ^ (j : ℕ) = 1 at hz'
    rw [hj] at hz hz'
    rw [star_commute_iff hE hi (ptriv i x) hz, star_commute_iff hE hi (ptriv' i (h i x)) hz']
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨f y, by rw [← iterS, h1, hh], by rw [← iterT, h2, hh]⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨f.symm y, f.injective ?_, f.injective ?_⟩
      · rw [iterS, f.apply_symm_apply, h1, hh]
      · rw [iterT, f.apply_symm_apply, h2, hh]
  refine reconstruction hs hG hH (fun _ => 1) (fun i => Nat.coprime_one_left _) h (fun i x => ?_)
    (fun i x => ?_) fun i j hij x z => ?_
  · apply Part.ext
    rw [hh, Part.coe_smul, Part.coe_smul, mul_one, ptriv, ptriv', hf1]
  · rw [hh]
    rcases mem1 i x with h' | h'
    · rw [h', hf1, orderOf_one, orderOf_one]
    · rw [h', star_map_orderOf hE hH hstarH f hfs hft i.2 h']
  · rcases Finset.mem_insert.1 i.2 with hi | hi <;> rcases Finset.mem_insert.1 j.2 with hj | hj
    · exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    · have := hubcase j i hj hi z x
      exact ⟨fun c => (this.1 c.symm).symm, fun c => (this.2 c.symm).symm⟩
    · exact hubcase i j hi hj x z
    · have hne : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
      have hcop : (i : ℕ).Coprime j := (Nat.coprime_primes (hp i) (hp j)).2 hne
      rcases mem1 i x with hx | hx
      · rw [hh, hx, hf1]; exact ⟨fun _ => Commute.one_left _, fun _ => Commute.one_left _⟩
      rcases mem1 j z with hz | hz
      · rw [hh j z, hz, hf1]; exact ⟨fun _ => Commute.one_right _, fun _ => Commute.one_right _⟩
      have hx' : orderOf (h i x : H) = i := star_map_orderOf hE hH hstarH f hfs hft i.2 hx
      have hz' : orderOf (h j z : H) = j := star_map_orderOf hE hH hstarH f hfs hft j.2 hz
      constructor
      · intro hcm
        refine absurd ?_ (hstar i hi j hj hne (x * z))
        rw [hcm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz]; exact hcop), hx, hz]
      · intro hcm
        refine absurd ?_ (hstarH i hi j hj hne ((h i x : H) * h j z))
        rw [hcm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hz']; exact hcop), hx', hz']

end SpernerPowers
