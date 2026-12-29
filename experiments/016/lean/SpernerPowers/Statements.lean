import SpernerPowers.FlagCount
import SpernerPowers.StarExponents
import SpernerPowers.Deck

/-!
# The theorems of the paper

Each theorem below is stated in full and proved by the module named in its proof, so that the
statements can be read and compared with the paper in one place. The definitions used are in
`Definitions.lean` (`Intertwines`, `AllPowerEquiv`, `KWisePowerEquiv`, `ImplicationMonoid`),
`Flag.lean` (`CyclicPSubgroup`, `SubgroupsCommute`), `FlagCount.lean` (`PrimaryVertex`,
`commutationGraph`, `support`), `Compression.lean` (`spernerExponent`), `Star.lean`
(`StarExponents`) and `PowerSystem.lean` (`PowerSystem`, `PowerSystem.pow`).
-/

namespace SpernerPowers.Paper

open Finset

/-- **Theorem 1(a).** Unique primary decomposition. -/
theorem theorem_1a_decomposition {G : Type*} [Group G] [Finite G] (x : G) :
    ∃! y : (Nat.card G).primeFactors → G, (∀ p, ∃ n, orderOf (y p) = (p : ℕ) ^ n) ∧
      ∃ hc : ∀ p q, Commute (y p) (y q),
        Finset.univ.noncommProd y (fun p _ q _ _ => hc p q) = x :=
  primary_decomposition x

/-- **Theorem 1(a).** The support of an element is a clique, every clique occurs, and the number of
elements with a given support is the product of the numbers of generators. -/
theorem theorem_1a_fibres {G : Type*} [Group G] [Finite G] :
    (∀ x : G, (commutationGraph G).IsClique (support x)) ∧
    ∀ K : Finset (PrimaryVertex G), (commutationGraph G).IsClique (K : Set (PrimaryVertex G)) →
      (∃ x : G, support x = K) ∧
      Nat.card {x : G // support x = K} = ∏ C ∈ K, (Nat.card C.1).totient :=
  ⟨support_isClique, fun K hK => ⟨exists_support_eq K hK, card_support_eq K hK⟩⟩

open Classical in
/-- **Theorem 1(a).** The counting formula. -/
theorem theorem_1a_count {G : Type*} [Group G] [Finite G] [Fintype (PrimaryVertex G)] :
    Nat.card G = ∑ K ∈ Finset.univ.filter
      (fun K : Finset (PrimaryVertex G) => (commutationGraph G).IsClique (K : Set (PrimaryVertex G))),
      ∏ C ∈ K, (Nat.card C.1).totient :=
  card_eq_sum_cliques

/-- **Theorem 1(b).** All-power equivalence through cyclic subgroups of prime power order. -/
theorem theorem_1b {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] :
    AllPowerEquiv G H ↔ (Nat.card G).primeFactors = (Nat.card H).primeFactors ∧
      ∃ α : ∀ p : (Nat.card G).primeFactors, CyclicPSubgroup (p : ℕ) G ≃o CyclicPSubgroup (p : ℕ) H,
        ∀ p q : (Nat.card G).primeFactors, p ≠ q →
          ∀ (C : CyclicPSubgroup (p : ℕ) G) (D : CyclicPSubgroup (q : ℕ) G), C.1 ≠ ⊥ → D.1 ≠ ⊥ →
            (SubgroupsCommute C.1 D.1 ↔ SubgroupsCommute (α p C).1 (α q D).1) :=
  flag_characterisation

/-- **Theorem 2.** One bijection for the exponents built from pairwise incomparable non-empty sets
suffices. The prime divisors of `|H|` are those of `|G|`, since `f` is a bijection. -/
theorem theorem_2 {m k : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (A : Fin m → Finset (Fin k)) (hA : ∀ i j, i ≠ j → ¬ A i ⊆ A j) (hne : ∀ i, (A i).Nonempty)
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ r, r.Prime → r ∣ Nat.card G → ∃ i, r = p i)
    (f : G ≃ H) (hf : ∀ j, Intertwines f (spernerExponent p A j : ℤ)) : AllPowerEquiv G H :=
  sperner_compression p hp hinj A hA hne hG f hf

/-- **Theorem 2.** Such sets exist iff `m` is at most the middle binomial coefficient. -/
theorem theorem_2_sets {m k : ℕ} (hk : 1 ≤ k) :
    (∃ A : Fin m → Finset (Fin k), (∀ i j, i ≠ j → ¬ A i ⊆ A j) ∧ ∀ i, (A i).Nonempty) ↔
      m ≤ k.choose (k / 2) :=
  exists_sets_iff hk

/-- **Theorem 2, consequence.** -/
theorem theorem_2_kwise {k : ℕ} (hk : 1 ≤ k) {G H : Type*} [Group G] [Group H] [Finite G]
    [Finite H] (hcard : (Nat.card G).primeFactors.card ≤ k.choose (k / 2))
    (h : KWisePowerEquiv k G H) : AllPowerEquiv G H :=
  kwise_implies_allPower hk hcard h

/-- **Theorem 3.** Star-shaped commutation. -/
theorem theorem_3 {spokes : Finset ℕ} {hub s t : ℕ} (hE : StarExponents spokes hub s t)
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ^ (hub * ∏ q ∈ spokes, q) = 1) (hH : ∀ x : H, x ^ (hub * ∏ q ∈ spokes, q) = 1)
    (hcount : ∀ d, Nat.card {x : G // orderOf x = d} = Nat.card {x : H // orderOf x = d})
    (hstar : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : G, orderOf x ≠ q * r)
    (f : G ≃ H) (hfs : Intertwines f (s : ℤ)) (hft : Intertwines f (t : ℤ)) : AllPowerEquiv G H :=
  star_two_powers hE hG hH hcount hstar f hfs hft

/-- **Theorem 3.** Exponents with the required congruences exist. -/
theorem theorem_3_exponents (spokes : Finset ℕ) (hub : ℕ) (hsp : ∀ q ∈ spokes, q.Prime)
    (hhub : hub.Prime) (hnot : hub ∉ spokes) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ StarExponents spokes hub s t :=
  exists_starExponents spokes hub hsp hhub hnot

/-- **Theorem 3.** Agreement for single exponents implies equal numbers of elements of each order. -/
theorem theorem_3_orders {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (h : KWisePowerEquiv 1 G H) (d : ℕ) :
    Nat.card {x : G // orderOf x = d} = Nat.card {x : H // orderOf x = d} :=
  card_orderOf_eq h d

/-- **Theorem 3, consequence.** Agreement for pairs of exponents suffices. -/
theorem theorem_3_pairs {spokes : Finset ℕ} {hub : ℕ} (hsp : ∀ q ∈ spokes, q.Prime)
    (hhub : hub.Prime) (hnot : hub ∉ spokes) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : ∀ x : G, x ^ (hub * ∏ q ∈ spokes, q) = 1) (hH : ∀ x : H, x ^ (hub * ∏ q ∈ spokes, q) = 1)
    (hstar : ∀ q ∈ spokes, ∀ r ∈ spokes, q ≠ r → ∀ x : G, orderOf x ≠ q * r)
    (h : KWisePowerEquiv 2 G H) : AllPowerEquiv G H :=
  star_pairs hsp hhub hnot hG hH hstar h

/-- **Theorem 4(a).** -/
theorem theorem_4a {m k : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (∀ S : Finset ℤ, S.card = k → ∃ a b : Fin m, a ≠ b ∧ ∀ t ∈ S, t ∈ ImplicationMonoid (p a) (p b)) ↔
      k.choose (k / 2) < m :=
  implication_covering_iff p hp hinj

/-- **Theorem 4(a), three primes.** -/
theorem theorem_4a_cyclic (p₁ p₂ p₃ : ℕ) (s t : ℤ) :
    (s ∈ ImplicationMonoid p₁ p₂ ∧ t ∈ ImplicationMonoid p₁ p₂) ∨
    (s ∈ ImplicationMonoid p₂ p₃ ∧ t ∈ ImplicationMonoid p₂ p₃) ∨
    (s ∈ ImplicationMonoid p₃ p₁ ∧ t ∈ ImplicationMonoid p₃ p₁) :=
  three_cyclic_implication_covering p₁ p₂ p₃ s t

/-- **Theorem 4(b).** Separating abstract power systems above the threshold. -/
theorem theorem_4b {m k : ℕ} (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : k.choose (k / 2) < m) :
    ∃ (V W : Fin m → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Finite (W i))
      (Γ : SimpleGraph (Σ i, V i)) (Δ : SimpleGraph (Σ i, W i)),
      (∀ u v, Γ.Adj u v → u.1 ≠ v.1) ∧ (∀ u v, Δ.Adj u v → u.1 ≠ v.1) ∧
      Γ.CliqueFree 3 ∧ Δ.CliqueFree 3 ∧
      (∀ a b, a ≠ b → ∃ f : PowerSystem p Γ ≃ PowerSystem p Δ,
        ∀ t ∈ ImplicationMonoid (p a) (p b), ∀ x, f (PowerSystem.pow t x) = PowerSystem.pow t (f x)) ∧
      PowerSystem.KWisePowerEquiv k p Γ Δ ∧ ¬ PowerSystem.AllPowerEquiv p Γ Δ :=
  PowerSystem.exists_separating_systems p hp hinj hm
    (by have := Nat.choose_pos (Nat.div_le_self k 2); omega)

end SpernerPowers.Paper
