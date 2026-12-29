import SpernerPowers.Definitions
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Tauto

namespace SpernerPowers

theorem one_mem_implicationMonoid (pa pb : ℕ) (hpa : pa ≠ 1) :
    (1 : ℤ) ∈ ImplicationMonoid pa pb := by
  intro hdiv
  have h1 : pa = 1 := Int.natCast_dvd_natCast.mp (by simpa using hdiv) |> Nat.eq_one_of_dvd_one
  exact False.elim (hpa h1)

theorem mul_mem_implicationMonoid {pa pb : ℕ} (hpa : Nat.Prime pa)
    {s t : ℤ} (hs : s ∈ ImplicationMonoid pa pb) (ht : t ∈ ImplicationMonoid pa pb) :
    s * t ∈ ImplicationMonoid pa pb := by
  intro hdiv
  have hp : Prime (pa : ℤ) := Nat.prime_iff_prime_int.mp hpa
  rcases hp.dvd_or_dvd hdiv with hds | hdt
  · exact dvd_mul_of_dvd_left (hs hds) t
  · exact dvd_mul_of_dvd_right (ht hdt) s

theorem divSignature_subset_iff {m k : ℕ} (primes : Fin m → ℕ) (S : Fin k → ℤ) (a b : Fin m) :
    DivSignature primes S a ⊆ DivSignature primes S b ↔
      ∀ j : Fin k, S j ∈ ImplicationMonoid (primes a) (primes b) := by
  constructor
  · intro hsub j hda
    have hj : j ∈ DivSignature primes S a := by
      simp [DivSignature, hda]
    have hjb := hsub hj
    simpa [DivSignature] using hjb
  · intro hall j hj
    have hda : ((primes a : ℤ) ∣ S j) := by
      simpa [DivSignature] using hj
    have hdb : ((primes b : ℤ) ∣ S j) := hall j hda
    simp [DivSignature, hdb]

/-- **Sperner Implication-Monoid Covering Theorem** (Theorem 4(a), sufficiency).
Whenever `k.choose (k / 2) < m`, every `k`-tuple `S : Fin k → ℤ` lies entirely inside at least
one directed prime-divisibility implication monoid `M_{a -> b}` with `a ≠ b`. -/
theorem sperner_implication_covering {m k : ℕ} (primes : Fin m → ℕ)
    (hm : k.choose (k / 2) < m) (S : Fin k → ℤ) :
    ∃ a b : Fin m, a ≠ b ∧ ∀ j : Fin k, S j ∈ ImplicationMonoid (primes a) (primes b) := by
  classical
  by_contra hnone
  push Not at hnone
  let sig : Fin m → Finset (Fin k) := DivSignature primes S
  have hinj : Function.Injective sig := by
    intro a b hab
    by_contra hne
    have hsub : sig a ⊆ sig b := by rw [hab]
    have hall := (divSignature_subset_iff primes S a b).mp hsub
    obtain ⟨j, hj⟩ := hnone a b hne
    exact hj (hall j)
  -- Simpler direct contradiction via image cardinality and `IsAntichain.sperner`:
  let 𝒜 : Finset (Finset (Fin k)) := Finset.univ.image sig
  have hcard : 𝒜.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin k))) := by
    intro x hx y hy hxy hsub
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hxy (by rw [h])
    obtain ⟨j, hj⟩ := hnone a b hab
    have hall := (divSignature_subset_iff primes S a b).mp hsub
    exact hj (hall j)
  have hsperner := hanti.sperner
  rw [Fintype.card_fin, hcard] at hsperner
  exact Nat.not_lt_of_ge hsperner hm

/-- **Three-Cyclic Covering Lemma** (Theorem 4(a) at `k = 2, m = 3`).
For any three primes `p₁, p₂, p₃` and any two integers `s, t`, the pair `{s, t}` is contained
in at least one of the three cyclic implication monoids `M_{1->2}`, `M_{2->3}`, or `M_{3->1}`. -/
theorem three_cyclic_implication_covering (p₁ p₂ p₃ : ℕ) (s t : ℤ) :
    (s ∈ ImplicationMonoid p₁ p₂ ∧ t ∈ ImplicationMonoid p₁ p₂) ∨
    (s ∈ ImplicationMonoid p₂ p₃ ∧ t ∈ ImplicationMonoid p₂ p₃) ∨
    (s ∈ ImplicationMonoid p₃ p₁ ∧ t ∈ ImplicationMonoid p₃ p₁) := by
  unfold ImplicationMonoid
  simp only [Set.mem_ofPred_eq]
  by_cases h1s : ((p₁ : ℤ) ∣ s) <;>
  by_cases h2s : ((p₂ : ℤ) ∣ s) <;>
  by_cases h3s : ((p₃ : ℤ) ∣ s) <;>
  by_cases h1t : ((p₁ : ℤ) ∣ t) <;>
  by_cases h2t : ((p₂ : ℤ) ∣ t) <;>
  by_cases h3t : ((p₃ : ℤ) ∣ t) <;>
  tauto

/-- **Unit-Shift Primary Conjugation Identity** (key step of Theorem 2).
In any group `G`, for `h ≥ 1`, raising `x ^ (p * w)` to `w ^ (h - 1)` equals raising `x ^ (w ^ h)`
to `p`. Consequently `τ(x) = x ^ (w ^ h)` on elements of order `p ^ h` conjugates `x ↦ x ^ (p * w)`
to the pure prime power `x ↦ x ^ p`. -/
theorem pow_unit_shift_eq {G : Type*} [Group G] (x : G) (p w h : ℕ) (hh : 1 ≤ h) :
    (x ^ (p * w)) ^ (w ^ (h - 1)) = (x ^ (w ^ h)) ^ p := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  calc
    p * w * w ^ (h - 1) = p * (w * w ^ (h - 1)) := by rw [Nat.mul_assoc]
    _ = p * w ^ h := by
      congr 1
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hh) with ⟨n, rfl⟩
      simp [pow_succ']
    _ = w ^ h * p := Nat.mul_comm p (w ^ h)

end SpernerPowers
