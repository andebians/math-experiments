import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Defs

namespace SpernerPowers

/-- The prime-divisibility implication monoid `M_{a -> b} = {t in Z : p_a | t -> p_b | t}`. -/
def ImplicationMonoid (pa pb : ℕ) : Set ℤ :=
  {t : ℤ | (pa : ℤ) ∣ t → (pb : ℤ) ∣ t}

/-- For `m` primes and a `k`-tuple `S : Fin k → ℤ`, the divisibility signature of prime `i`
is the finset of coordinates `j : Fin k` where `primes i` divides `S j`. -/
def DivSignature {m k : ℕ} (primes : Fin m → ℕ) (S : Fin k → ℤ) (i : Fin m) : Finset (Fin k) :=
  Finset.univ.filter (fun j => ((primes i : ℤ) ∣ S j))

/-- A map `f : G → H` intertwines the integer power `t` if `f (x ^ t) = (f x) ^ t` for all `x`. -/
def Intertwines {G H : Type*} [Group G] [Group H] (f : G → H) (t : ℤ) : Prop :=
  ∀ x : G, f (x ^ t) = (f x) ^ t

/-- All-power equivalence `G ~_2 H`: a single bijection intertwines every integer power. -/
def AllPowerEquiv (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ f : G ≃ H, ∀ t : ℤ, Intertwines f t

/-- `k`-wise power equivalence `G ~_5^(k) H`: every `k`-tuple of integer powers admits a
common intertwining bijection. -/
def KWisePowerEquiv (k : ℕ) (G H : Type*) [Group G] [Group H] : Prop :=
  ∀ S : Fin k → ℤ, ∃ f : G ≃ H, ∀ j : Fin k, Intertwines f (S j)

end SpernerPowers
