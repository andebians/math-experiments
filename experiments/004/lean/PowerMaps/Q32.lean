import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases

/-!
# The two groups of order 32

`Q32 Variant.G` and `Q32 Variant.H` are the two groups `Q_G`, `Q_H` of order 32 used to build the
family:
`K3 = ⟨c⟩ × ⟨k1⟩ × ⟨k2⟩ ≅ C4 × C2 × C2` extended by an involution `τ`, with

* variant `G`: `τ c τ = c k1`, `τ k1 τ = k1`, `τ k2 τ = k2 c²`,
* variant `H`: `τ c τ = c`, `τ k1 τ = k1`, `τ k2 τ = k2 k1`.

An element `c^i k1^j1 k2^j2 τ^e` is stored as its coordinate vector `(i, j1, j2, e)` in
`Fin 4 × Fin 2 × Fin 2 × Fin 2`, and `(κ, e) (κ', e') = (κ + τ^e(κ'), e + e')` with
`τ_G (i, j1, j2) = (i + 2 j2, j1 + i, j2)` and `τ_H (i, j1, j2) = (i, j1 + j2, j2)`; this is the
multiplication `mulQ` of `code/family_a.py`.

All statements about these two finite groups are proved by evaluating a Boolean in the kernel
(`decide +kernel`, through the instance `Q32.decForall` which enumerates the 32 elements).
No compiler-backed evaluation is used anywhere.
-/

namespace PowerMaps

/-- The two variants of the construction. -/
inductive Variant
  | G
  | H
  deriving DecidableEq

/-- Coordinates `(i, j1, j2, e)` of the element `c^i k1^j1 k2^j2 τ^e` of the group of order 32
(variant `v`). -/
@[ext]
structure Q32 (v : Variant) where
  /-- exponent of `c` (mod 4) -/
  i : Fin 4
  /-- exponent of `k1` (mod 2) -/
  j1 : Fin 2
  /-- exponent of `k2` (mod 2) -/
  j2 : Fin 2
  /-- exponent of `τ` (mod 2) -/
  e : Fin 2
  deriving DecidableEq

namespace Q32

variable {v : Variant}

/-- `2 j` as an element of `Fin 4`. -/
def dbl (j : Fin 2) : Fin 4 := ⟨(2 * j.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- `i mod 2`. -/
def par (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The automorphism `τ` of `K3` in coordinates: `τ_G (i, j1, j2) = (i + 2 j2, j1 + i, j2)` and
`τ_H (i, j1, j2) = (i, j1 + j2, j2)`. -/
def tw : Variant → Fin 4 × Fin 2 × Fin 2 → Fin 4 × Fin 2 × Fin 2
  | .G, (i, j1, j2) => (i + dbl j2, j1 + par i, j2)
  | .H, (i, j1, j2) => (i, j1 + j2, j2)

/-- `τ^e` applied to a coordinate vector of `K3`. -/
def twPow (v : Variant) (e : Fin 2) (k : Fin 4 × Fin 2 × Fin 2) : Fin 4 × Fin 2 × Fin 2 :=
  if e = 0 then k else tw v k

/-- Multiplication `(κ, e) (κ', e') = (κ + τ^e(κ'), e + e')`. -/
protected def mul (q r : Q32 v) : Q32 v :=
  let k := twPow v q.e (r.i, r.j1, r.j2)
  ⟨q.i + k.1, q.j1 + k.2.1, q.j2 + k.2.2, q.e + r.e⟩

/-- Inverse `(κ, e)⁻¹ = (τ^e(-κ), e)`. -/
protected def inv (q : Q32 v) : Q32 v :=
  let k := twPow v q.e (-q.i, -q.j1, -q.j2)
  ⟨k.1, k.2.1, k.2.2, q.e⟩

instance : Mul (Q32 v) := ⟨Q32.mul⟩
instance : One (Q32 v) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inv (Q32 v) := ⟨Q32.inv⟩

/-- The list of all 32 elements. -/
def all (v : Variant) : List (Q32 v) :=
  [0, 1, 2, 3].flatMap fun i => [0, 1].flatMap fun j1 => [0, 1].flatMap fun j2 =>
    [0, 1].map fun e => ⟨i, j1, j2, e⟩

theorem mem_all (q : Q32 v) : q ∈ all v := by
  obtain ⟨i, j1, j2, e⟩ := q
  cases v <;> fin_cases i <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases e <;> decide

theorem forall_iff (P : Q32 v → Prop) [DecidablePred P] :
    (∀ q, P q) ↔ (all v).all (fun q => decide (P q)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h q _
    exact decide_eq_true (h q)
  · intro h q
    exact of_decide_eq_true (h q (mem_all q))

/-- Universal statements over `Q32 v` are decided by running through the list `all v`. -/
instance (priority := high) decForall (P : Q32 v → Prop) [DecidablePred P] :
    Decidable (∀ q, P q) :=
  decidable_of_iff _ (forall_iff P).symm

theorem mul_assoc_aux : ∀ v : Variant, ∀ a b c : Q32 v, a * b * c = a * (b * c) := by
  intro v; cases v <;> decide +kernel

theorem one_mul_aux : ∀ v : Variant, ∀ a : Q32 v, 1 * a = a := by
  intro v; cases v <;> decide +kernel

theorem mul_one_aux : ∀ v : Variant, ∀ a : Q32 v, a * 1 = a := by
  intro v; cases v <;> decide +kernel

theorem inv_mul_aux : ∀ v : Variant, ∀ a : Q32 v, a⁻¹ * a = 1 := by
  intro v; cases v <;> decide +kernel

instance : Group (Q32 v) where
  mul_assoc := mul_assoc_aux v
  one_mul := one_mul_aux v
  mul_one := mul_one_aux v
  inv_mul_cancel := inv_mul_aux v

/-! ### Order -/

/-- The coordinate bijection with `Fin 4 × Fin 2 × Fin 2 × Fin 2`. -/
def equivProd : Q32 v ≃ Fin 4 × Fin 2 × Fin 2 × Fin 2 where
  toFun q := (q.i, q.j1, q.j2, q.e)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Q32 v) := Fintype.ofEquiv _ equivProd.symm

/-- Both groups have order 32. -/
theorem card : Fintype.card (Q32 v) = 32 := by
  rw [Fintype.card_congr equivProd]
  simp

/-! ### The sign characters

`q = (i, j1, j2, e)` acts on `A = ZMod m × ZMod m` by `(x1, x2) ↦ ((-1)^i x1, (-1)^(i+e) x2)`.
The two signs are recorded as Booleans: `neg₁ q = true` iff the first sign is `-1` (iff `i` is
odd), `neg₂ q = true` iff the second sign is `-1` (iff `i + e` is odd). -/

/-- `true` iff `q` acts by `-1` on the first coordinate of `A` (iff `i` is odd). -/
def neg₁ (q : Q32 v) : Bool := q.i.val % 2 == 1

/-- `true` iff `q` acts by `-1` on the second coordinate of `A` (iff `i + e` is odd). -/
def neg₂ (q : Q32 v) : Bool := (q.i.val + q.e.val) % 2 == 1

theorem neg₁_mul_aux : ∀ v : Variant, ∀ q r : Q32 v, neg₁ (q * r) = xor (neg₁ q) (neg₁ r) := by
  intro v; cases v <;> decide +kernel

theorem neg₂_mul_aux : ∀ v : Variant, ∀ q r : Q32 v, neg₂ (q * r) = xor (neg₂ q) (neg₂ r) := by
  intro v; cases v <;> decide +kernel

/-- The first sign is multiplicative. -/
theorem neg₁_mul (q r : Q32 v) : neg₁ (q * r) = xor (neg₁ q) (neg₁ r) := neg₁_mul_aux v q r

/-- The second sign is multiplicative. -/
theorem neg₂_mul (q r : Q32 v) : neg₂ (q * r) = xor (neg₂ q) (neg₂ r) := neg₂_mul_aux v q r

@[simp] theorem neg₁_one : neg₁ (1 : Q32 v) = false := rfl

@[simp] theorem neg₂_one : neg₂ (1 : Q32 v) = false := rfl

theorem neg₁_inv_aux : ∀ v : Variant, ∀ q : Q32 v, neg₁ q⁻¹ = neg₁ q := by
  intro v; cases v <;> decide +kernel

theorem neg₂_inv_aux : ∀ v : Variant, ∀ q : Q32 v, neg₂ q⁻¹ = neg₂ q := by
  intro v; cases v <;> decide +kernel

@[simp] theorem neg₁_inv (q : Q32 v) : neg₁ q⁻¹ = neg₁ q := neg₁_inv_aux v q

@[simp] theorem neg₂_inv (q : Q32 v) : neg₂ q⁻¹ = neg₂ q := neg₂_inv_aux v q

theorem neg₁_pow (q : Q32 v) (n : ℕ) : neg₁ (q ^ n) = (neg₁ q && decide (n % 2 = 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, neg₁_mul, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      cases neg₁ q <;> simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      cases neg₁ q <;> simp [h, h']

theorem neg₂_pow (q : Q32 v) (n : ℕ) : neg₂ (q ^ n) = (neg₂ q && decide (n % 2 = 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, neg₂_mul, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      cases neg₂ q <;> simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      cases neg₂ q <;> simp [h, h']

theorem pow_four_aux : ∀ v : Variant, ∀ q : Q32 v, q ^ 4 = 1 := by
  intro v; cases v <;> decide +kernel

/-- Both groups of order 32 have exponent dividing 4. -/
theorem pow_four (q : Q32 v) : q ^ 4 = 1 := pow_four_aux v q

/-- Powers only depend on the exponent mod 4. -/
theorem pow_mod_four (q : Q32 v) (n : ℕ) : q ^ n = q ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, pow_four, one_pow, one_mul]

/-- An element whose `m`-th power is trivial, `m` odd, is trivial. -/
theorem eq_one_of_pow_odd {m : ℕ} (hm : Odd m) {q : Q32 v} (h : q ^ m = 1) : q = 1 := by
  have h2 : q ^ Nat.gcd m 4 = 1 := pow_gcd_eq_one.mpr ⟨h, pow_four q⟩
  have h3 : Nat.gcd m 4 = 1 := by
    have : Nat.Coprime m (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hm)
    simpa using this
  rwa [h3, pow_one] at h2

end Q32

end PowerMaps
