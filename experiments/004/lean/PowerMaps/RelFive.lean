import PowerMaps.Defs
import PowerMaps.Family

/-!
# `G m` and `H m` are `∼₅`-equivalent (target T3)

For every exponent `n : ℕ` an explicit bijection `F_n : G m → H m` with `F_n (x ^ n) = F_n x ^ n`
is given, following `code/explicit_bijections.py`:

* `n % 4 ≠ 2`: `F (x1, x2; q) = (x1, x2; β q)` with a fixed bijection `β : Q_G → Q_H`
  (`beta`, `betaEquiv`, `betaEquiv_pow`);
* `n % 4 = 2`: the map `F_even2` of the Python file (`evenEquiv`, `evenEquiv_pow`).  It depends
  on `(x1, x2)` only through the three Booleans `n x1 = 0`, `n x2 = 0`, `(x1, x2) = (0, 0)`,
  and it either keeps `(x1, x2)` or exchanges the two coordinates.  It is therefore described by
  two functions on finite types (`fq`: the new `Q`-part, `sw`: whether the coordinates are
  exchanged), and everything that has to be verified about them is a closed statement about
  `Q32 _` and Booleans, proved by `decide +kernel`.

Integer exponents are reduced to natural ones with `x ^ (4 m) = 1` (`Grp.zpow_eq_pow`).
No hypothesis on the parity of `m` is needed for `∼₅`; only `m ≠ 0`.
-/

namespace PowerMaps

open Q32 Grp

variable {v w : Variant} {m : ℕ}

/-- Universal statements over `Bool` are decided by checking both values. -/
instance (priority := high) decForallBool (P : Bool → Prop) [DecidablePred P] :
    Decidable (∀ b, P b) :=
  decidable_of_iff (P false ∧ P true)
    ⟨fun h b => by cases b; exacts [h.1, h.2], fun h => ⟨h _, h _⟩⟩

/-! ## Exponents `n` with `n % 4 ≠ 2` -/

namespace Q32

/-- `⌊i / 2⌋`. -/
def half (i : Fin 4) : Fin 2 := ⟨i.val / 2 % 2, Nat.mod_lt _ (by decide)⟩

/-- The bijection `β : Q_G → Q_H` (function `beta` of `code/explicit_bijections.py`). -/
def beta (q : Q32 Variant.G) : Q32 Variant.H :=
  if q.e = 0 then ⟨q.i, q.j1, q.j2, 0⟩
  else if q.i.val % 2 = 0 then
    if q.j2 = 0 then ⟨q.i, q.j1, 0, 1⟩ else ⟨dbl q.j1, half q.i, 1, 1⟩
  else if q.j2 = 0 then ⟨q.i, q.j1 + half q.i, 0, 1⟩
  else if q.i = 1 then (if q.j1 = 0 then ⟨1, 0, 1, 1⟩ else ⟨3, 1, 1, 1⟩)
  else (if q.j1 = 0 then ⟨1, 1, 1, 1⟩ else ⟨3, 0, 1, 1⟩)

/-- The inverse of `β`. -/
def betaInv (q : Q32 Variant.H) : Q32 Variant.G :=
  if q.e = 0 then ⟨q.i, q.j1, q.j2, 0⟩
  else if q.i.val % 2 = 0 then
    if q.j2 = 0 then ⟨q.i, q.j1, 0, 1⟩ else ⟨dbl q.j1, half q.i, 1, 1⟩
  else if q.j2 = 0 then ⟨q.i, q.j1 + half q.i, 0, 1⟩
  else if q.i = 1 then (if q.j1 = 0 then ⟨1, 0, 1, 1⟩ else ⟨3, 0, 1, 1⟩)
  else (if q.j1 = 0 then ⟨3, 1, 1, 1⟩ else ⟨1, 1, 1, 1⟩)

theorem betaInv_beta : ∀ q, betaInv (beta q) = q := by decide +kernel

theorem beta_betaInv : ∀ q, beta (betaInv q) = q := by decide +kernel

/-- `β` preserves the first sign. -/
theorem neg₁_beta : ∀ q, neg₁ (beta q) = neg₁ q := by decide +kernel

/-- `β` preserves the second sign. -/
theorem neg₂_beta : ∀ q, neg₂ (beta q) = neg₂ q := by decide +kernel

theorem beta_one : beta 1 = 1 := by decide +kernel

/-- `β` commutes with cubing, i.e. with inversion (`q⁴ = 1`). -/
theorem beta_pow_three : ∀ q, beta (q ^ 3) = beta q ^ 3 := by decide +kernel

end Q32

/-- The bijection `(x1, x2; q) ↦ (x1, x2; β q)` from `G m` to `H m`. -/
def betaEquiv (m : ℕ) : G m ≃ H m where
  toFun x := ⟨x.x1, x.x2, beta x.q⟩
  invFun y := ⟨y.x1, y.x2, betaInv y.q⟩
  left_inv x := Grp.ext rfl rfl (betaInv_beta x.q)
  right_inv y := Grp.ext rfl rfl (beta_betaInv y.q)

/-- `betaEquiv` commutes with the `n`-th power map whenever `n % 4 ≠ 2`. -/
theorem betaEquiv_pow (x : G m) (n : ℕ) (hn : n % 4 ≠ 2) :
    betaEquiv m (x ^ n) = betaEquiv m x ^ n := by
  rw [pow_eq, pow_eq]
  refine Grp.ext ?_ ?_ ?_
  · show ((Nc (neg₁ x.q) n : ℕ) : ZMod m) * x.x1 = ((Nc (neg₁ (beta x.q)) n : ℕ) : ZMod m) * x.x1
    rw [neg₁_beta]
  · show ((Nc (neg₂ x.q) n : ℕ) : ZMod m) * x.x2 = ((Nc (neg₂ (beta x.q)) n : ℕ) : ZMod m) * x.x2
    rw [neg₂_beta]
  · show beta (x.q ^ n) = beta x.q ^ n
    rw [Q32.pow_mod_four x.q, Q32.pow_mod_four (beta x.q)]
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h <;> rw [h]
    · rw [pow_zero, pow_zero, beta_one]
    · rw [pow_one, pow_one]
    · exact beta_pow_three _

/-! ## Exponents `n` with `n % 4 = 2` -/

/-- The flag "`n y = 0` in `ZMod m`". -/
def fl (n : ℕ) (y : ZMod m) : Bool := decide ((n : ZMod m) * y = 0)

/-- The flag "`(y1, y2) = (0, 0)`". -/
def zf (y1 y2 : ZMod m) : Bool := decide (y1 = 0) && decide (y2 = 0)

theorem zf_comm (y1 y2 : ZMod m) : zf y2 y1 = zf y1 y2 := Bool.and_comm _ _

/-- A map `Grp v m → Grp w m` which keeps or exchanges the two coordinates of the `A`-part
(according to `s`) and replaces the `Q`-part (according to `f`), both depending on `(x1, x2)` only
through the flags `p1 = (n x1 = 0)`, `p2 = (n x2 = 0)`, `z = ((x1, x2) = (0, 0))`. -/
def flagMap (m n : ℕ) (s : Q32 v → Bool → Bool → Bool) (f : Q32 v → Bool → Bool → Bool → Q32 w)
    (x : Grp v m) : Grp w m :=
  if s x.q (fl n x.x1) (fl n x.x2) then
    ⟨x.x2, x.x1, f x.q (fl n x.x1) (fl n x.x2) (zf x.x1 x.x2)⟩
  else
    ⟨x.x1, x.x2, f x.q (fl n x.x1) (fl n x.x2) (zf x.x1 x.x2)⟩

/-- Sufficient condition, on the level of the finite data, for `flagMap … s' f'` to be a left
inverse of `flagMap … s f`. -/
theorem flagMap_flagMap (m n : ℕ) (s : Q32 v → Bool → Bool → Bool)
    (f : Q32 v → Bool → Bool → Bool → Q32 w) (s' : Q32 w → Bool → Bool → Bool)
    (f' : Q32 w → Bool → Bool → Bool → Q32 v)
    (h : ∀ q p1 p2 z,
      (s q p1 p2 = true → s' (f q p1 p2 z) p2 p1 = true ∧ f' (f q p1 p2 z) p2 p1 z = q) ∧
      (s q p1 p2 = false → s' (f q p1 p2 z) p1 p2 = false ∧ f' (f q p1 p2 z) p1 p2 z = q))
    (x : Grp v m) : flagMap m n s' f' (flagMap m n s f x) = x := by
  obtain ⟨x1, x2, q⟩ := x
  have key := h q (fl n x1) (fl n x2) (zf x1 x2)
  cases hs : s q (fl n x1) (fl n x2)
  · obtain ⟨k1, k2⟩ := key.2 hs
    have e1 : flagMap m n s f ⟨x1, x2, q⟩ = ⟨x1, x2, f q (fl n x1) (fl n x2) (zf x1 x2)⟩ := by
      simp [flagMap, hs]
    rw [e1]
    simp [flagMap, k1, k2]
  · obtain ⟨k1, k2⟩ := key.1 hs
    have e1 : flagMap m n s f ⟨x1, x2, q⟩ = ⟨x2, x1, f q (fl n x1) (fl n x2) (zf x1 x2)⟩ := by
      simp [flagMap, hs]
    rw [e1]
    simp [flagMap, k1, k2, zf_comm x1 x2]

namespace Q32

/-- The `Q`-part of `F_even2` (`code/explicit_bijections.py`), as a function of the `Q`-part `q`
of the argument and of its flags `p1 = (n x1 = 0)`, `p2 = (n x2 = 0)`, `z = ((x1, x2) = (0, 0))`.
-/
def fq (q : Q32 Variant.G) (p1 p2 z : Bool) : Q32 Variant.H :=
  if q.e = 0 then
    if q.i.val % 2 = 0 then
      -- `q ∈ K`: exchange `z0 = c²` and `z1 = k1` above `(x1, x2) ≠ (0, 0)`
      if z then ⟨q.i, q.j1, q.j2, 0⟩
      else if q.i = 2 ∧ q.j1 = 0 ∧ q.j2 = 0 then ⟨0, 1, 0, 0⟩
      else if q.i = 0 ∧ q.j1 = 1 ∧ q.j2 = 0 then ⟨2, 0, 0, 0⟩
      else ⟨q.i, q.j1, q.j2, 0⟩
    else ⟨q.i, q.j1, q.j2, 0⟩
  else if q.i.val % 2 = 0 then
    -- type 1
    if q.j2 = 0 then ⟨q.i, q.j1, 0, 1⟩
    else if p1 then ⟨q.i + 1, q.j1, 0, 1⟩ else ⟨q.i, q.j1, 1, 1⟩
  else
    -- type 2
    if q.j2 = 0 then ⟨q.i, q.j1, 1, 1⟩
    else if p2 then ⟨q.i + 1, q.j1, 1, 1⟩ else ⟨q.i, q.j1, 0, 1⟩

/-- Whether `F_even2` exchanges the two coordinates of the `A`-part. -/
def sw (q : Q32 Variant.G) (p1 p2 : Bool) : Bool :=
  decide (q.e = 1) && decide (q.j2 = 1) && (if q.i.val % 2 = 0 then p1 else p2)

/-- The `Q`-part of the inverse of `F_even2`. -/
def fqInv (q : Q32 Variant.H) (p1 p2 z : Bool) : Q32 Variant.G :=
  if q.e = 0 then
    if q.i.val % 2 = 0 then
      if z then ⟨q.i, q.j1, q.j2, 0⟩
      else if q.i = 2 ∧ q.j1 = 0 ∧ q.j2 = 0 then ⟨0, 1, 0, 0⟩
      else if q.i = 0 ∧ q.j1 = 1 ∧ q.j2 = 0 then ⟨2, 0, 0, 0⟩
      else ⟨q.i, q.j1, q.j2, 0⟩
    else ⟨q.i, q.j1, q.j2, 0⟩
  else if q.i.val % 2 = 0 then
    if q.j2 = 0 then ⟨q.i, q.j1, 0, 1⟩
    else if p1 then ⟨q.i - 1, q.j1, 1, 1⟩ else ⟨q.i, q.j1, 1, 1⟩
  else
    if q.j2 = 1 then ⟨q.i, q.j1, 0, 1⟩
    else if p2 then ⟨q.i - 1, q.j1, 1, 1⟩ else ⟨q.i, q.j1, 1, 1⟩

/-- Whether the inverse of `F_even2` exchanges the two coordinates of the `A`-part. -/
def swInv (q : Q32 Variant.H) (p1 p2 : Bool) : Bool :=
  decide (q.e = 1) &&
    (if q.i.val % 2 = 0 then decide (q.j2 = 1) && p1 else decide (q.j2 = 0) && p2)

theorem fqInv_fq : ∀ q p1 p2 z,
    (sw q p1 p2 = true → swInv (fq q p1 p2 z) p2 p1 = true ∧ fqInv (fq q p1 p2 z) p2 p1 z = q) ∧
    (sw q p1 p2 = false →
      swInv (fq q p1 p2 z) p1 p2 = false ∧ fqInv (fq q p1 p2 z) p1 p2 z = q) := by
  decide +kernel

theorem fq_fqInv : ∀ q p1 p2 z,
    (swInv q p1 p2 = true → sw (fqInv q p1 p2 z) p2 p1 = true ∧ fq (fqInv q p1 p2 z) p2 p1 z = q) ∧
    (swInv q p1 p2 = false →
      sw (fqInv q p1 p2 z) p1 p2 = false ∧ fq (fqInv q p1 p2 z) p1 p2 z = q) := by
  decide +kernel

/-- Squares lie in the part of `Q_G` on which `F_even2` never exchanges coordinates. -/
theorem sw_sq : ∀ q b1 b2, sw (q ^ 2) b1 b2 = false := by decide +kernel

/-- Compatibility on the `Q`-parts: the square of the `Q`-part of `F_even2 x` is the `Q`-part of
`F_even2 (x ^ n)`.  The latter is computed from `q²` with the flag `z` of `x ^ n`, which is
`(s1 = -1 ∨ n x1 = 0) ∧ (s2 = -1 ∨ n x2 = 0)`; the flags `b1, b2` of `x ^ n` are irrelevant because
`q²` lies in the part of `Q_G` where `fq` ignores them. -/
theorem fq_sq : ∀ q p1 p2 z b1 b2,
    fq q p1 p2 z ^ 2 = fq (q ^ 2) b1 b2 ((neg₁ q || p1) && (neg₂ q || p2)) := by
  decide +kernel

/-- Where `F_even2` keeps the coordinates, it preserves both signs. -/
theorem neg_fq_of_not_sw : ∀ q p1 p2 z, sw q p1 p2 = false →
    neg₁ (fq q p1 p2 z) = neg₁ q ∧ neg₂ (fq q p1 p2 z) = neg₂ q := by
  decide +kernel

/-- Where `F_even2` exchanges the coordinates, the `A`-parts of the `n`-th powers (`n` even) of
the argument and of the value both vanish. -/
theorem neg_fq_of_sw : ∀ q p1 p2 z, sw q p1 p2 = true →
    (neg₁ (fq q p1 p2 z) || p2) = true ∧ (neg₂ (fq q p1 p2 z) || p1) = true ∧
    (neg₁ q || p1) = true ∧ (neg₂ q || p2) = true := by
  decide +kernel

end Q32

/-- The bijection `F_even2 : G m → H m` attached to the exponent `n` (used for `n % 4 = 2`). -/
def evenEquiv (m n : ℕ) : G m ≃ H m where
  toFun := flagMap m n sw fq
  invFun := flagMap m n swInv fqInv
  left_inv := flagMap_flagMap m n sw fq swInv fqInv fqInv_fq
  right_inv := flagMap_flagMap m n swInv fqInv sw fq fq_fqInv

/-- The `A`-coordinate of an even power: `0` if the sign is `-1`, the multiple otherwise. -/
def ev (b : Bool) (y : ZMod m) : ZMod m := if b then 0 else y

theorem ev_eq_zero {b : Bool} {y : ZMod m} (h : (b || decide (y = 0)) = true) : ev b y = 0 := by
  cases b
  · simpa [ev] using h
  · rfl

theorem decide_ev_eq_zero (b : Bool) (y : ZMod m) :
    decide (ev b y = 0) = (b || decide (y = 0)) := by
  cases b <;> simp [ev]

/-- The power formula for exponents `n ≡ 2 (mod 4)`:
`(x1, x2; q) ^ n = (0 or n x1, 0 or n x2; q²)`. -/
theorem Grp.pow_of_mod_four_eq_two (x : Grp v m) {n : ℕ} (hn : n % 4 = 2) :
    x ^ n = ⟨ev (neg₁ x.q) ((n : ZMod m) * x.x1), ev (neg₂ x.q) ((n : ZMod m) * x.x2), x.q ^ 2⟩ := by
  have h2 : n % 2 = 0 := by omega
  have hN : ∀ (b : Bool) (y : ZMod m), ((Nc b n : ℕ) : ZMod m) * y = ev b ((n : ZMod m) * y) := by
    intro b y
    cases b <;> simp [Nc, ev, h2]
  rw [pow_eq, hN, hN, Q32.pow_mod_four, hn]

/-- `F_even2` commutes with the `n`-th power map whenever `n % 4 = 2`. -/
theorem evenEquiv_pow (x : G m) {n : ℕ} (hn : n % 4 = 2) :
    evenEquiv m n (x ^ n) = evenEquiv m n x ^ n := by
  obtain ⟨x1, x2, q⟩ := x
  show flagMap m n sw fq ((⟨x1, x2, q⟩ : G m) ^ n) = flagMap m n sw fq ⟨x1, x2, q⟩ ^ n
  -- the left-hand side
  have hL : flagMap m n sw fq ((⟨x1, x2, q⟩ : G m) ^ n)
      = ⟨ev (neg₁ q) ((n : ZMod m) * x1), ev (neg₂ q) ((n : ZMod m) * x2),
          fq q (fl n x1) (fl n x2) (zf x1 x2) ^ 2⟩ := by
    rw [pow_of_mod_four_eq_two _ hn]
    have hz : zf (ev (neg₁ q) ((n : ZMod m) * x1)) (ev (neg₂ q) ((n : ZMod m) * x2))
        = ((neg₁ q || fl n x1) && (neg₂ q || fl n x2)) := by
      simp only [zf, fl, decide_ev_eq_zero]
    simp only [flagMap, sw_sq, hz, Bool.false_eq_true, if_false]
    rw [← fq_sq]
  rw [hL]
  cases hs : sw q (fl n x1) (fl n x2)
  · -- coordinates kept
    obtain ⟨e1, e2⟩ := neg_fq_of_not_sw q (fl n x1) (fl n x2) (zf x1 x2) hs
    have hR : flagMap m n sw fq (⟨x1, x2, q⟩ : G m)
        = ⟨x1, x2, fq q (fl n x1) (fl n x2) (zf x1 x2)⟩ := by
      simp [flagMap, hs]
    rw [hR, pow_of_mod_four_eq_two _ hn]
    refine Grp.ext ?_ ?_ rfl
    · show ev (neg₁ q) ((n : ZMod m) * x1)
        = ev (neg₁ (fq q (fl n x1) (fl n x2) (zf x1 x2))) ((n : ZMod m) * x1)
      rw [e1]
    · show ev (neg₂ q) ((n : ZMod m) * x2)
        = ev (neg₂ (fq q (fl n x1) (fl n x2) (zf x1 x2))) ((n : ZMod m) * x2)
      rw [e2]
  · -- coordinates exchanged: both `A`-parts vanish
    obtain ⟨e1, e2, e3, e4⟩ := neg_fq_of_sw q (fl n x1) (fl n x2) (zf x1 x2) hs
    have hR : flagMap m n sw fq (⟨x1, x2, q⟩ : G m)
        = ⟨x2, x1, fq q (fl n x1) (fl n x2) (zf x1 x2)⟩ := by
      simp [flagMap, hs]
    rw [hR, pow_of_mod_four_eq_two _ hn]
    refine Grp.ext ?_ ?_ rfl
    · show ev (neg₁ q) ((n : ZMod m) * x1)
        = ev (neg₁ (fq q (fl n x1) (fl n x2) (zf x1 x2))) ((n : ZMod m) * x2)
      rw [ev_eq_zero e3, ev_eq_zero e1]
    · show ev (neg₂ q) ((n : ZMod m) * x2)
        = ev (neg₂ (fq q (fl n x1) (fl n x2) (zf x1 x2))) ((n : ZMod m) * x1)
      rw [ev_eq_zero e4, ev_eq_zero e2]

/-! ## Conclusion -/

/-- For every natural exponent there is a bijection `G m → H m` commuting with that power. -/
theorem exists_equiv_pow (m n : ℕ) : ∃ f : G m ≃ H m, ∀ g : G m, f (g ^ n) = f g ^ n := by
  by_cases hn : n % 4 = 2
  · exact ⟨evenEquiv m n, fun g => evenEquiv_pow g hn⟩
  · exact ⟨betaEquiv m, fun g => betaEquiv_pow g n hn⟩

/-- `∼₅` holds for every `m ≠ 0` (oddness is not needed). -/
theorem rel₅_of_ne_zero (hm : m ≠ 0) : Rel₅ (G m) (H m) := by
  rw [rel₅_iff_forall_equiv_zpow]
  intro t
  obtain ⟨f, hf⟩ := exists_equiv_pow m (t % ((4 * m : ℕ) : ℤ)).toNat
  refine ⟨f, fun g => ?_⟩
  rw [zpow_eq_pow hm, zpow_eq_pow hm, hf]

/-- **T3.**  For odd `m` the groups `G m` and `H m` are related by `∼₅`: for every `t : ℤ` the
functional digraphs of `g ↦ g ^ t` on `G m` and on `H m` are isomorphic. -/
theorem rel₅ (hm : Odd m) : Rel₅ (G m) (H m) := by
  obtain ⟨k, rfl⟩ := hm
  exact rel₅_of_ne_zero (by omega)

end PowerMaps
