/-
Definitions for the classification of the graphs of Möbius transformations (Lemma 4.6 and
Proposition 4.7 of the note).
-/
import Mathlib

set_option autoImplicit false

open Polynomial
open scoped ComplexConjugate OnePoint

namespace CrossDist

/-- Order at the point `c` of the projective line of the rational function `p / q` (for non-zero
polynomials `p`, `q`, not necessarily coprime): the difference of the root multiplicities at a
finite point, and `deg q - deg p` at infinity. -/
noncomputable def ordP1 (p q : ℂ[X]) : OnePoint ℂ → ℤ
  | ∞ => (q.natDegree : ℤ) - p.natDegree
  | (c : ℂ) => (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c

/-- An invertible matrix `(α β; γ δ)`, standing for the Möbius transformation
`z ↦ (α z + β) / (γ z + δ)`. -/
structure Mob where
  α : ℂ
  β : ℂ
  γ : ℂ
  δ : ℂ
  det_ne_zero : α * δ - β * γ ≠ 0

/-- Two matrices define the same Möbius transformation. -/
def Mob.Proportional (M N : Mob) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ N.α = c * M.α ∧ N.β = c * M.β ∧ N.γ = c * M.γ ∧ N.δ = c * M.δ

section anchors

variable {n : ℕ} (a : Fin n → ℂ)

/-- Numerator, in the coordinate `z`, of the restriction of the function
`f_i = (z - a_i) (w - conj a_i)` to the graph `w = M z`:
`(z - a_i) ((α - conj a_i γ) z + (β - conj a_i δ))`. -/
noncomputable def numF (M : Mob) (i : Fin n) : ℂ[X] :=
  (X - C (a i)) * (C (M.α - conj (a i) * M.γ) * X + C (M.β - conj (a i) * M.δ))

/-- Its denominator `γ z + δ`. -/
noncomputable def denF (M : Mob) : ℂ[X] := C M.γ * X + C M.δ

/-- The set `Σ` of the note for the graph of `M`: the points of the projective line (with
coordinate `z`) at which at least one of the functions `f_i` has odd order. -/
def oddSet (M : Mob) : Set (OnePoint ℂ) :=
  {c | ∃ i, Odd (ordP1 (numF a M i) (denF M) c)}

/-- `M a_i = conj a_i`, that is, the graph of `M` passes through the point `(a_i, conj a_i)`. -/
def Fixes (M : Mob) (i : Fin n) : Prop :=
  M.α * a i + M.β = conj (a i) * (M.γ * a i + M.δ)

end anchors

/-- A line or a circle of the Euclidean plane, identified with `ℂ`: the set of all `ζ` with
`c₃ |ζ|² + 2 Re (conj B · ζ) + c₀ = 0`, where `c₃`, `c₀` are real and `c₃ c₀ < |B|²`.  It is a
line if `c₃ = 0`, and the circle with centre `-B / c₃` and radius `√(|B|² - c₃ c₀) / |c₃|`
otherwise.  With `B = (c₁ + i c₂) / 2` the equation reads
`c₃ (x² + y²) + c₁ x + c₂ y + c₀ = 0`. -/
structure LineOrCircle where
  c₃ : ℝ
  c₀ : ℝ
  B : ℂ
  nondeg : c₃ * c₀ < Complex.normSq B

namespace LineOrCircle

variable (Γ : LineOrCircle)

/-- The points of the line or circle. -/
def carrier : Set ℂ :=
  {ζ | Γ.c₃ * Complex.normSq ζ + 2 * (conj Γ.B * ζ).re + Γ.c₀ = 0}

/-- The reflection in the line, respectively the inversion in the circle (with the junk value
`0 / 0 = 0` at the centre of a circle). -/
noncomputable def sigma (ζ : ℂ) : ℂ :=
  -(Γ.B * conj ζ + Γ.c₀) / (Γ.c₃ * conj ζ + conj Γ.B)

/-- The centre of the circle (meaningful if `c₃ ≠ 0`). -/
noncomputable def centre : ℂ := -Γ.B / Γ.c₃

/-- Definition 1.1 of the note: the set `A` is *adapted* to the line `Γ` if all its points
outside `Γ` belong to two pairs of mirror images, and to the circle `Γ` if all its points outside
`Γ` are the centre or belong to one pair of inverse points. -/
def Adapted (A : Set ℂ) : Prop :=
  (Γ.c₃ = 0 ∧ ∃ p q : ℂ, A \ Γ.carrier ⊆ {p, Γ.sigma p, q, Γ.sigma q}) ∨
  (Γ.c₃ ≠ 0 ∧ ∃ p : ℂ, p ≠ Γ.centre ∧ A \ Γ.carrier ⊆ {Γ.centre, p, Γ.sigma p})

theorem det_ne_zero : -conj Γ.B * Γ.B - -(Γ.c₀ : ℂ) * (Γ.c₃ : ℂ) ≠ 0 := by
  have h := Γ.nondeg
  have hB : conj Γ.B * Γ.B = ((Complex.normSq Γ.B : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  intro h0
  have h1 : (((Γ.c₃ * Γ.c₀ - Complex.normSq Γ.B : ℝ)) : ℂ) = 0 := by
    push_cast
    linear_combination h0 + hB
  have h2 : Γ.c₃ * Γ.c₀ - Complex.normSq Γ.B = 0 := by exact_mod_cast h1
  linarith

/-- The Möbius transformation `M_Γ` with `M_Γ ζ = conj ζ` for `ζ ∈ Γ`:
`M_Γ z = -(conj B · z + c₀) / (c₃ z + B)`.  The equation of `Γ` in the coordinates
`z = x + i y`, `w = x - i y` is `w = M_Γ z`. -/
noncomputable def toMob : Mob :=
  ⟨-conj Γ.B, -(Γ.c₀ : ℂ), (Γ.c₃ : ℂ), Γ.B, Γ.det_ne_zero⟩

end LineOrCircle

end CrossDist

