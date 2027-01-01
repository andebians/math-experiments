import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Curves of genus at most one on distance varieties: the definitions

Every definition needed to read the main theorems. Nothing here depends on the proofs.
The Euclidean plane is `ℂ`; the anchor `P i` has the real coordinates `(P i).re` and `(P i).im`.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate

namespace DistanceCurves

/-! ## The genus of a function field -/

section Genus
variable (K : Type) [Field K] [Algebra ℂ K]

/-- The differentials `∑ fᵢ dgᵢ` of `K` with all `fᵢ` and `gᵢ` in the valuation ring `O`. -/
def regularAt (O : ValuationSubring K) : Submodule O.toSubring (Ω[K⁄ℂ]) :=
  Submodule.span O.toSubring (KaehlerDifferential.D ℂ K '' (O : Set K))

/-- The differentials of the first kind: those regular at every valuation ring of `K` that
contains the constants. -/
def firstKind : Submodule ℂ (Ω[K⁄ℂ]) where
  carrier := {ω | ∀ O : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ O) → ω ∈ regularAt K O}
  zero_mem' O _ := (regularAt K O).zero_mem
  add_mem' ha hb O hO := (regularAt K O).add_mem (ha O hO) (hb O hO)
  smul_mem' c ω h O hO := by
    rw [← algebraMap_smul K c ω]
    exact (regularAt K O).smul_mem (⟨algebraMap ℂ K c, hO c⟩ : O.toSubring) (h O hO)

/-- The genus of a function field: the dimension of the space of differentials of the first
kind. -/
def genus : Cardinal := Module.rank ℂ (firstKind K)

end Genus

/-! ## Irreducible curves in affine space -/

variable {n : ℕ}

/-- An irreducible algebraic curve in `ℂⁿ`, given by its prime ideal. -/
structure AffineCurve (n : ℕ) where
  /-- The ideal of all polynomials that vanish on the curve. -/
  ideal : Ideal (MvPolynomial (Fin n) ℂ)
  isPrime : ideal.IsPrime
  dim_eq_one : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ ideal) = 1

namespace AffineCurve
variable (Z : AffineCurve n)

instance : Z.ideal.IsPrime := Z.isPrime

/-- The points of the curve. -/
def points : Set (Fin n → ℂ) := MvPolynomial.zeroLocus ℂ Z.ideal

/-- The field of rational functions on the curve. -/
abbrev FunctionField : Type := FractionRing (MvPolynomial (Fin n) ℂ ⧸ Z.ideal)

/-- The geometric genus of the curve. -/
def geometricGenus : Cardinal := genus Z.FunctionField

end AffineCurve

/-! ## The distance variety -/

/-- The point `(x, y)` of `ℂ²` has the vector of (complex) distances `r` from the anchors. -/
def HasDistances (P : Fin n → ℂ) (x y : ℂ) (r : Fin n → ℂ) : Prop :=
  ∀ i, r i ^ 2 = (x - (P i).re) ^ 2 + (y - (P i).im) ^ 2

/-- The distance variety `X_A` of the anchors. -/
def distanceVariety (P : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {r | ∃ x y : ℂ, HasDistances P x y r}

/-- The projection of `S ⊆ X_A` to the plane `ℂ²` is contained in `T`. -/
def LiesOver (P : Fin n → ℂ) (S : Set (Fin n → ℂ)) (T : Set (ℂ × ℂ)) : Prop :=
  ∀ r ∈ S, ∀ x y : ℂ, HasDistances P x y r → (x, y) ∈ T

/-- For anchors `α i` on the real axis and signs `ε`, the line `{(ε i (t - α i))ᵢ : t ∈ ℂ}`. -/
def signedLine (α : Fin n → ℝ) (ε : Fin n → ℤˣ) : Set (Fin n → ℂ) :=
  {r | ∃ t : ℂ, ∀ i, r i = ((ε i : ℤ) : ℂ) * (t - α i)}

/-! ## Lines, circles and adapted sets -/

/-- A line `{z : Re (ū z) = g}` with unit normal `u`, or a circle of positive radius. -/
inductive LineOrCircle
  | line (u : ℂ) (g : ℝ) (hu : ‖u‖ = 1)
  | circle (c : ℂ) (R : ℝ) (hR : 0 < R)

namespace LineOrCircle

/-- The points of the line or circle in the Euclidean plane. -/
def points : LineOrCircle → Set ℂ
  | line u g _ => {z | (conj u * z).re = g}
  | circle c R _ => Metric.sphere c R

/-- The zero set in `ℂ²` of the equation of the line or circle. -/
def complexPoints : LineOrCircle → Set (ℂ × ℂ)
  | line u g _ => {p | u.re * p.1 + u.im * p.2 = g}
  | circle c R _ => {p | (p.1 - c.re) ^ 2 + (p.2 - c.im) ^ 2 = (R : ℂ) ^ 2}

/-- The reflection in the line, or the inversion in the circle. -/
def mirror : LineOrCircle → ℂ → ℂ
  | line u g _ => fun z => z - 2 * (((conj u * z).re - g : ℝ) : ℂ) * u
  | circle c R _ => EuclideanGeometry.inversion c R

/-- The set `A` is adapted to a line if its points off the line belong to two pairs of mirror
images, and to a circle if its points off the circle are the centre or belong to one pair of
inverse points. -/
def Adapted (A : Set ℂ) : LineOrCircle → Prop
  | Γ@(line _ _ _) => ∃ p q, A \ Γ.points ⊆ {p, Γ.mirror p, q, Γ.mirror q}
  | Γ@(circle c _ _) => ∃ p, p ≠ c ∧ A \ Γ.points ⊆ {c, p, Γ.mirror p}

/-- `Γ` is a line. -/
def IsLine : LineOrCircle → Prop
  | line _ _ _ => True
  | circle _ _ _ => False

end LineOrCircle
end DistanceCurves
