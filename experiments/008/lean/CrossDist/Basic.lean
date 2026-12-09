/-
Basic definitions: the distance variety of finitely many points of the plane and the set of points
at rational distance from all of them.  This file imports Mathlib only; in particular it does not
import the announced statements.
-/
import Mathlib

set_option autoImplicit false

namespace CrossDist

variable {n : ℕ}

/-- The complex distance vectors of the anchors `(u i, v i)`. -/
def distSet (u v : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {r | ∃ x y : ℂ, ∀ i, r i ^ 2 = (x - u i) ^ 2 + (y - v i) ^ 2}

/-- The points of the real plane at rational distance from every anchor. -/
def ratDistPoints (a b : Fin n → ℝ) : Set (ℝ × ℝ) :=
  {P | ∀ i, ∃ q : ℚ, Real.sqrt ((P.1 - a i) ^ 2 + (P.2 - b i) ^ 2) = (q : ℝ)}

end CrossDist
