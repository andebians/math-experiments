/-
Revision 10: elementary algebraic identities used in the arithmetic-upgrade section.

STATUS: written in revision 10 WITHOUT a Lean toolchain available; NOT yet built.
It lives in `lean/drafts/`, outside the package `CrossDist`, so that `verify.sh` is unaffected.
To check it, move it to `CrossDist/`, import it from `CrossDist.lean` and run `verify.sh`.  Nothing in the note may be described as formalized on the strength of this file
before that build succeeds.

Contents
* `circle_quadric_sub`   : q_k - Φ = Z * ℓ_k               (proof of Theorem thm:linecircle(b))
* `sqdist_sub_affine`    : |P-a_k|^2 - |P-a_1|^2 is affine-linear in P   (Lemma lem:Qsurface)
* `rh_genus_ge_two`      : 2g'-2 = N(4g₀-4+r), N ≥ 1  ⇒  (g' ≥ 2 ↔ r > 4-4g₀)  (Remark rem:paritysharp)
-/
import Mathlib.Tactic

set_option autoImplicit false

namespace CrossDist
namespace Rev10

/-- The squared-distance quadric of the anchor `(x, y)` in homogeneous coordinates. -/
def q {R : Type*} [CommRing R] (x y X Y Z : R) : R := (X - x * Z) ^ 2 + (Y - y * Z) ^ 2

/-- The circle `X² + Y² - 2c₁XZ - 2c₂YZ + κZ²`. -/
def Φ {R : Type*} [CommRing R] (c₁ c₂ κ X Y Z : R) : R :=
  X ^ 2 + Y ^ 2 - 2 * c₁ * X * Z - 2 * c₂ * Y * Z + κ * Z ^ 2

/-- The linear form `ℓ_k` of Theorem thm:linecircle(b). -/
def ℓ {R : Type*} [CommRing R] (c₁ c₂ κ x y X Y Z : R) : R :=
  2 * (c₁ - x) * X + 2 * (c₂ - y) * Y + (x ^ 2 + y ^ 2 - κ) * Z

theorem circle_quadric_sub {R : Type*} [CommRing R] (c₁ c₂ κ x y X Y Z : R) :
    q x y X Y Z - Φ c₁ c₂ κ X Y Z = Z * ℓ c₁ c₂ κ x y X Y Z := by
  unfold q Φ ℓ; ring

/-- Differences of squared distances are affine-linear in the point `(u, v)`. -/
theorem sqdist_sub_affine {R : Type*} [CommRing R] (u v x₁ y₁ x y : R) :
    ((u - x) ^ 2 + (v - y) ^ 2) - ((u - x₁) ^ 2 + (v - y₁) ^ 2)
      = 2 * (x₁ - x) * u + 2 * (y₁ - y) * v + ((x ^ 2 + y ^ 2) - (x₁ ^ 2 + y₁ ^ 2)) := by
  ring

/-- Riemann–Hurwitz arithmetic for a multiquadratic cover of degree `2N`, `N = 2^(κ-1) ≥ 1`. -/
theorem rh_genus_ge_two (g g₀ r N : ℤ) (hN : 1 ≤ N)
    (h : 2 * g - 2 = N * (4 * g₀ - 4 + r)) : 2 ≤ g ↔ 4 - 4 * g₀ < r := by
  constructor
  · intro hg
    by_contra hc
    push_neg at hc
    have hle : N * (4 * g₀ - 4 + r) ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hN) (by omega : (0:ℤ) ≤ 4 - 4 * g₀ - r)]
    rw [← h] at hle
    omega
  · intro hr
    have hge : 1 ≤ N * (4 * g₀ - 4 + r) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hN) (by omega : (0:ℤ) ≤ 4 * g₀ - 4 + r - 1)]
    rw [← h] at hge
    omega

end Rev10
end CrossDist
