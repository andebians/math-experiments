/-
The special-set statement of a fourth announced file, read at the field `ℚ` (Section 10.5 of the
note, added in revision 3).

The announced file `Statements/BombieriLangHeights.lean` of the pinned mirror (see
`lakefile.toml`) is imported unmodified.  Its statement `BombieriLangHeights.Statement` is a
conjunction; one of its components is
`BombieriLangHeights.Arithmetic.ProjectiveHeights.Special`.  Nothing in this file uses the
declaration `BombieriLangHeights.statement` (which is `sorry` upstream): the component occurs
only as the hypothesis `h` of `special_rational`.

Contents:
* `special_rational`: the component `Special`, read at `F = ℚ`.  For a tuple
  `y = (1, y₁, …, y_M)` of rational numbers and `M ≤ g`, either the logarithmic height of `y` is
  at most `ack 21 (g + 6)`, or `y` is a specialisation of the generic point `X.x` of a
  positive-dimensional variety over `ℚ` (a `Site`) that is not of general type in the sense of
  the announced file and that lies on every hypersurface of size at most `g` through `y`;
* `special_of_statement`: `Special` is a component of the announced statement.

What is NOT proved here: that the second alternative, for a rational point of the distance
surface of at least eight anchors that are not on a line, puts the point on a line or circle to
which the anchors are adapted.  That step is a conventional proof (Proposition 10.6 of the note);
it uses the classification of the curves of genus at most one (Theorem 1.2(a) of the note), which
is not formalised.

The option `maxSynthPendingDepth 3` is the one that the announced file sets; with it the
expression `IsGeneralType ℚ X.K X.n` is elaborated here as it is there (the kernel checks that the
two statements agree, since the proof passes the hypothesis on unchanged).
-/
import Statements.BombieriLangHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CrossDist

open MvPolynomial
open BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
open BombieriLangHeights.Arithmetic.HeightTransfer

/-- The component `Special` of the announced statement `BombieriLangHeights.Statement`, read at
the field `ℚ`.  Let `y = (1, y₁, …, y_M)` be a tuple of rational numbers and `M ≤ g`.  Then
either the logarithmic height of `y` is at most `ack 21 (g + 6)`, or there is a `Site` `X` (a
finitely generated field `X.K` of characteristic zero with generators `X.x 0 = 1, X.x 1, …`, of
transcendence degree `X.n > 0` over `ℚ`) such that every polynomial relation with integer
coefficients between the `X.x i` holds for the `y i`, every polynomial `ρ` with integer
coefficients that is `Bounded g` and vanishes at `y` vanishes at `X.x`, and `X.K` is not of
general type in the sense of the announced file. -/
theorem special_rational (h : BombieriLangHeights.Arithmetic.ProjectiveHeights.Special)
    (g M : ℕ) (hM : M ≤ g) (y : Fin (M + 1) → ℚ) (hy : y 0 = 1) :
    Height.logHeight y ≤ (ack 21 (g + 6) : ℝ) ∨
      ∃ X : Site M, 0 < X.n ∧ X.Size (ack 21 (g + 5)) ∧ Specialises X.x y ∧
        (∀ ρ : MvPolynomial (Fin (M + 1)) ℤ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧
          ¬ IsGeneralType ℚ X.K X.n := by
  rcases h g M hM ℚ y hy with hl | hX
  · refine Or.inl ?_
    have h1 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    have h2 : NumberField.discr ℚ = 1 := Rat.numberField_discr
    simpa [h1, h2, Nat.add_assoc] using hl
  · exact Or.inr hX

/-- `Special` is a component of the announced statement `BombieriLangHeights.Statement`. -/
theorem special_of_statement (h : BombieriLangHeights.Statement) :
    BombieriLangHeights.Arithmetic.ProjectiveHeights.Special :=
  h.2.1.2.2.1

end CrossDist
