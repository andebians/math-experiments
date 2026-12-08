import BoxFamily.Main

/-!
# Axiom audit

Building this file prints, for every main statement, the axioms its proof depends on.
The expected output is `[propext, Classical.choice, Quot.sound]` for each of them
(the three standard axioms of Lean 4 / Mathlib); in particular no `sorryAx` and no
`Lean.ofReduceBool` (which would indicate `native_decide`).
-/

#print axioms BoxFamily.chk_all
#print axioms BoxFamily.minimality
#print axioms BoxFamily.special_tie
#print axioms BoxFamily.exactly_two_perm
#print axioms BoxFamily.exactly_two
#print axioms BoxFamily.main_theorem
#print axioms BoxFamily.not_unique
#print axioms BoxFamily.vol_squarefree
#print axioms BoxFamily.not_unique_282
#print axioms BoxFamily.minimum_surface_box_unique_false
#print axioms BoxFamily.repo_statement_false

-- The statements, as elaborated:
#check @BoxFamily.main_theorem
#check @BoxFamily.exactly_two
#check @BoxFamily.repo_statement_false
