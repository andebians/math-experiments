import GridHP.Main
import GridHP.Extremal
import GridHP.Audit.Statements
import GridHP.Audit.Lists

/-!
Root of the library.  The main statements are `GridHP.exact_formula` (module `GridHP.Main`) and
`GridHP.optimal_iff_even`, `GridHP.optimal_iff_odd`, `GridHP.optimal_iff_two_odd`
(module `GridHP.Extremal`).

The modules `GridHP.Audit.Statements` and `GridHP.Audit.Lists` were written during the audit of the
formal statements.  They connect the definitions with the wording of the note: Lemma 3 with the
loss `λ` of Section 3, the weights of the endpoints in Theorem 10 (b), (c), the three cases of
`c(D)`, and Theorem 1 for orderings given as lists.
-/

#print axioms GridHP.exact_formula
#print axioms GridHP.optimal_iff_even
#print axioms GridHP.optimal_iff_odd
#print axioms GridHP.optimal_iff_two_odd
#print axioms Audit.lemma_step
#print axioms Audit.excess_spec
#print axioms Audit.ends_odd
#print axioms Audit.ends_two_odd
#print axioms Audit.optimal_iff_all
#print axioms Audit.exact_formula_lists
