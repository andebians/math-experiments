import PowerMaps.Main
import PowerMaps.Presentation

/-!
# Audit

Prints the definitions, the statements and the axioms of the main theorems.  Every
`#print axioms` line must show a subset of `[propext, Classical.choice, Quot.sound]`
(`tools/check_axioms.py` checks this on the output of this file).
-/

open PowerMaps

/-! ## Definitions -/

#print Digraph.Iso
#print powerMapDigraph
#print Rel₂
#print Rel₅
#print Variant
#print Q32
#print Q32.tw
#print Q32.twPow
#print Q32.mul
#print Q32.neg₁
#print Q32.neg₂
#print act
#print Grp
#print G
#print H
#print Grp.Nc
#print Psi

/-! ## Statements -/

#check @nonempty_powerMapDigraph_iso_iff
#check @rel₅_iff_forall_equiv_zpow
#check @rel₂_imp_rel₅
#check @Grp.mul_def
#check @Grp.pow_eq
#check @Q32.pow_four
#check @Grp.pow_four_mul
#check @card_G
#check @card_H
#check @natCard_G
#check @natCard_H
#check @Q32.eq_prod
#check @Q32.gens
#check @Q32.relations_G
#check @Q32.relations_H
#check @Grp.ofA_mul
#check @Grp.ofQ_mul
#check @Grp.eq_ofA_mul_ofQ
#check @Grp.conj_A
#check @Psi.of_rel₂
#check @psi_G
#check @not_psi_H
#check @not_rel₂
#check @exists_equiv_pow
#check @rel₅_of_ne_zero
#check @rel₅
#check @main
#check @not_isomorphic
#check @problem_6_1

/-! ## Axioms -/

#print axioms nonempty_powerMapDigraph_iso_iff
#print axioms rel₅_iff_forall_equiv_zpow
#print axioms rel₂_imp_rel₅
#print axioms Grp.mul_def
#print axioms Grp.pow_eq
#print axioms Q32.pow_four
#print axioms Grp.pow_four_mul
#print axioms card_G
#print axioms card_H
#print axioms natCard_G
#print axioms natCard_H
#print axioms Q32.eq_prod
#print axioms Q32.gens
#print axioms Q32.relations_G
#print axioms Q32.relations_H
#print axioms Grp.ofA_mul
#print axioms Grp.ofQ_mul
#print axioms Grp.eq_ofA_mul_ofQ
#print axioms Grp.conj_A
#print axioms Q32.group_mul_eq
#print axioms Grp.group_mul_eq
#print axioms Psi.of_rel₂
#print axioms psi_G
#print axioms not_psi_H
#print axioms not_rel₂
#print axioms exists_equiv_pow
#print axioms rel₅_of_ne_zero
#print axioms rel₅
#print axioms main
#print axioms not_isomorphic
#print axioms problem_6_1
