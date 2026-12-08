/-
Axiom report.  Every theorem of this package must depend on exactly the three standard axioms
`propext`, `Classical.choice`, `Quot.sound` (or a subset of them); in particular not on
`sorryAx`, although the imported upstream module contains the declaration
`UniformBombieriLang.statement := sorry` (which is not used here: the announced statement
appears only as a hypothesis).
-/
import CrossDist.Reduction

#print axioms CrossDist.rational_cover
#print axioms CrossDist.distSet_cutOut
#print axioms CrossDist.mem_distSet_iff
#print axioms CrossDist.curveSet_cutOut
#print axioms CrossDist.mem_curveSet_iff
#print axioms CrossDist.distVec_mem_ratPoints
#print axioms CrossDist.distVec_injective
#print axioms CrossDist.cover_of_ratDistPoints
#print axioms CrossDist.cover_on_curve
#print axioms CrossDist.encard_biUnion_le
#print axioms CrossDist.exceptional_le
#print axioms CrossDist.degree_lt_three
#print axioms CrossDist.degree_le_two
#print axioms CrossDist.no_degree_two
#print axioms CrossDist.no_curve_collinear
#print axioms CrossDist.bound_of_classification
#print axioms CrossDist.bound_on_curve_of_classification
#print axioms CrossDist.eight_anchors

-- for comparison: the upstream placeholder does depend on `sorryAx`
#print axioms UniformBombieriLang.statement

-- the statements, as checked
#check @CrossDist.rational_cover
#check @CrossDist.cover_of_ratDistPoints
#check @CrossDist.cover_on_curve
#check @CrossDist.exceptional_le
#check @CrossDist.degree_le_two
#check @CrossDist.bound_of_classification
#check @CrossDist.bound_on_curve_of_classification
#check @CrossDist.eight_anchors
