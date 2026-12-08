/-
Axiom report.  Every theorem of this package must depend on exactly the three standard axioms
`propext`, `Classical.choice`, `Quot.sound` (or a subset of them); in particular not on
`sorryAx`, although the imported upstream modules contain the declarations
`UniformBombieriLang.statement := sorry`, `BombieriLangHypersurface.statement := sorry` and
`MordellPlaneCurves.statement := sorry` (which are not used here: the announced statements
appear only as hypotheses).
-/
import CrossDist.Reduction
import CrossDist.Effective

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
#print axioms CrossDist.bounded_finite
#print axioms CrossDist.sievePoly_ne_zero
#print axioms CrossDist.sievePoly_vanishes
#print axioms CrossDist.sievePoly_vanishes_iff
#print axioms CrossDist.one_le_of_algOfSize
#print axioms CrossDist.algOfSize_zero
#print axioms CrossDist.general_over_rational
#print axioms CrossDist.general_over_rational_int
#print axioms CrossDist.rational_point_alternative
#print axioms CrossDist.mordell_rational
#print axioms CrossDist.mordell_rational_explicit
#print axioms CrossDist.pointHeight_smul
#print axioms CrossDist.pointHeight_of_coprime
#print axioms CrossDist.height_rat

-- for comparison: the upstream placeholders do depend on `sorryAx`
#print axioms UniformBombieriLang.statement
#print axioms BombieriLangHypersurface.statement
#print axioms MordellPlaneCurves.statement

-- the statements, as checked
#check @CrossDist.rational_cover
#check @CrossDist.cover_of_ratDistPoints
#check @CrossDist.cover_on_curve
#check @CrossDist.exceptional_le
#check @CrossDist.degree_le_two
#check @CrossDist.bound_of_classification
#check @CrossDist.bound_on_curve_of_classification
#check @CrossDist.eight_anchors
#check @CrossDist.sievePoly_vanishes_iff
#check @CrossDist.general_over_rational
#check @CrossDist.general_over_rational_int
#check @CrossDist.rational_point_alternative
#check @CrossDist.mordell_rational
#check @CrossDist.mordell_rational_explicit
#check @CrossDist.pointHeight_of_coprime
#check @CrossDist.height_rat
