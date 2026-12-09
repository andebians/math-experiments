/-
Axiom report for the conditional part of the package and for `CrossDist/Counting.lean`, in
readable form.  Every declaration of this package must depend on a subset of the three standard
axioms `propext`, `Classical.choice`, `Quot.sound`; in particular not on `sorryAx`, although the
imported upstream modules contain the declarations
`UniformBombieriLang.statement := sorry`,
`BombieriLangHypersurface.statement := sorry`,
`MordellPlaneCurves.statement := sorry`,
`BombieriLangHeights.statement := sorry`
(which are not used here: the announced statements, or the components of them that are used,
appear only as hypotheses).  `verify.sh` checks the output of this file with
`tools/check_axiom_report.py`.  The unconditional part of the package, which does not import the
announced statements at all, is reported in `CrossDist/AuditUnconditional.lean`.  The list of
names is generated from the sources by a text search; the check that does not depend on such a
list is `tools/AxiomAudit.lean`.
-/
import CrossDist.Counting
import CrossDist.Instantiate
import CrossDist.DistanceVariety
import CrossDist.Reduction
import CrossDist.Effective
import CrossDist.SpecialSet

-- Counting.lean
#print axioms CrossDist.encard_biUnion_le
#print axioms CrossDist.exceptional_le
#print axioms CrossDist.degree_lt_three
#print axioms CrossDist.degree_le_two
#print axioms CrossDist.no_degree_two
#print axioms CrossDist.no_curve_collinear

-- Instantiate.lean
#print axioms CrossDist.ratPoints
#print axioms CrossDist.rational_cover
#print axioms CrossDist.lang_of_statement

-- DistanceVariety.lean
#print axioms CrossDist.area2
#print axioms CrossDist.polS
#print axioms CrossDist.polX
#print axioms CrossDist.polY
#print axioms CrossDist.polEq
#print axioms CrossDist.totalDegree_C_mul_le
#print axioms CrossDist.totalDegree_polS_le
#print axioms CrossDist.totalDegree_polX_le
#print axioms CrossDist.totalDegree_polY_le
#print axioms CrossDist.totalDegree_sq_sub_C_le
#print axioms CrossDist.totalDegree_polEq_le
#print axioms CrossDist.eval_polS
#print axioms CrossDist.eval_polEq
#print axioms CrossDist.eval_polX_polY
#print axioms CrossDist.mem_distSet_iff
#print axioms CrossDist.distSet_cutOut
#print axioms CrossDist.curveSet
#print axioms CrossDist.polCurve
#print axioms CrossDist.totalDegree_polCurve_le
#print axioms CrossDist.eval_polCurve
#print axioms CrossDist.mem_curveSet_iff
#print axioms CrossDist.curveSet_cutOut
#print axioms CrossDist.cutOutInWeight_mono
#print axioms CrossDist.distVec
#print axioms CrossDist.distVec_mem_distSet
#print axioms CrossDist.distVec_mem_ratPoints
#print axioms CrossDist.distVec_injective
#print axioms CrossDist.cover_of_ratDistPoints
#print axioms CrossDist.distVec_sq
#print axioms CrossDist.onCurve
#print axioms CrossDist.distVec_mem_curveSet
#print axioms CrossDist.cover_on_curve

-- Reduction.lean
#print axioms CrossDist.bound_of_classification
#print axioms CrossDist.bound_on_curve_of_classification
#print axioms CrossDist.eight_anchors

-- Effective.lean
#print axioms CrossDist.bounded_finite
#print axioms CrossDist.sievePoly
#print axioms CrossDist.sievePoly_ne_zero
#print axioms CrossDist.sievePoly_vanishes
#print axioms CrossDist.sievePoly_vanishes_iff
#print axioms CrossDist.one_le_of_algOfSize
#print axioms CrossDist.algOfSize_zero
#print axioms CrossDist.general_over_rational
#print axioms CrossDist.general_over_rational_int
#print axioms CrossDist.rational_point_alternative
#print axioms CrossDist.generalOver_of_statement
#print axioms CrossDist.mordell_rational
#print axioms CrossDist.mordell_rational_explicit
#print axioms CrossDist.pointHeight_smul
#print axioms CrossDist.pointHeight_of_coprime
#print axioms CrossDist.height_rat

-- SpecialSet.lean
#print axioms CrossDist.special_rational
#print axioms CrossDist.special_of_statement

-- for comparison: the upstream placeholders do depend on `sorryAx`
#print axioms UniformBombieriLang.statement
#print axioms BombieriLangHypersurface.statement
#print axioms MordellPlaneCurves.statement
#print axioms BombieriLangHeights.statement

-- the statements, as checked
#check @CrossDist.encard_biUnion_le
#check @CrossDist.exceptional_le
#check @CrossDist.degree_lt_three
#check @CrossDist.degree_le_two
#check @CrossDist.no_degree_two
#check @CrossDist.no_curve_collinear
#check @CrossDist.rational_cover
#check @CrossDist.lang_of_statement
#check @CrossDist.totalDegree_C_mul_le
#check @CrossDist.totalDegree_polS_le
#check @CrossDist.totalDegree_polX_le
#check @CrossDist.totalDegree_polY_le
#check @CrossDist.totalDegree_sq_sub_C_le
#check @CrossDist.totalDegree_polEq_le
#check @CrossDist.eval_polS
#check @CrossDist.eval_polEq
#check @CrossDist.eval_polX_polY
#check @CrossDist.mem_distSet_iff
#check @CrossDist.distSet_cutOut
#check @CrossDist.totalDegree_polCurve_le
#check @CrossDist.eval_polCurve
#check @CrossDist.mem_curveSet_iff
#check @CrossDist.curveSet_cutOut
#check @CrossDist.cutOutInWeight_mono
#check @CrossDist.distVec_mem_distSet
#check @CrossDist.distVec_mem_ratPoints
#check @CrossDist.distVec_injective
#check @CrossDist.cover_of_ratDistPoints
#check @CrossDist.distVec_sq
#check @CrossDist.distVec_mem_curveSet
#check @CrossDist.cover_on_curve
#check @CrossDist.bound_of_classification
#check @CrossDist.bound_on_curve_of_classification
#check @CrossDist.eight_anchors
#check @CrossDist.bounded_finite
#check @CrossDist.sievePoly_ne_zero
#check @CrossDist.sievePoly_vanishes
#check @CrossDist.sievePoly_vanishes_iff
#check @CrossDist.one_le_of_algOfSize
#check @CrossDist.algOfSize_zero
#check @CrossDist.general_over_rational
#check @CrossDist.general_over_rational_int
#check @CrossDist.rational_point_alternative
#check @CrossDist.generalOver_of_statement
#check @CrossDist.mordell_rational
#check @CrossDist.mordell_rational_explicit
#check @CrossDist.pointHeight_smul
#check @CrossDist.pointHeight_of_coprime
#check @CrossDist.height_rat
#check @CrossDist.special_rational
#check @CrossDist.special_of_statement
