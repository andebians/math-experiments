/-
Axiom report for the unconditional part of the package (revision 4), in readable form.

The modules imported here import Mathlib only.  The announced statements of the mirror are not in
the environment of this file: the `#check_failure` commands below succeed only because the names
cannot be resolved.  Every declaration listed must depend on a subset of the three standard
axioms `propext`, `Classical.choice`, `Quot.sound`; `verify.sh` checks the output of this file
with `tools/check_axiom_report.py`.  The list of names is generated from the sources by a text
search; the check that does not depend on such a list is `tools/AxiomAudit.lean`, which
enumerates all constants of the compiled modules.
-/
import CrossDist.Basic
import CrossDist.Multiquadratic
import CrossDist.SqDistIndep
import CrossDist.DistanceIdeal
import CrossDist.Moebius
import CrossDist.RealCircles
import CrossDist.MoebiusCount
import CrossDist.AdaptedCount
import CrossDist.AdaptedWitness
import CrossDist.Links
import CrossDist.Counting
import CrossDist.CurveCombinatorics
import CrossDist.SevenAnchors
import CrossDist.CubicLemma
import CrossDist.FourFour
import CrossDist.CircleExample
import CrossDist.CollinearExample
import CrossDist.Roadmap
import CrossDist.Rev10Identities

-- the announced statements are not available here
#check_failure UniformBombieriLang.statement
#check_failure BombieriLangHypersurface.statement
#check_failure MordellPlaneCurves.statement
#check_failure BombieriLangHeights.statement

-- Basic.lean
#print axioms CrossDist.distSet
#print axioms CrossDist.ratDistPoints

-- Multiquadratic.lean
#print axioms CrossDist.SqIndep
#print axioms CrossDist.isSquare_or_isSquare_mul_of_isSquare_adjoin
#print axioms CrossDist.linearIndependent_sqrt_monomials
#print axioms CrossDist.span_sqrt_monomials_eq_adjoin
#print axioms CrossDist.finrank_algebra_adjoin_sqrt
#print axioms CrossDist.finrank_intermediateField_adjoin_sqrt

-- SqDistIndep.lean
#print axioms CrossDist.sqDistPoly
#print axioms CrossDist.not_isSquare_prod_sqDistPoly
#print axioms CrossDist.sqIndep_sqDistPoly

-- DistanceIdeal.lean
#print axioms CrossDist.surfEq
#print axioms CrossDist.surfIdeal
#print axioms CrossDist.distSurface
#print axioms CrossDist.rMonomial
#print axioms CrossDist.exists_rMonomial_expansion
#print axioms CrossDist.rMonomial_expansion_unique
#print axioms CrossDist.surfIdeal_isPrime
#print axioms CrossDist.zeroLocus_surfIdeal
#print axioms CrossDist.vanishingIdeal_distSurface
#print axioms CrossDist.surf_vanishingIdeal_distSet
#print axioms CrossDist.vanishingIdeal_distSet_isPrime
#print axioms CrossDist.vanishingIdeal_distSet_isPrime_of_real
#print axioms CrossDist.surfIdeal_existsUnique_expansion
#print axioms CrossDist.surfIdeal_quotient_isDomain

-- Moebius.lean
#print axioms CrossDist.ordP1
#print axioms CrossDist.Mob
#print axioms CrossDist.Mob.Proportional
#print axioms CrossDist.numF
#print axioms CrossDist.denF
#print axioms CrossDist.oddSet
#print axioms CrossDist.Fixes
#print axioms CrossDist.LineOrCircle
#print axioms CrossDist.LineOrCircle.carrier
#print axioms CrossDist.LineOrCircle.sigma
#print axioms CrossDist.LineOrCircle.centre
#print axioms CrossDist.LineOrCircle.Adapted
#print axioms CrossDist.LineOrCircle.det_ne_zero
#print axioms CrossDist.LineOrCircle.toMob

-- RealCircles.lean
#print axioms CrossDist.oddSet_toMob_encard_le_four_iff
#print axioms CrossDist.six_le_oddSet_toMob_encard
#print axioms CrossDist.fixes_toMob_iff
#print axioms CrossDist.exists_line
#print axioms CrossDist.carrier_of_line
#print axioms CrossDist.exists_circle
#print axioms CrossDist.carrier_of_circle
#print axioms CrossDist.sigma_line

-- MoebiusCount.lean
#print axioms CrossDist.oddSet_eq_of_proportional
#print axioms CrossDist.three_fixes_of_oddSet
#print axioms CrossDist.exists_lineOrCircle_of_three_fixes
#print axioms CrossDist.moebius_classification

-- AdaptedCount.lean
#print axioms CrossDist.LineOrCircle.adapted_of_subset_line
#print axioms CrossDist.LineOrCircle.adapted_circle_unique
#print axioms CrossDist.LineOrCircle.adapted_two_lines
#print axioms CrossDist.LineOrCircle.adapted_carrier_le_two

-- AdaptedWitness.lean
#print axioms CrossDist.LineOrCircle.Adapted.mono
#print axioms CrossDist.LineOrCircle.exists_small_not_adapted

-- Links.lean
#print axioms CrossDist.genus_le_one_iff
#print axioms CrossDist.bidegreeOneOne_zeroSet
#print axioms CrossDist.bidegreeOneOne_degenerate
#print axioms CrossDist.bidegreeOneOne_degenerate_zeroSet
#print axioms CrossDist.eval_numF_div_eval_denF
#print axioms CrossDist.denF_ne_zero
#print axioms CrossDist.numF_ne_zero

-- CurveCombinatorics.lean
#print axioms CrossDist.FibreData
#print axioms CrossDist.FibreData.ordZ
#print axioms CrossDist.FibreData.ordW
#print axioms CrossDist.FibreData.oddPts
#print axioms CrossDist.FibreData.parity_z
#print axioms CrossDist.FibreData.parity_w
#print axioms CrossDist.FibreData.uZ
#print axioms CrossDist.FibreData.uW
#print axioms CrossDist.FibreData.ramification_z
#print axioms CrossDist.FibreData.ramification_w
#print axioms CrossDist.FibreData.uZ_le_mu
#print axioms CrossDist.FibreData.uW_le_mu
#print axioms CrossDist.FibreData.bidegree_one
#print axioms CrossDist.FibreData.restrict
#print axioms CrossDist.FibreData.restrict_zv_eq_some_iff
#print axioms CrossDist.FibreData.restrict_wv_eq_some_iff
#print axioms CrossDist.FibreData.restrict_oddPts_subset
#print axioms CrossDist.FibreData.bidegree_one_of_le
#print axioms CrossDist.FibreData.lineExample
#print axioms CrossDist.FibreData.lineExample_oddPts
#print axioms CrossDist.FibreData.lineExample_hyp

-- CurveCombinatorics.lean, used in SevenAnchors.lean (revision 3)
#print axioms CrossDist.FibreData.swap
#print axioms CrossDist.FibreData.swap_oddPts
#print axioms CrossDist.FibreData.swap_uZ
#print axioms CrossDist.FibreData.sum_card_fibre_le
#print axioms CrossDist.FibreData.uZ_add_mu_le

-- SevenAnchors.lean (revision 3)
#print axioms CrossDist.FibreData.dz_ne_two_of_le
#print axioms CrossDist.FibreData.dw_ne_two_of_le
#print axioms CrossDist.FibreData.genus_sq
#print axioms CrossDist.FibreData.seven_ram_z
#print axioms CrossDist.FibreData.seven_ram_w
#print axioms CrossDist.FibreData.seven_cs
#print axioms CrossDist.FibreData.seven_bidegree
#print axioms CrossDist.FibreData.seven_structure
#print axioms CrossDist.FibreData.seven_branches
#print axioms CrossDist.FibreData.seven_odd
#print axioms CrossDist.FibreData.three_three_mult
#print axioms CrossDist.FibreData.three_three_fibres
#print axioms CrossDist.FibreData.three_three_fibres_w
#print axioms CrossDist.FibreData.threeThreeExample
#print axioms CrossDist.FibreData.threeThreeExample_oddPts
#print axioms CrossDist.FibreData.threeThreeExample_hyp

-- CubicLemma.lean (revision 3)
#print axioms CrossDist.Cubic.coefA
#print axioms CrossDist.Cubic.coefB
#print axioms CrossDist.Cubic.fibrePoly
#print axioms CrossDist.Cubic.crit_poly
#print axioms CrossDist.Cubic.crit_fibre
#print axioms CrossDist.Cubic.third_point_poly
#print axioms CrossDist.Cubic.expand_cubic
#print axioms CrossDist.Cubic.real_third_points
#print axioms CrossDist.Cubic.cubic_lemma

-- FourFour.lean (revision 4)
#print axioms CrossDist.FibreData.sum_over_fibres
#print axioms CrossDist.FibreData.weight
#print axioms CrossDist.FibreData.two_le_weight'
#print axioms CrossDist.FibreData.cZ
#print axioms CrossDist.FibreData.cW
#print axioms CrossDist.FibreData.swap_cZ
#print axioms CrossDist.FibreData.sum_cZ_eq
#print axioms CrossDist.FibreData.RealStr
#print axioms CrossDist.FibreData.RealStr.mem_oddPts_iff
#print axioms CrossDist.FibreData.RealStr.cW_eq_cZ
#print axioms CrossDist.FibreData.IsType312
#print axioms CrossDist.FibreData.four_four_genus
#print axioms CrossDist.FibreData.four_four_weight
#print axioms CrossDist.FibreData.four_four_fibre
#print axioms CrossDist.FibreData.four_four_fibre_w
#print axioms CrossDist.FibreData.four_four_oddPts_w
#print axioms CrossDist.FibreData.four_four_edges
#print axioms CrossDist.FibreData.fourFourExample
#print axioms CrossDist.FibreData.fourFourExampleReal
#print axioms CrossDist.FibreData.fourFourExample_oddPts
#print axioms CrossDist.FibreData.fourFourExample_hyp
#print axioms CrossDist.Inversive.moebius_sub
#print axioms CrossDist.Inversive.moebius_sub_infty
#print axioms CrossDist.Inversive.moebius_ratio
#print axioms CrossDist.Inversive.moebius_pole
#print axioms CrossDist.Inversive.moebius_affine
#print axioms CrossDist.Inversive.moebius_conj

-- CircleExample.lean
#print axioms CrossDist.circleSetA
#print axioms CrossDist.circleSetB
#print axioms CrossDist.circleSetA_subset_sphere
#print axioms CrossDist.circleSetB_subset_sphere
#print axioms CrossDist.dist_circleSetA_circleSetB_rational
#print axioms CrossDist.dist_circleSetA_irrational
#print axioms CrossDist.dist_circleSetB_irrational
#print axioms CrossDist.circleSetA_infinite
#print axioms CrossDist.circleSetB_infinite
#print axioms CrossDist.circleSetA_disjoint_circleSetB

-- CollinearExample.lean
#print axioms CrossDist.collinear_example_infinite
#print axioms CrossDist.collinear_example_ratDistPoints

-- Roadmap.lean
#print axioms CrossDist.Roadmap.RationalCurveTarget

-- Rev10Identities.lean (revision 10)
#print axioms CrossDist.Rev10.circle_quadric_sub
#print axioms CrossDist.Rev10.sqdist_sub_affine
#print axioms CrossDist.Rev10.rh_genus_ge_two

-- the statements, as checked
#check @CrossDist.isSquare_or_isSquare_mul_of_isSquare_adjoin
#check @CrossDist.linearIndependent_sqrt_monomials
#check @CrossDist.span_sqrt_monomials_eq_adjoin
#check @CrossDist.finrank_algebra_adjoin_sqrt
#check @CrossDist.finrank_intermediateField_adjoin_sqrt
#check @CrossDist.not_isSquare_prod_sqDistPoly
#check @CrossDist.sqIndep_sqDistPoly
#check @CrossDist.exists_rMonomial_expansion
#check @CrossDist.rMonomial_expansion_unique
#check @CrossDist.surfIdeal_isPrime
#check @CrossDist.zeroLocus_surfIdeal
#check @CrossDist.vanishingIdeal_distSurface
#check @CrossDist.surf_vanishingIdeal_distSet
#check @CrossDist.vanishingIdeal_distSet_isPrime
#check @CrossDist.vanishingIdeal_distSet_isPrime_of_real
#check @CrossDist.surfIdeal_existsUnique_expansion
#check @CrossDist.surfIdeal_quotient_isDomain
#check @CrossDist.LineOrCircle.det_ne_zero
#check @CrossDist.oddSet_toMob_encard_le_four_iff
#check @CrossDist.six_le_oddSet_toMob_encard
#check @CrossDist.fixes_toMob_iff
#check @CrossDist.exists_line
#check @CrossDist.carrier_of_line
#check @CrossDist.exists_circle
#check @CrossDist.carrier_of_circle
#check @CrossDist.sigma_line
#check @CrossDist.oddSet_eq_of_proportional
#check @CrossDist.three_fixes_of_oddSet
#check @CrossDist.exists_lineOrCircle_of_three_fixes
#check @CrossDist.moebius_classification
#check @CrossDist.LineOrCircle.adapted_of_subset_line
#check @CrossDist.LineOrCircle.adapted_circle_unique
#check @CrossDist.LineOrCircle.adapted_two_lines
#check @CrossDist.LineOrCircle.adapted_carrier_le_two
#check @CrossDist.LineOrCircle.Adapted.mono
#check @CrossDist.LineOrCircle.exists_small_not_adapted
#check @CrossDist.genus_le_one_iff
#check @CrossDist.bidegreeOneOne_zeroSet
#check @CrossDist.bidegreeOneOne_degenerate
#check @CrossDist.bidegreeOneOne_degenerate_zeroSet
#check @CrossDist.eval_numF_div_eval_denF
#check @CrossDist.denF_ne_zero
#check @CrossDist.numF_ne_zero
#check @CrossDist.FibreData.parity_z
#check @CrossDist.FibreData.parity_w
#check @CrossDist.FibreData.ramification_z
#check @CrossDist.FibreData.ramification_w
#check @CrossDist.FibreData.uZ_le_mu
#check @CrossDist.FibreData.uW_le_mu
#check @CrossDist.FibreData.bidegree_one
#check @CrossDist.FibreData.restrict_zv_eq_some_iff
#check @CrossDist.FibreData.restrict_wv_eq_some_iff
#check @CrossDist.FibreData.restrict_oddPts_subset
#check @CrossDist.FibreData.bidegree_one_of_le
#check @CrossDist.FibreData.seven_bidegree
#check @CrossDist.FibreData.seven_structure
#check @CrossDist.FibreData.seven_branches
#check @CrossDist.FibreData.seven_odd
#check @CrossDist.FibreData.three_three_mult
#check @CrossDist.FibreData.three_three_fibres
#check @CrossDist.FibreData.three_three_fibres_w
#check @CrossDist.FibreData.threeThreeExample_oddPts
#check @CrossDist.FibreData.threeThreeExample_hyp
#check @CrossDist.Cubic.crit_fibre
#check @CrossDist.Cubic.third_point_poly
#check @CrossDist.Cubic.real_third_points
#check @CrossDist.Cubic.cubic_lemma
#check @CrossDist.FibreData.lineExample_oddPts
#check @CrossDist.FibreData.lineExample_hyp
#check @CrossDist.circleSetA_subset_sphere
#check @CrossDist.circleSetB_subset_sphere
#check @CrossDist.dist_circleSetA_circleSetB_rational
#check @CrossDist.dist_circleSetA_irrational
#check @CrossDist.dist_circleSetB_irrational
#check @CrossDist.circleSetA_infinite
#check @CrossDist.circleSetB_infinite
#check @CrossDist.circleSetA_disjoint_circleSetB
#check @CrossDist.collinear_example_infinite
#check @CrossDist.collinear_example_ratDistPoints
