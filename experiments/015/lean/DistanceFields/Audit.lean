import DistanceFields

/-!
# Axiom audit

Building this file prints, for each main statement, the axioms its proof depends on.  The output
of a recorded run is `logs/03_axioms.txt`; for every statement listed below it is
`[propext, Classical.choice, Quot.sound]`, the three standard axioms of Lean 4 and Mathlib.  No
other axiom occurs; in particular `Lean.ofReduceBool`, which `native_decide` would add, does not.
-/

-- The results of the paper as restated in `DistanceFields.lean`
#print axioms DistanceFields.Paper.theorem_1
#print axioms DistanceFields.Paper.theorem_1_part_1
#print axioms DistanceFields.Paper.theorem_1_euclidean
#print axioms DistanceFields.Paper.theorem_2
#print axioms DistanceFields.Paper.dim_quadFun
#print axioms DistanceFields.Paper.lemma_3_2
#print axioms DistanceFields.Paper.hexagons_cross
#print axioms DistanceFields.Paper.hexagons_sq
#print axioms DistanceFields.Paper.hexagons_count
#print axioms DistanceFields.Paper.hexagons_internal
#print axioms DistanceFields.Paper.theorem_3_plane
#print axioms DistanceFields.Paper.hexagons_field

-- The proofs in the submodules
#print axioms DistanceFields.rank_transfer
#print axioms DistanceFields.pencil_core
#print axioms DistanceFields.complex_root
#print axioms DistanceFields.transfer_kernel
#print axioms DistanceFields.specialization
#print axioms DistanceFields.normal_main
#print axioms DistanceFields.formSpace_le_defect
#print axioms DistanceFields.reduction
#print axioms DistanceFields.main_theorem
#print axioms DistanceFields.defect_zero
#print axioms DistanceFields.main_euclidean
#print axioms DistanceFields.two_sided
#print axioms DistanceFields.ell_real
#print axioms DistanceFields.box_real
#print axioms DistanceFields.ell_dense
#print axioms DistanceFields.exists_defect_eq
#print axioms DistanceFields.finrank_quadFun
#print axioms DistanceFields.sideA
#print axioms DistanceFields.sideB
#print axioms DistanceFields.exists_poles
#print axioms DistanceFields.converse

#check @DistanceFields.Paper.theorem_1
#check @DistanceFields.Paper.theorem_1_part_1
#check @DistanceFields.Paper.theorem_1_euclidean
#check @DistanceFields.Paper.theorem_2
#check @DistanceFields.Paper.theorem_3_plane
#check @DistanceFields.Paper.hexagons_field
