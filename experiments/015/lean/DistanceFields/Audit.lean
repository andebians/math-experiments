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
#print axioms DistanceFields.IntegerCubic.geometry
#print axioms DistanceFields.IntegerCubic.scaled
#print axioms DistanceFields.IntegerCubic.factor
#print axioms DistanceFields.IntegerCubic.root_one
#print axioms DistanceFields.IntegerCubic.mod17
#print axioms DistanceFields.IntegerCubic.integer_example
#check DistanceFields.IntegerCubic.integer_example

-- Theorem 5, including the infinitude of field isomorphism classes.
#print axioms DistanceFields.IntegerCubic.basis_disc
#print axioms DistanceFields.IntegerCubic.disc_transfer
#print axioms DistanceFields.IntegerCubic.choose_params
#print axioms DistanceFields.IntegerCubic.different
#print axioms DistanceFields.IntegerCubic.certify
#print axioms DistanceFields.IntegerCubic.infinitely_many
#check DistanceFields.IntegerCubic.infinitely_many

#print axioms DistanceFields.IntegerCubic.min_size
#print axioms DistanceFields.IntegerCubic.edge_values
#print axioms DistanceFields.Paper.theorem_5
#print axioms DistanceFields.Planar.rank_five
#print axioms DistanceFields.Planar.triple_length
#print axioms DistanceFields.Planar.from_triangle
#print axioms DistanceFields.Planar.collinear
#print axioms DistanceFields.Planar.two_bound
#print axioms DistanceFields.Paper.theorem_6
#print axioms DistanceFields.Planar.sharp
#check DistanceFields.Paper.theorem_5
#check DistanceFields.Paper.theorem_6
#check DistanceFields.Planar.sharp

-- Statements added in the final form of version 4.
#print axioms DistanceFields.Paper.theorem_3
#print axioms DistanceFields.Paper.theorem_4
#print axioms DistanceFields.Paper.theorem_5_six_points
#print axioms DistanceFields.Paper.theorem_5_minimal
#print axioms DistanceFields.Paper.theorem_5_example
#print axioms DistanceFields.Paper.theorem_6_sharp
#print axioms DistanceFields.Paper.theorem_6_sharp_infinite
#print axioms DistanceFields.HexagonFamily.fresh
#print axioms DistanceFields.HexagonFamily.exhibits
#print axioms DistanceFields.IntegerCubic.enlarge
#check DistanceFields.Paper.theorem_3
#check DistanceFields.Paper.theorem_4
#check DistanceFields.Paper.theorem_5_six_points
#check DistanceFields.Paper.theorem_5_minimal
#check DistanceFields.Paper.theorem_5_example
#check DistanceFields.Paper.theorem_6_sharp
#check DistanceFields.Paper.theorem_6_sharp_infinite
