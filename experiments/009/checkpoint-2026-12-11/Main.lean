import Smooth

namespace Bridge

/-- The same graph at level k handles every shorter length j.
    The loss in the exponent depends on j alone. -/
theorem height_through {S : QUnits} {j k N : Nat} (lo : 2 ≤ j) (hi : j ≤ k)
    (pos : 0 < N) (gb : FixedBound S k N) :
    QEqBound S j ((4^j * (4*N))^j) :=
  (equation_lattices (k := j) (by omega)).mpr
    (fun d => graph_to_short hi pos (graph_lattices.mp (fixed_iff.mp gb) d))

theorem all_lengths (S : List Nat) (ps : Primes S) (h : 2 ∈ S)
    (k : Nat) (hk : 3 ≤ k) (L : Rows) :
    (GraphInput (sUnits S h) (arcs k) L →
      ∀ j, 2 ≤ j → j ≤ k →
        ∀ row, row ∈ solveTerms (unitTest S) j L ↔ EqRow (sUnits S h) j row) ∧
    (EqInput (sUnits S h) k L →
      ∀ row, row ∈ solveGraph (unitTest S) k L ↔ GraphRow (sUnits S h) (arcs k) row) := by
  refine ⟨?_,(exact_S_unit_transfers S ps h k hk L).2⟩
  intro input j lo hi row
  rw [solveTerms,List.mem_filter,term_correct h _ (unit_correct ps)]
  refine ⟨And.right,fun valid => ⟨?_,valid⟩⟩
  have bound : FixedBound (sUnits S h) k (limit (ratios L)) := by
    intro f inj ok p q r s e g
    apply from_palette _ (supported_nz (ok p q e)) (supported_nz (ok r s g))
    apply ratios_cover (input f inj ok) _
    · exact (diff_mem (arcs_complete k) f _).mpr ⟨p,q,e,rfl⟩
    · exact (diff_mem (arcs_complete k) f _).mpr ⟨r,s,g,rfl⟩
    intro v hv
    obtain ⟨i,t,st,rfl⟩ := (diff_mem (arcs_complete k) f _).mp hv
    exact supported_nz (ok i t st)
  have small := height_through lo hi (by unfold limit; omega) bound
  obtain ⟨xs,len,ok,hm,y,hy,rfl⟩ := valid
  apply words_cover (by simpa using len)
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact in_palette (small xs len ok hm x hx y hy) (supported_nz (ok y hy))

#print axioms height_through
#print axioms all_lengths
end Bridge
