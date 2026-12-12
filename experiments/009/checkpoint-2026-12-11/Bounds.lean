import Recovery
namespace Bridge

/-- Multiplicative projective height at most N, without reducing a fraction. -/
def Near (N : Nat) (x y : Int) : Prop :=
  ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ N ∧ b.natAbs ≤ N ∧ a*x = b*y

variable {N M : Nat} {x y z : Int}

theorem Near.symm (h : Near N x y) : Near N y x := by
  obtain ⟨a,b,ha,hb,ea,eb,e⟩ := h
  exact ⟨b,a,hb,ha,eb,ea,e.symm⟩

theorem Near.mono (h : Near N x y) (le : N ≤ M) : Near M x y := by
  obtain ⟨a,b,ha,hb,ea,eb,e⟩ := h
  exact ⟨a,b,ha,hb,by omega,by omega,e⟩

theorem Near.trans (h : Near N x y) (g : Near M y z) : Near (N*M) x z := by
  obtain ⟨a,b,ha,hb,ea,eb,e⟩ := h
  obtain ⟨c,d,hc,hd,ec,ed,f⟩ := g
  refine ⟨a*c,b*d,Int.mul_ne_zero ha hc,Int.mul_ne_zero hb hd,
    by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ea ec,
    by rw [Int.natAbs_mul]; exact Nat.mul_le_mul eb ed,?_⟩
  rw [Int.mul_comm a c, Int.mul_assoc, e, ← Int.mul_assoc, Int.mul_comm c b,
    Int.mul_assoc, f, Int.mul_assoc]

theorem Near.shrink (h : Near N (z*x) (z*y)) (nz : z ≠ 0) : Near N x y := by
  obtain ⟨a,b,ha,hb,ea,eb,e⟩ := h
  rw [Int.mul_left_comm a z,Int.mul_left_comm b z] at e
  exact ⟨a,b,ha,hb,ea,eb,Int.eq_of_mul_eq_mul_left nz e⟩

theorem Near.scale (h : Near N x y) (z : Int) : Near N (z*x) (z*y) := by
  obtain ⟨a,b,ha,hb,ea,eb,e⟩ := h
  exact ⟨a,b,ha,hb,ea,eb,by rw [Int.mul_left_comm a z,e,Int.mul_left_comm b z]⟩

theorem near_sign (h : x = y ∨ x = -y) : Near 1 x y := by
  rcases h with h|h
  · exact ⟨1,1,by decide,by decide,by decide,by decide,by rw [h]⟩
  · exact ⟨1,-1,by decide,by decide,by decide,by decide,by simp [h]⟩

theorem near_factor (h : x = y ∨ x = 2*y) : Near 2 x y := by
  rcases h with h|h
  · exact (near_sign (Or.inl h)).mono (by decide)
  · exact ⟨1,2,by decide,by decide,by decide,by decide,by simp [h]⟩

structure Units where
  ok : Int → Prop
  nz : ∀ x, ok x → x ≠ 0
  neg : ∀ x, ok x → ok (-x)
  dbl : ∀ x, ok x → ok (2*x)
  half : ∀ x, ok (2*x) → ok x

def GraphBound (U : Units) (k N : Nat) : Prop :=
  ∀ (a b : List Int), a.length = k/2 → b.length = (k-1)/2 →
    ∀ f : Vertex a b → Int, (∀ p q, f p = f q → p = q) →
    (∀ p q, Sparse p q → U.ok (f q - f p)) →
    ∀ p q r s, Sparse p q → Sparse r s → Near N (f q - f p) (f s - f r)

def EqBound (U : Units) (k N : Nat) : Prop :=
  ∀ xs : List Int, xs.length = k → (∀ x ∈ xs, U.ok x) → Minimal xs →
    ∀ x ∈ xs, ∀ y ∈ xs, Near N x y

theorem generic_bound {U : Units} {k : Nat} (gb : GraphBound U k N)
    {u : Int} {xs : List Int} (ok : ∀ v ∈ u :: xs, U.ok v)
    (odd : u % 2 = 1) (hm : Minimal (u :: xs)) (hs : Sep xs)
    (len : xs.length + 1 ≤ k) :
    ∀ x ∈ u :: xs, ∀ y ∈ u :: xs, Near (4*N) x y := by
  let d := k - (xs.length+1)
  let t := pad u xs d
  let a := t.take (k/2)
  let b := t.drop (k/2)
  have split : a ++ b = t := List.take_append_drop _ _
  have lt : t.length = xs.length + d := (padding odd hm d).1
  have la : a.length = k/2 := by simp only [a,List.length_take]; unfold d at lt; omega
  have lb : b.length = (k-1)/2 := by simp only [b,List.length_drop]; unfold d at lt; omega
  obtain ⟨inj,edge,read⟩ := sparse_recovery U.ok U.dbl U.neg ok odd hm hs d a b split
  have link (v : Int) (hv : v ∈ u :: xs) :
      ∃ p q : Vertex a b, Sparse p q ∧ Near 2 (2^d*v) (pos q - pos p) := by
    obtain ⟨w,⟨p,q,e,h⟩,hw⟩ := read v hv
    have sn : Near 1 w (pos q - pos p) := near_sign (by omega)
    exact ⟨p,q,e,by simpa using (near_factor hw).trans sn⟩
  intro x hx y hy
  obtain ⟨p,q,e,h⟩ := link x hx
  obtain ⟨r,s,f,g⟩ := link y hy
  have m := (h.trans (gb a b la lb pos inj edge p q r s e f)).trans g.symm
  exact (m.shrink (Int.pow_ne_zero (by decide))).mono (by omega)

end Bridge
