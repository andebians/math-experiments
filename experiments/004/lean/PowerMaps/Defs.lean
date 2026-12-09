import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic

/-!
# The relations `Rel₂` and `Rel₅`

Source of the mathematics: Arthur Fernandes, Claudio Qureshi, Lucas Reis, Sávio Ribas, *On a class
of combinatorial group invariants*, arXiv:2609.20516, https://arxiv.org/abs/2609.20516v1
(relations `∼₂` and `∼₅`, Remark `rem:P2-P5`).  Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties.  The definitions below are Lean translations of definitions of that paper; no
endorsement by its authors is implied.

## Attribution of the Lean code

The declarations `powerMapDigraph`, `powerMapDigraph_adj`, `nonempty_powerMapDigraph_iso_iff`,
`Rel₂`, `rel₂_iff`, `Rel₅`, `rel₅_iff` and `rel₅_iff_forall_equiv_zpow` below are copied, with
their names, statements and proofs, from the Lean formalisation of that paper in
`google-deepmind/formal-papers-2026`, file `arxiv/2609.20516/Papers/arxiv_2609_20516/Defs.lean`
(an AI-generated formalisation; authors according to its `formalization.yaml`: Google DeepMind).
That formalisation is licensed under the Apache License, Version 2.0 (the "License"); you may not
use these declarations except in compliance with the License.  You may obtain a copy of the
License at http://www.apache.org/licenses/LICENSE-2.0 .  Unless required by applicable law or
agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.  See the License for the
specific language governing permissions and limitations under the License.

Changes made here: the declarations live in the namespace
`PowerMaps` instead of `Papers.arxiv_2609_20516`; the file is an ordinary (non-`module`) Lean file
for Lean 4.33.1; the docstrings are reworded.  The notion `Digraph.Iso`, which that formalisation
imports from its companion library `PaperLib` (written for Lean 4.36 and not available for the
Mathlib revision pinned here), is defined below as it is there
(`PaperLib/Combinatorics/Digraph/Basic.lean` in `google-deepmind/formal-papers`, tag `v4.36.0`:
`abbrev Iso (D : Digraph V) (E : Digraph W) := RelIso D.Adj E.Adj`), so that `Rel₅` is literally
the same notion and the copied proofs compile unchanged.
-/

/-- A digraph isomorphism between `D` and `E` is a relation isomorphism `RelIso D.Adj E.Adj`
(a bijection preserving and reflecting arcs; the analogue of `SimpleGraph.Iso`).  The pinned
Mathlib has `Digraph` but no `Digraph.Iso`; this is the definition of `PaperLib`. -/
abbrev Digraph.Iso {V W : Type*} (D : Digraph V) (E : Digraph W) : Type _ :=
  RelIso D.Adj E.Adj

namespace PowerMaps

/-- The functional digraph `Γ_t(G)` of the power map `g ↦ g ^ t` (`t : ℤ`) on a group `G`:
there is an arc from `g` to `h` iff `h = g ^ t`. -/
def powerMapDigraph (G : Type*) [Group G] (t : ℤ) : Digraph G where
  Adj g h := h = g ^ t

@[simp]
theorem powerMapDigraph_adj {G : Type*} [Group G] (t : ℤ) (g h : G) :
    (powerMapDigraph G t).Adj g h ↔ h = g ^ t := by rfl

/-- Isomorphisms of power-map digraphs correspond to bijections commuting with `g ↦ g ^ t`. -/
theorem nonempty_powerMapDigraph_iso_iff {G H : Type*} [Group G] [Group H] (t : ℤ) :
    Nonempty ((powerMapDigraph G t).Iso (powerMapDigraph H t)) ↔
      ∃ f : G ≃ H, ∀ g : G, f (g ^ t) = (f g) ^ t := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toEquiv, fun g ↦ ?_⟩
    exact (φ.map_rel_iff (a := g) (b := g ^ t)).mpr rfl
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, fun {g₁ g₂} ↦ ?_⟩⟩
    simp only [powerMapDigraph_adj, ← hf g₁, Equiv.apply_eq_iff_eq]

/-- Relation `∼₂`: there is a bijection `φ : G → H` with `φ (g ^ t) = φ g ^ t` for all `g : G`
and all `t : ℤ`. -/
def Rel₂ (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ φ : G ≃ H, ∀ (g : G) (t : ℤ), φ (g ^ t) = (φ g) ^ t

theorem rel₂_iff {G H : Type*} [Group G] [Group H] :
    Rel₂ G H ↔ ∃ φ : G ≃ H, ∀ (g : G) (t : ℤ), φ (g ^ t) = (φ g) ^ t := by rfl

/-- Relation `∼₅`: `Γ_t(G) ≅ Γ_t(H)` for every `t : ℤ` (the isomorphism may depend on `t`). -/
def Rel₅ (G H : Type*) [Group G] [Group H] : Prop :=
  ∀ t : ℤ, Nonempty ((powerMapDigraph G t).Iso (powerMapDigraph H t))

theorem rel₅_iff {G H : Type*} [Group G] [Group H] :
    Rel₅ G H ↔ ∀ t : ℤ, Nonempty ((powerMapDigraph G t).Iso (powerMapDigraph H t)) := by rfl

/-- `∼₅` in terms of bijections: for every `t` there is a bijection commuting with the `t`-th
power map. -/
theorem rel₅_iff_forall_equiv_zpow {G H : Type*} [Group G] [Group H] :
    Rel₅ G H ↔ ∀ t : ℤ, ∃ f : G ≃ H, ∀ g : G, f (g ^ t) = (f g) ^ t :=
  forall_congr' (fun t ↦ nonempty_powerMapDigraph_iso_iff t)

/-- `∼₂` implies `∼₅` (the same bijection works for every `t`); own proof, the statement is part
of Lemma `lem:lat` of the paper.  So the family of `PowerMaps.Main` shows that the converse fails. -/
theorem rel₂_imp_rel₅ {G H : Type*} [Group G] [Group H] (h : Rel₂ G H) : Rel₅ G H := by
  obtain ⟨φ, hφ⟩ := h
  exact rel₅_iff_forall_equiv_zpow.mpr fun t => ⟨φ, fun g => hφ g t⟩

/-! ## Consequences of `Rel₂` used for the separation

A bijection compatible with all integer powers maps `1` to `1`, and preserves and reflects
commutation of two elements whose orders are coprime (their product generates a cyclic group
containing both). -/

section General

variable {K L : Type*} [Group K] [Group L]

/-- `φ` is compatible with all integer powers. -/
def PowCompat (φ : K ≃ L) : Prop :=
  ∀ (g : K) (t : ℤ), φ (g ^ t) = (φ g) ^ t

theorem PowCompat.map_one {φ : K ≃ L} (h : PowCompat φ) : φ 1 = 1 := by
  have := h 1 0
  simpa using this

theorem PowCompat.map_pow {φ : K ≃ L} (h : PowCompat φ) (g : K) (n : ℕ) :
    φ (g ^ n) = (φ g) ^ n := by
  have := h g n
  simpa using this

theorem PowCompat.symm {φ : K ≃ L} (h : PowCompat φ) : PowCompat φ.symm := by
  intro g t
  apply φ.injective
  rw [h]
  simp

/-- If `x ^ k = 1`, `y ^ l = 1` with `k`, `l` coprime and `x`, `y` commute, then both are powers
of `x * y`; hence their images under a power-compatible bijection commute. -/
theorem PowCompat.commute {φ : K ≃ L} (h : PowCompat φ) {x y : K} {k l : ℕ}
    (hx : x ^ k = 1) (hy : y ^ l = 1) (hkl : Nat.Coprime k l) (hxy : Commute x y) :
    Commute (φ x) (φ y) := by
  obtain ⟨u, w, huw⟩ : ∃ u w : ℤ, u * k + w * l = 1 := Nat.isCoprime_iff_coprime.mpr hkl
  have hx' : x ^ (k : ℤ) = 1 := by rw [zpow_natCast, hx]
  have hy' : y ^ (l : ℤ) = 1 := by rw [zpow_natCast, hy]
  have hzx : (x * y) ^ (w * l) = x := by
    have e : w * (l : ℤ) = 1 - u * k := by linarith
    rw [hxy.mul_zpow, zpow_mul' y, hy', one_zpow, mul_one, e, zpow_sub, zpow_one, zpow_mul' x,
      hx', one_zpow, inv_one, mul_one]
  have hzy : (x * y) ^ (u * k) = y := by
    have e : u * (k : ℤ) = 1 - w * l := by linarith
    rw [hxy.mul_zpow, zpow_mul' x, hx', one_zpow, one_mul, e, zpow_sub, zpow_one, zpow_mul' y,
      hy', one_zpow, inv_one, mul_one]
  have h1 : φ x = (φ (x * y)) ^ (w * l) := by rw [← h, hzx]
  have h2 : φ y = (φ (x * y)) ^ (u * k) := by rw [← h, hzy]
  rw [h1, h2]
  exact (Commute.refl _).zpow_zpow _ _

/-- Commutation of elements of coprime orders is also reflected. -/
theorem PowCompat.commute_iff {φ : K ≃ L} (h : PowCompat φ) {x y : K} {k l : ℕ}
    (hx : x ^ k = 1) (hy : y ^ l = 1) (hkl : Nat.Coprime k l) :
    Commute (φ x) (φ y) ↔ Commute x y := by
  constructor
  · intro hc
    have hx' : (φ x) ^ k = 1 := by rw [← h.map_pow, hx, h.map_one]
    have hy' : (φ y) ^ l = 1 := by rw [← h.map_pow, hy, h.map_one]
    have := h.symm.commute hx' hy' hkl hc
    simpa using this
  · exact h.commute hx hy hkl

/-- The separating property `Ψ` (depending on the parameter `m`): there are `u, a, j, b, v` with
`u⁴ = 1 ≠ u²`, `a ≠ 1 = a^m`, `u` and `a` commute, `j ≠ 1 = j²`, `j` and `a` commute, `b^m = 1`,
`j` and `b` do not commute, `v² = u²`, and no nontrivial `d` with `d^m = 1` commutes with `v`. -/
def Psi (m : ℕ) (K : Type*) [Group K] : Prop :=
  ∃ u a j b v : K, u ^ 4 = 1 ∧ u ^ 2 ≠ 1 ∧ a ≠ 1 ∧ a ^ m = 1 ∧ Commute u a ∧ j ≠ 1 ∧ j ^ 2 = 1 ∧
    Commute j a ∧ b ^ m = 1 ∧ ¬ Commute j b ∧ v ^ 2 = u ^ 2 ∧
    ∀ d : K, d ^ m = 1 → Commute v d → d = 1

/-- For odd `m` the property `Ψ` is invariant under `∼₂`: every commutation condition in it
involves one element of order dividing 4 and one of order dividing `m`. -/
theorem Psi.of_rel₂ {m : ℕ} (hm : Odd m) (h : Rel₂ K L) (hK : Psi m K) : Psi m L := by
  obtain ⟨φ, hφ⟩ := h
  have hφ : PowCompat φ := hφ
  obtain ⟨u, a, j, b, v, hu4, hu2, ha1, ham, hua, hj1, hj2, hja, hbm, hjb, hvu, hv⟩ := hK
  have c2 : Nat.Coprime 2 m := (Nat.coprime_two_right.mpr hm).symm
  have c4 : Nat.Coprime 4 m := by
    have : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 c2
    simpa using this
  have hv4 : v ^ 4 = 1 := by
    have : v ^ 4 = (v ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this, hvu, ← pow_mul]
    exact hu4
  refine ⟨φ u, φ a, φ j, φ b, φ v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hφ.map_pow, hu4, hφ.map_one]
  · rw [← hφ.map_pow, ← hφ.map_one]
    exact fun e => hu2 (φ.injective e)
  · rw [← hφ.map_one]
    exact fun e => ha1 (φ.injective e)
  · rw [← hφ.map_pow, ham, hφ.map_one]
  · exact hφ.commute hu4 ham c4 hua
  · rw [← hφ.map_one]
    exact fun e => hj1 (φ.injective e)
  · rw [← hφ.map_pow, hj2, hφ.map_one]
  · exact hφ.commute hj2 ham c2 hja
  · rw [← hφ.map_pow, hbm, hφ.map_one]
  · exact fun hc => hjb ((hφ.commute_iff hj2 hbm c2).mp hc)
  · rw [← hφ.map_pow, ← hφ.map_pow, hvu]
  · intro d hd hvd
    have hd' : (φ.symm d) ^ m = 1 := by rw [← hφ.symm.map_pow, hd, hφ.symm.map_one]
    have hc : Commute v (φ.symm d) := by
      refine (hφ.commute_iff hv4 hd' c4).mp ?_
      simpa using hvd
    have := hv _ hd' hc
    rw [← hφ.map_one, ← this]
    simp

end General

end PowerMaps
