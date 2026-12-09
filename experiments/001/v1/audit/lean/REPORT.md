# Audit of the Lean formalisation cited in `paper/gridhp.tex`

> Note added on publication (by the main session, not by the auditor). This report was returned as
> a message by a separate instance of the model and is reproduced unchanged, except that the opening
> remark about how the report was delivered was removed (with the numbering of the remaining
> remark) and that absolute paths of the local research directory were made relative. In this
> repository `lean/full/GridHP/` is `lean/GridHP/`, `paper/gridhp.tex` is `note.tex`, and
> `audit/lean/` is this directory. The published Lean files are byte-identical to the audited ones
> (`sources.sha256`). What was done about each finding is listed in `../../audit.html`. The files
> `Scratch3.lean` and `Scratch5.lean` of this audit were afterwards added to the Lean project as the
> modules `GridHP.Audit.Statements` and `GridHP.Audit.Lists`. The last version of the note that was
> audited (sha256 `e64da5e5...`) is `note_audited_version.tex` in this directory.

Date: 8 December 2026. Scope: the twelve modules in `lean/full/GridHP/` against the note `paper/gridhp.tex`. `RESULT.md`, `README.md`, `ledger/`, `logs/` and other `audit/` subdirectories were not read.

**One thing to know first.**

**The note changed three times while I was auditing.** I first read sha256 `80c965ae...` (08:07), then `a1af2c53...` (08:37, Section 8 rewritten, Remark 11 replaced, Limitations extended), then `e64da5e5e5519c79af00b93bdc48da0e6e17d346d1f620d8d3cb0198508c2ff5` (08:43:55, one sentence added under 'Computations'). **Everything below refers to that last version**; I redid all note-dependent checks against it. `paper/gridhp.pdf` on disk (08:39:30) is older than the tex.

No source file was modified (`shasum -c sources.sha256`: 12 of 12 OK at the end). `formal-conjectures` is untouched (`git status --short` empty, manifest hash unchanged). No process is left running.

## 0. Verdict

- **(A) Problems that make a claim of the note false or unsupported: none found.**
- All twelve modules compile from a clean state with no error and no warning. Every `#print axioms` line is `[propext, Classical.choice, Quot.sound]`, and the same holds for the union over all 751 constants of the development. A kernel replay with `leanchecker` succeeds.
- There is no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, custom notation, macro, instance, `set_option` or `Classical` trick.
- `exact_formula` is Theorem 1 for all boxes with `r >= 1` and all sides `>= 2`. `optimal_iff_even`, `optimal_iff_odd`, `optimal_iff_two_odd` are Theorem 10 (a), (b), (c) in the displayed forms, and together they cover every such box exactly once.
- All 14 Lean items displayed in Section 8 are token-identical to the sources.
- (B) has four minor discrepancies, (C) five caveats, (D) cosmetic remarks. None affects the truth of what is formalised.

## 1. Task 1: rebuild from scratch

After `rm -f GridHP/*.olean` I ran `./build.sh Upper ListModel Reps RepChain EFib Pairs ClassPath Doubling Exists TwoOdd Main Extremal`. Full output is in `audit/lean/build.log`: exit 0, 68 s, twelve `== GridHP/<m>.lean` headers, no error, no warning. There are exactly eleven axiom lines, each ending `depends on axioms: [propext, Classical.choice, Quot.sound]`:

| module | constants printed |
|---|---|
| Upper | `GridHP.length_le_of_even`, `GridHP.length_le_of_odd`, `GridHP.sum_W`, `GridHP.box234_le`, `GridHP.box234` |
| Exists | `GridHP.LM.exists_path` |
| TwoOdd | `GridHP.length_le_two_odd` |
| Main | `GridHP.exact_formula` |
| Extremal | `GridHP.optimal_iff_even`, `GridHP.optimal_iff_odd`, `GridHP.optimal_iff_two_odd` |

The rebuilt `.olean` files are bit-identical to those present before (`oleans_before.sha256` equals `oleans_after.sha256`).

Versions actually used:
- `lean --version` in `lean/full`: `Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`; `lean-toolchain` is `leanprover/lean4:v4.33.1`; Lake 5.0.0-src+819816b.
- Mathlib: manifest `rev 0df444a360eaa60ab8c11dca51a86af692955474`, `inputRev v4.33.1`. The checkout is at that commit, `git describe --tags --exact-match` gives `v4.33.1`, and the tree is clean.
- The GridHP files import only `Mathlib` (`Upper.lean:1`, `ListModel.lean:1`) and each other.

The note's "Lean 4 (version 4.33.1) with Mathlib (tag v4.33.1)" is correct.

## 2. Task 2: scan

**Textual scan (word match, 12 files).** None of these occur: `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, `notation`, `macro`, `syntax`, `elab`, `instance`, `attribute`, `set_option`, `local`, `scoped`, `universe`, `Classical`, `csimp`, `#exit`, `autoImplicit`.

What does occur:
- **`variable` lines.** `Upper.lean:103`, `Main.lean:28`, `Extremal.lean:42`: `variable {r : ℕ} (n : Fin r → ℕ)`. `TwoOdd.lean:96`: `variable (n : Fin 2 → ℕ) (a b : Fin 2)`. `ClassPath.lean:122`: `variable {es os : List ℕ} {L1 L2 Rc : List V}`. They bind data only; no hypothesis is hidden. `#check @GridHP.exact_formula` gives `∀ {r : ℕ} (n : Fin r → ℕ), 0 < r → (∀ (i : Fin r), 2 ≤ n i) → IsGreatest (GridHP.lengths n) (↑(GridHP.S n) - GridHP.excess n)`. No auto-bound implicit appears in any main statement.
- **`decide`.** As the function `Prop → Bool` in `cls` (`Upper.lean:164`). As a tactic on `Fin 2` facts (`TwoOdd.lean:33`, `:38`) and on the box 2x3x4 (`Upper.lean:399-400`). `decide +kernel` twice (`Upper.lean:421`, `:436`). These are kernel evaluations (no `Lean.ofReduceBool`) and serve only `box234`, which none of the four theorems uses.
- **Noncomputable parts.** `noncomputable def idx / es / os` (`Main.lean:256, 259, 262`) and `choose p hp using hex` (`Main.lean:230`), inside the proof of the lower bound only (see C1).
- **Other.** `@[simp]` on 43 proved lemmas, `abbrev V := List ℤ` (`ListModel.lean:14`), three `structure ... : Prop`.
- **Unicode.** 38 distinct non-ASCII characters, all ordinary Lean/Mathlib symbols. No look-alike letters in declared names, no zero-width or bidi characters.

**Environment scan (`Scratch1.lean`).**
- 751 constants in `GridHP.*`: 528 theorems, 203 definitions, 3 structures with constructors and recursors, and 11 compiler auxiliaries `GridHP.LM.<f>._unsafe_rec` (a by-product of structural recursion, referenced by no proof). There is no axiom, no `opaque`, and no user `unsafe` or `partial` definition.
- The union of axioms over all 751 constants is `{propext, Classical.choice, Quot.sound}`. `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Lean.reduceBool`, `Lean.reduceNat` are not reachable.
- The cone of the four theorems has 9481 constants (605 from GridHP). Besides the three axioms, the only non-standard ones are two `opaque` constants of Lean core: `Lean.opaqueId` (via `List.isChain_map → List.twoStepInduction._proof_1`) and `String.Internal.append` (via `omega`'s `Lean.Omega.IntList.get`). Neither comes from GridHP.
- `implemented_by`: none. `extern`: none. Instances: none.
- Only 9 constants lie outside the namespace `GridHP` (private `match_1` auxiliaries). Nothing from Mathlib or core is redefined: `IsGreatest`, `upperBounds`, `Function.Bijective`, `Even`, `Odd`, `Fin.castSucc`, `Fin.succ`, `Fin.last` in the statements are the library ones (`@IsGreatest Int Int.instLEInt ...` under `pp.explicit`).
- `check_decls.py`: all 322 declarations visible in the source text (273 theorems, 45 defs, 1 abbrev, 3 structures) exist in the compiled environment with the expected kind, and there is no unterminated comment. Nothing that looks like a theorem is hidden from the compiler.

## 3. Task 3: statement fidelity

### 3.1 `lengths n` and `IsGreatest (lengths n) (S n - excess n)`

`Main.lean:37-39`:
```
def lengths : Set ℤ :=
  {L | ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)), Function.Bijective p ∧
        L = ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)}
```
`Main.lean:352-353`:
```
theorem exact_formula (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) :
    IsGreatest (lengths n) ((S n : ℤ) - excess n) := by
```
- **Vertex type.** `∀ i, Fin (n i)` is the box with 0-based coordinates. `dist1` (`Upper.lean:112`, `∑ i, |((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)|`) is computed in `ℤ` with no truncated subtraction, and is invariant under the shift to the note's 1-based coordinates.
- **Orderings.** `p` is a bijection `Fin (m + 1) → D`; the sum is over `t = 0..m-1` of `d(p_t, p_{t+1})`.
- **`m` is forced.** Bijectivity gives `m + 1 = ∏ i, n i` (`Main.card_eq_prod`, `Main.lean:48-49`; my `audit_m_forced`).
- **Exactly all orderings.** I proved that `lengths n` equals the set of lengths of all duplicate-free lists containing every vertex (`Audit.lengths_eq_lengthsList`, `Scratch5.lean`).
- **`IsGreatest`.** `IsGreatest s a` is Mathlib's `a ∈ s ∧ a ∈ upperBounds s` for the standard order of `ℤ`: some ordering has length `S - excess` and none is longer. That is exactly `M(D) = S(D) - c(D)`.
- **Not vacuous.** Under `hr`, `hn` the set is nonempty (`audit_nonempty`). I instantiated the theorem: `IsGreatest (lengths ![2, 3, 4]) 101`, and likewise 5 for `![2, 2]`, 32 for `![2, 5]`, 11 for `![5]` (`Scratch2.lean`).

### 3.2 `S n` = S(D)

`Upper.lean:357`: `def S : ℕ := ∑ i, (∏ j, n j) / n i * (n i ^ 2 / 2)`. Under `pp.explicit` the summand is `HMul (HDiv (∏ j, n j) (n i)) (HDiv (HPow (n i) 2) 2)` in `ℕ`, i.e. `(N / n_i) * ⌊n_i^2/2⌋`. The first division is exact for positive sides: `Audit.S_eq` proves `S n = ∑ i, (∏ j ∈ univ.erase i, n j) * (n i ^ 2 / 2)`.

### 3.3 `excess n` = c(D)

`Main.lean:31-34`:
```
def excess : ℤ :=
  if (E n).card = 0 then 1
  else if r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2 then 2
  else ((E n).card : ℤ) + 2 ^ ((E n).card - 1) - 1
```
- **Second branch.** Under `hn` it is equivalent to "r = 2, one side is 2, the other is odd" (`Audit.exc_iff'`): `(r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2) ↔ (r = 2 ∧ ∃ a b : Fin r, a ≠ b ∧ n a = 2 ∧ Odd (n b))`. Without `hn` the Lean condition would also accept 2x1, which the hypothesis excludes.
- **Natural subtraction.** The exponent is `@HSub.hSub Nat Nat Nat (card (E n)) 1`, but the third branch is reached only when `(E n).card ≠ 0`, so nothing is truncated. `Audit.excess_spec` proves: `k = 0 → excess n = 1`; `2 x odd → excess n = 2`; otherwise `2 * excess n = 2 * k + 2 ^ k - 2`.
- **Numerical cross-check.** Lean's `S` and `excess` were evaluated for 2207 side lists: all lists with entries 2..9 in dimensions 1-3, 2..7 in dimension 4, 2..4 in dimension 5, 2..3 in dimension 6, and 10..13 in dimensions 1-2. Every order of the sides occurs; 8 are 2 x odd and 173 have k = 0. Compared with an independent Python implementation of Theorem 1: 0 mismatches (`check_tables.out`).

### 3.4 `X`, `W`, `cls`, `loss2`

- `Upper.lean:106`: `def X (i : Fin r) (v : ∀ i, Fin (n i)) : ℤ := 2 * ((v i : ℕ) : ℤ) - ((n i : ℤ) - 1)`, the note's `x_i = 2 v_i - n_i - 1` after the shift to 0-based coordinates. `Upper.lean:109`: `def W (v : ∀ i, Fin (n i)) : ℤ := ∑ i, |X n i v|`.
- `Upper.lean:163-164`: `def cls (i0 : Fin r) (v : ∀ i, Fin (n i)) : Fin r → Bool := fun i => decide (Even (n i)) && xor (decide (0 < X n i v)) (decide (0 < X n i0 v))`. For even `i0` this records, per even side, whether `x_i` and `x_{i0}` differ in sign (both are odd, hence non-zero). Equal `cls` iff `σ(u) = σ(v)` or `σ(u) = -σ(v)`: this is `cls_eq_iff` (`Extremal.lean:186-188`), and I re-proved it with `Int.sign` (`Audit.cls_eq_iff_sign`). So `cls` does encode the class `{σ(v), -σ(v)}`.
- `Extremal.lean:45`: `def loss2 (u v : ∀ i, Fin (n i)) : ℤ := W n u + W n v - 2 * dist1 n u v`. That this is twice the note's `λ` is Lemma 3, which Lean does not contain (see B2). I defined `λ` as in the note and proved `loss2 n u v = 2 * lam n u v` (`Audit.loss2_eq_two_lam`).
- **Independent check.** For 13 boxes (including 2x3x4, 3x4x2x2, 2x2x2x2, 2x5, 5x2) Lean's `X`, `W`, `dist1`, `loss2`, `cls` were dumped for all vertices and all pairs and compared with a Python implementation of the note's definitions in 1-based coordinates. All agree: `loss2 = 2λ`, the `cls` partition equals the class partition, there are `2^(k-1)` classes, and `∑ W = S`.

### 3.5 The three equivalences and Theorem 10

(a) `Extremal.lean:259-269`:
```
theorem optimal_iff_even (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0))
    (hex : ¬ (r = 2 ∧ (E n).card = 1 ∧ ∃ i, n i = 2))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n ↔
      W n (p 0) = (E n).card ∧ W n (p (Fin.last m)) = (E n).card ∧
      (∀ t : Fin m, cls n i0 (p t.castSucc) = cls n i0 (p t.succ) →
          loss2 n (p t.castSucc) (p t.succ) = 0) ∧
      (∀ t : Fin m, cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ) →
          loss2 n (p t.castSucc) (p t.succ) = 2) ∧
      (univ.filter fun t : Fin m => cls n i0 (p t.castSucc) ≠ cls n i0 (p t.succ)).card
          = 2 ^ ((E n).card - 1) - 1 := by
```
- **Hypotheses.** `hi0` gives `k >= 1`; `hex` is "not 2 x odd" by 3.3.
- **Left side.** `ℓ(π) = S(D) - c(D)`, which is `M(D)` by `exact_formula`.
- **Conjuncts.** 1-2 are (E1): `w = k` is the definition of central (coordinate form: `W_eq_card_iff`, `Extremal.lean:224-225`). 3 is (E3) (`loss2_eq_zero_iff`, `:149-150`). 4 is (E4) (`loss2_eq_two_iff`, `:163-165`). 5 is the first form of (E2), an equation in `ℕ` with no truncation since `k >= 1`.
- **Not vacuous.** Applied to `path234` of `Upper.lean` it yields all five conjuncts for 2x3x4 (`Scratch2.lean`, section 5).

(b) `Extremal.lean:349-353`:
```
theorem optimal_iff_odd (hr : 0 < r) (hn : ∀ i, 2 ≤ n i) (hodd : ∀ i, Odd (n i))
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - excess n ↔
      W n (p 0) + W n (p (Fin.last m)) = 2 ∧
      ∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 := by
```

(c) `Extremal.lean:428-433`:
```
theorem optimal_iff_two_odd (n : Fin 2 → ℕ) (a b : Fin 2) (hab : a ≠ b) (ha : n a = 2)
    (hb : Odd (n b)) (hb3 : 3 ≤ n b)
    (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i)) (hp : Function.Bijective p) :
    ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ) = (S n : ℤ) - 2 ↔
      W n (p 0) + W n (p (Fin.last m)) = 4 ∧
      ∀ t : Fin m, loss2 n (p t.castSucc) (p t.succ) = 0 := by
```
- Both orders 2 x n and n x 2 are covered (`a`, `b` are arbitrary distinct indices).
- `hb3` is consistent: an odd side `>= 2` is `>= 3`. In the proof it serves only positivity of the sides (through `omega`, line 436).
- `S n - 2` equals `S n - excess n` here: `Audit.excess_two_odd` proves `excess n = 2` from exactly these hypotheses.

**Coverage.** From the three theorems I derived one statement with a case split valid for every box with `hr`, `hn` (`Audit.optimal_iff_all`, `Scratch3.lean`). Each box falls under exactly one of (a), (b), (c).

**Sum form versus set form in (b), (c).** Lean has the sums `= 2` and `= 4`; the theorem has `{0,2}` and `{1,3}`. The current Limitations paragraph lists this passage as not formalised, which is accurate. I proved it (`Audit.W_parity`, `Audit.ends_odd`, `Audit.ends_two_odd`).

**The note's wording, including the unformalised parts.** For all 15 boxes with `N <= 9` (side orders counted) I enumerated every ordering in Python and tested the theorem as printed, including the "consecutive" form of (E2), the 'that is' descriptions and the set forms. There are 0 disagreements with optimality (`check_thm10.out`). The counts 8, 28, 464, 48 are reproduced.

**Revised Remark 11.** The four 2x4 orderings were evaluated with Lean's own `dist1`, `W`, `cls`, `loss2` (`Scratch6.lean`, both reference sides) and independently in Python (`check_remark11.out`):

| ordering | length | only condition violated |
|---|---|---|
| `(11,23,12,24,13,21,14,22)` | 20 | (E1) |
| `(12,13,11,14,21,24,22,23)` | 16 | (E2), 6 class changes |
| `(12,11,23,24,13,14,21,22)` | 13 | (E3) |
| `(23,12,24,11,21,14,22,13)` | 19 | (E4), the step has loss 3 |

`(23,12,24,11,14,21,13,22)` has length 21 and satisfies (E1)-(E4); its step 11→14 joins two vertices of weight 4 with loss 1. All of this matches the note.

### 3.6 Is the list of non-formalised items accurate and complete?

**Accurate.** The sources contain no statement about classes being consecutive, no "centre / neighbour" or "middle layer" description, nothing on `κ_r` or `U_r`, and nothing of Remark 11.

**Not complete in the strict sense.** Also not formalised, and not listed:
- Lemma 3 with the loss `λ` as defined in Section 3 (B2).
- The exact number `2^(k-1)` of classes (B4).
- The two "then ..." remarks after Theorem 10.
- The reduction for sides of length 1 (C2).
- Example 9.

None of these is claimed to be formalised.

### 3.7 ASCII renderings in Section 8, token by token

`compare_ascii.py` compares the three verbatim blocks with the sources after the transliteration ℕ→`N`, ℤ→`Z`, ∑→`sum`, ∏→`prod`, ∧→`/\`, ∃→`exists`, ∀→`forall`, →→`->`, ↔→`<->`, ≤→`<=`, ≠→`!=`, ¬→`Not`.

Result: **all 14 displayed items have identical token sequences and identical line breaks**, and the blocks contain nothing else (957 tokens, all accounted for).

| item | source | tokens |
|---|---|---|
| `variable {r ...` | `Upper.lean:103` (same line at `Main.lean:28`, `Extremal.lean:42`) | 14 |
| `def X` | `Upper.lean:106` | 46 |
| `def W` | `Upper.lean:109` | 26 |
| `def dist1` | `Upper.lean:112` | 44 |
| `def E` | `Upper.lean:115` | 18 |
| `def cls` | `Upper.lean:163-164` | 61 |
| `def S` | `Upper.lean:357` | 27 |
| `def excess` | `Main.lean:31-34` | 66 |
| `def lengths` | `Main.lean:37-39` | 57 |
| `def loss2` | `Extremal.lean:45` | 32 |
| `exact_formula` | `Main.lean:352-353` | 37 |
| `optimal_iff_even` | `Extremal.lean:259-269` | 259 |
| `optimal_iff_odd` | `Extremal.lean:349-353` | 127 |
| `optimal_iff_two_odd` | `Extremal.lean:428-433` | 143 |

The only differences are:
1. the twelve transliterations (`!=` is discussed in D1);
2. omissions: docstrings, `:= by` with the proofs, `open Finset`, `namespace GridHP`;
3. the items come from three files and are shown as one block.

The sentence "the Lean text is copied from the sources with the unicode symbols written in ASCII" is correct.

### 3.8 Which module proves what; the constructions

- **`Upper`.** `length_le_of_odd` (`Upper.lean:388-390`) is Proposition 5(a); `length_le_of_even` (`:379-382`) is 5(b). Lemma 4 is not stated there (B1).
- **`TwoOdd`.** `length_le_two_odd` (`TwoOdd.lean:131-134`) is Proposition 5(c).
- **`reps`** (`RepChain.lean:118-120`): `reps (n :: os) = stepR n (zeros os) (reps os) (reps os)`, with `stepR n c R Q = fib (pos n) (R.map neg ++ [c] ++ Q.reverse) ++ Q.map (fun v => (0 : ℤ) :: v)` (`:14-15`). This is `R(B) = Φ(-R', 0, rev R'), (0, ρ^1), ..., (0, ρ^p)`.
- **`reps'`** (`RepChain.lean:123`): `stepR n (zeros os) (reps os) (reps os).reverse`, which is `R*(B)`. Properties: `repChain_reps`, `repChain_reps'` (`:128`, `:136`), `reps'_junction` (`EFib.lean:38-39`).
- **`fibE`** (`EFib.lean:72-74`) is `F`, in one fixed order ending in `(1,...,1,z)` (`getLast?_fibE`, `:158-159`). **`pairsA`, `pairsB`** (`Pairs.lean:12, 14`) are `Z^±`, `Z^∓`.
- **`GP`** (`ClassPath.lean:87-88`), with `GPg cA F1 D F2 F3 = cA :: (pairsB (F1 ++ D ++ F2) ++ neg cA :: pairsA F3)` (`Pairs.lean:100-101`), is `G(L1, L2, L3)`. The hypotheses of Lemma 7, including the extra one for `a = 1`, are `GPData` (`ClassPath.lean:108-118`). Conclusions: `isChain_GP`, `nodup_GP`, `mem_GP`, `length_GP`, `getLast?_GP_nil`, `getLast?_GP_of`.
- **`dbl`** (`Doubling.lean:94`): `def dbl (j : ℕ) (T : List V) : List V := T ++ T.reverse.map (negExc j)`, where `negExc j` negates every coordinate except position `j` (`:15-18`). This is the doubling step.
- **`LM.exists_path`** (`Exists.lean:218-222`) is Proposition 8 in the list model. Its cases use the orderings of the note's proof: `zeros os :: pairsA (reps os)`; `gpData_one`; `gpData_two` under `4 ≤ ne ∨ os ≠ []`; `gpData_std`; then `k - 1` doublings.
- **Evaluation (`Scratch4.lean`).** `zeros [3,3] :: pairsA (reps [3,3])` in original coordinates is `22,31,13,32,12,33,11,23,21`. `dbl 0 (GP [2,4] (zeros [3]) ((reps [3]).map neg) [] (reps [3]))`, with the sides put back in the note's order, is the 24-term sequence of Example 9, term by term.
- **`Main`.** Transfer (`exists_path_of_list`, `Main.lean:212-218`; `cost_eq`, `:310`), then `upper_bound` (`:64-66`), `lower_bound` (`:337-339`), `exact_formula`.
- **`Extremal`.** Theorem 10.

The Section 8 claims about `reps`, `reps'`, `fibE`, `pairsA`, `pairsB`, `GP`, `dbl` are correct. The exceptions to the module list are B1 and B3.

### 3.9 "about 3,200 lines"

`wc -l GridHP/*.lean` gives 3188 lines, comments and blank lines included. Correct.

## 4. Task 4: sanity tests (`Scratch2.lean`, exit 0)

`#eval` and `by decide` both work on the definitions, so they are computable and use no classical decidability.

| expression | value |
|---|---|
| `S ![2,3,4]`, `excess ![2,3,4]`, difference | 104, 3, 101 |
| `excess` of `![2,5]`, `![5,2]`, `![3,3]`, `![2,2]`, `![4]`, `![2,3,3]`, `![2,2,5]` | 2, 2, 1, 3, 1, 1, 3 |
| `S - excess` of `![3,3,3]`, `![4,4,4]`, `![2,2,2,2]`, `![2,4]`, `![2,3]` | 107, 378, 53, 21, 12 |
| `dist1 ![2,3,4] (0,0,0) (1,2,3)` | 6 |
| `X` of `(0,0,0)`, of `(1,1,2)` in `![2,3,4]` | `[-1,-2,-3]`, `[1,0,1]` |
| `W` of `(0,0,0)`, `(1,1,2)`, `(1,2,3)` | 6, 2, 6 |
| `loss2` of `(1,1,2),(0,0,0)` and of `(0,0,0),(0,0,1)` | 0, 8 |

- **Specialised theorem.** `audit_box234 : IsGreatest (lengths ![2, 3, 4]) 101` (standard three axioms), `audit_box22` (5), `audit_box25` (32), `audit_path5` (11).
- **Brute force independent of Lean and of the project's programs.** Held-Karp with `|x - y|` on original coordinates, itself validated against plain enumeration for 14 tiny boxes (`check_perm.out`). For 32 boxes with `N <= 20` (including 2x3, 2x5, 2x7, 2x9, 3x3, 3x5, 2x2x2x2, 2x3x3, 2x2x5, 4x5) the true maximum equals Lean's `S - excess` in every case.
- **Attempts to derive something absurd: none succeeded.** I obtained only the expected boundary facts: `lengths n = ∅` if a side is 0 (`audit_empty`), and the statement of `exact_formula` is false for `r = 0` and for `![1]` (`audit_r0`, `audit_side1`).
- **Hypotheses of the three `optimal_iff_*` theorems are satisfiable**, and both sides are attained (2x3x4, 2x3, 3x3).

## 5. Task 5: further checks

- **Kernel replay.** `leanchecker -v GridHP` (toolchain binary, same `LEAN_PATH`) replayed all twelve modules, exit 0 (`leanchecker.out`, 4 min 52 s). Mathlib was loaded from its `.olean` files, not re-checked.
- **The axiom check is sensitive.** A broken intermediate version of one of my scratch files showed `sorryAx` in `#print axioms` at once.
- **Small assertions of the revised note, evaluated in Lean (`Scratch6.lean`).** For `k = 1` there is one `cls` value (4x3, 2x5). In 2x2x2 every vertex has `W = 3 = k`.
- **`build.sh` hides nothing.** It uses `|| rc=1` and propagates the exit code.

## 6. Findings

### (A) Problems that make a claim of the note false or unsupported

**None found.** In particular these claims of Section 8 hold as stated: the versions; the three verbatim blocks; "No proof uses `sorry`"; "the four theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`"; "about 3,200 lines"; the interpretation of `X`, `W`, `dist1`, `E`, `S`, `excess`, `lengths`, `cls`; the role of `W_eq_card_iff`, `loss2_eq_zero_iff`, `loss2_eq_two_iff`, `cls_eq_iff`; and the identification of `reps`, `reps'`, `fibE`, `pairsA`, `pairsB`, `GP`, `dbl`.

### (B) Discrepancies between note and Lean source (all minor)

**B1. Lemma 4 is attributed to `Upper`, but the cost identity is proved in `Extremal`.** The note (tex l. 543) says "`Upper`: Lemma 4 and Proposition 5(a),(b)". `Upper.lean` has only the ingredients: `sum_adjacent` (`:34-35`) and `theorem sum_W (hn : ∀ i, 0 < n i) : ∑ v, W n v = (S n : ℤ)` (`:359`), used in inequality form in `abstract_bound` (`:70-76`). The identity is `Extremal.lean:124-128`:
```
theorem key_identity (hn : ∀ i, 0 < n i) (m : ℕ) (p : Fin (m + 1) → ∀ i, Fin (n i))
    (hp : Function.Bijective p) :
    2 * ∑ t : Fin m, dist1 n (p t.castSucc) (p t.succ)
      = 2 * (S n : ℤ) - W n (p 0) - W n (p (Fin.last m))
        - ∑ t : Fin m, loss2 n (p t.castSucc) (p t.succ) := by
```
For loss-free chains in the list model it is `plen_of_chain` (`ListModel.lean:191-192`). Suggested wording: "`Upper`: Proposition 5(a),(b); `Extremal`: Lemma 4 (`Extremal.key_identity`) and Theorem 10".

**B2. "`loss2` is twice the loss λ" rests on Lemma 3, which is not formalised and not listed under Limitations.** `Extremal.lean:45` defines `loss2` by the identity of Lemma 3 (`W n u + W n v - 2 * dist1 n u v`). The note's `λ` (sum of minima over clashes) does not occur in Lean. Only `λ = 0` and `λ = 1` are tied to coordinates (`loss2_eq_zero_iff`, `loss2_eq_two_iff`), which is all Theorem 10 needs. The statement is true; proofs are in `Scratch3.lean` (`loss2_eq_two_lam`, `lemma_step`, `lam_eq_zero_iff`, `lam_eq_one_iff`). Suggest adding Lemma 3 to the list.

**B3. Two auxiliary statements of Section 5 are formalised in a weaker form than printed.**
- *Lemma 6.* "The last term of `R(B)` is `(0,...,0,2)`." Lean has only its weight, `EFib.lean:19-20`: `theorem wt_last_reps : ∀ {os : List ℕ}, (∀ n ∈ os, Odd n ∧ 3 ≤ n) → ∀ b ∈ (reps os).getLast?, wt b = 2`.
- *Induction for `k >= 2`* (revised text: "ends at `t_j = ν_j(c+)`, and exactly `2^j - 1` of its steps have loss 1 while all its other steps are loss-free"). Lean's invariant, `Doubling.lean:116-118`, is: `last : ∃ t, T.getLast? = some t ∧ (∀ i < es.length, |cj i t| = 1) ∧ (0 < j → wt t = es.length) ∧ 2 * (T.map wt).sum - plen T = es.length + wt t + 2 * (2 ^ j - 1)`. It records that the last vertex is central and the total loss, not the endpoint itself and not the distribution over steps.

Both suffice for Proposition 8. For the final ordering the per-step structure follows from `optimal_iff_even`.

**B4. "There are `2^(k-1)` classes" (Section 4).** Lean has only the inequality that is used, `Upper.lean:216-217`: `theorem card_classes (hn : ∀ i, 2 ≤ n i) (i0 : Fin r) (hi0 : Even (n i0)) : 2 ^ ((E n).card - 1) ≤ (univ.image (cls n i0)).card`. Equality matters only for the "consecutive" form of (E2), already listed as not formalised.

*Resolved since the 08:07 version, for the record.* Parts (b), (c) and the definitions `X`, `W`, `dist1`, `E`, `cls`, `loss2` are now displayed, and the passage from the sum form to the endpoint descriptions is now listed under Limitations. Both were open points against the first version I read.

### (C) Weaknesses or caveats a reader should be told about

**C1. The lower bound is an existence statement obtained with classical choice; no Lean theorem names an optimal ordering.**
- `exact_formula` contains `∃ (m : ℕ) (p : ...), Function.Bijective p ∧ ...`.
- The witness in the box comes from `choose p hp using hex` (`Main.lean:230`).
- The order of the sides comes from `noncomputable def idx : List (Fin r) := (E n).toList ++ (univ \ E n).toList` (`Main.lean:256`).
- In the list model the statements are existential too (`LM.exists_path`, `Exists.lean:218-222`; `theorem Stage.iterate ... : ∀ j, j < es.length → ∃ T', Stage es os j T'`, `Doubling.lean:188-189`).

The abstract's "explicit optimal orderings for every box ... are formalised" is true in this sense: the constructions are explicit computable definitions, they are the witnesses used in the proofs, and evaluated they reproduce Example 9. It is not a theorem "this named ordering is optimal" in original coordinates.

**C2. `hr : 0 < r` and `hn : ∀ i, 2 ≤ n i` are necessary; boxes with a side of length 1 are outside the formal result.**
- The formal statement is false for `r = 0` and for `![1]`.
- Lean's `S n - excess n` is 0 for `![2,1]` (true maximum 1) and 33 for `![1,2,5]` (true maximum 32).

This agrees with the note ("all formulas below refer to the box without such sides"). The reduction itself is not formalised.

**C3. Trust base and build.** `lean/full` is not a Lake project: it has no lakefile and no manifest of its own. `build.sh` compiles file by file with `lean -o` against the Mathlib built in `../../../formal-conjectures`, and the caller must supply the module order. The result rests on those pre-built Mathlib `.olean` files (tagged commit, clean tree), which I neither rebuilt nor replayed.

**C4. `cls` depends on the reference side `i0`.** `optimal_iff_even` holds for every even `i0`, and the partition is independent of `i0` by `cls_eq_iff`. The Lean statement is "for each reference side", not a statement about classes as sets.

**C5. Two formal proofs do not follow the note's argument.** `optimal_iff_two_odd` excludes the case (1,1) modulo 4 (`Extremal.step_dvd`, `Extremal.sum_X_two`, described in `Extremal.lean:27-33`); the note counts sign changes of `x_1`. The doubling induction is done with total cost (B3). The statements proved are the same, but the formal proofs do not certify the wording of these two arguments.

### (D) Cosmetic remarks

- **D1.** The ASCII text is not valid Lean. `!=` (in `optimal_iff_even` twice and in `(hab : a != b)`) is Lean's Boolean `bne`, where the source has `≠`. `N`, `Z`, `sum i,`, `prod j,` are not Lean syntax. Consider adding "(`!=` stands for `≠`)".
- **D2.** `optimal_iff_two_odd` is stated with `(S n : ℤ) - 2` and `hb3 : 3 ≤ n b` instead of `excess n` and `hn`. This is equivalent (`Audit.excess_two_odd`), but a sentence saying so would help the reader.
- **D3.** The conjuncts of `optimal_iff_even` are in the order (E1), (E3), (E4), (E2).
- **D4.** `Upper.lean:13` cites another document's numbering ("see RESULT.md, Proposition 5.1 and Lemma 4.2"). `Upper.lean:22` says the file is a verbatim copy of `lean/GridHP.lean` except for that paragraph, which is true (they differ only in lines 22-25).
- **D5.** `Upper.lean:395` and `:438` cite "arXiv:2611.19908" in docstrings; not verifiable offline.
- **D6.** 52 named constants are not used by the four theorems. Among them: `box234`, `box234_le`, `tbl234`, `path234` (a different optimal ordering of 2x3x4 than Example 9), `W_eq_card_iff`, `cls_eq_iff`, `loss2_eq_zero_iff`, `loss2_eq_two_iff`, `exists_path_of_length`, `length_le`. All have the same three axioms.
- **D7.** In the list model `dd`, `lf`, `wa` return junk values on lists of different lengths (`ListModel.lean:22-40`). This is irrelevant to the final statements.
- **D8.** `paper/gridhp.pdf` (08:39:30) predates the last change of the tex (08:43:55).

## 7. What I did not check

- Mathlib and the Lean kernel themselves, and the pre-built Mathlib `.olean` files (no rebuild, no `leanchecker --fresh`, no second independent checker).
- The published repository and web page (no network): whether the files there are the files audited here.
- The note's own programs, logs and counts under 'Computations' ("59 boxes", "30,168", "10,232", "52 boxes", and the sentence added at 08:43). I ran only my own checks (32 boxes with `N <= 20`, 15 boxes with `N <= 9`). The numbers 59 (sorted boxes, `N <= 27`), 52 (sorted, `N <= 24`) and 15 (`N <= 9`, side orders counted) are arithmetically consistent with the families described.
- The prose proofs of the note, Corollary 2, Section 7, and all statements about the literature.
- The PDF beyond the numbering of statements, which I checked on the 08:07 PDF only.
- Any later version of the note than sha256 `e64da5e5...`.

## 8. Files of this audit

Everything is in `audit/lean/`:
- `build.log`, `leanchecker.out`, `sources.sha256`, `oleans_before.sha256`, `oleans_after.sha256`
- `Scratch1.lean/.out`: elaborated statements, `#print` of the definitions, environment scan
- `Scratch2.lean/.out`: concrete values, instances of the four theorems, boundary cases
- `Scratch3.lean/.out`: `Audit.exc_iff'`, `excess_spec`, `excess_two_odd`, `S_eq`, `optimal_iff_all`, `lam`, `loss2_eq_two_lam`, `W_parity`, `ends_odd`, `ends_two_odd`, `cls_eq_iff_sign`
- `Scratch4.lean/.out`: Example 9, the earlier Remark 11, evaluation of the list-model constructions, tables for the Python comparison
- `Scratch5.lean/.out`: `Audit.lengths_eq_lengthsList`, `Audit.exact_formula_lists`
- `Scratch6.lean/.out`: the revised Remark 11
- `check_tables.py/.out`, `check_perm.py/.out`, `check_thm10.py/.out`, `check_remark11.py/.out`, `check_decls.py/.out`
- `compare_ascii.py/.out` (current note) and `compare_ascii_note0807.out` (first version)

To recompile a scratch file (nothing is written into `lean/full`):
`cd lean/full && LP="$(cd ../formal-conjectures && $HOME/.elan/bin/lake env printenv LEAN_PATH)"; LEAN_PATH="$LP:lean/full" $HOME/.elan/bin/lean audit/lean/Scratch3.lean`

Run it from `lean/full` so that its `lean-toolchain` selects Lean 4.33.1. The Python checks run with `.venv/bin/python` from `audit/lean`; `check_tables.py` takes `Scratch4.out --bruteforce 20`.
