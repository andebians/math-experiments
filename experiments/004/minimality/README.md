# Minimality certificate: no pair with `~5` but not `~2` below order 288

## Statement

For a finite group G and an integer t let Γ_t(G) be the functional digraph x ↦ x^t on G.

- **G ~2 H**: one bijection f: G → H satisfies f(x^t) = f(x)^t for all x ∈ G and all t ∈ Z.
- **G ~5 H**: Γ_t(G) ≅ Γ_t(H) for every t ∈ Z (a separate bijection f_t for each t).
- **G ~6 H**: G and H have the same multiset of element orders.

One has ~2 ⇒ ~5 ⇒ ~6. The statement certified here is

> **(\*) There is no pair of finite groups G, H of order < 288 with G ~5 H and not G ~2 H.**

SmallGroup(288,610) and SmallGroup(288,621) are such a pair (parts 2 and 3 of the verifier, see below),
so 288 is the smallest order at which ~5 and ~2 differ.

## What is proved on paper and what is computed

Proved on paper, in the section on minimality of the note (`../note.pdf`: the lemmas on order multisets and on
nilpotency, the tree lemma and the proposition on nilpotent groups), and **not** checked by the verifier:

1. ~5 ⇒ ~6. (Elementary: the number of loops of Γ_{d+1}(G) is #{x : x^d = 1}, and these numbers for
   all d determine the multiset of element orders.)
2. The multiset of element orders determines whether a group is nilpotent.
3. For nilpotent groups ~5 implies ~2 (Theorem 1.8 of the source paper, arXiv:2609.20516; a short proof is
   given in the note).

By 1–3 a pair with G ~5 H and not G ~2 H consists of two non-isomorphic, **non-nilpotent** groups of
the same **non-prime-power** order with the same order multiset.

Computed (this directory). For every non-prime-power n in [2, 287] and every class C, with |C| ≥ 2, of
non-nilpotent groups of order n with a common order multiset, the certificate gives a partition of C
into blocks, a representative R of each block, and for every other member G of the block an explicit
bijection f: G → R. The verifier checks that

- (a) the classes C are exactly the ones found by recomputation from the SmallGroups library;
- (b) every stored f is a bijection with f(x^t) = f(x)^t for all x and all t;
- (c) any two representatives R ≠ R′ of blocks of the same class C have non-isomorphic Γ_t for an
  explicit t, which it prints.

Why this proves (\*): let G ~5 H with |G| = |H| = n < 288 and G ≇ H, so that G and H are two different
groups of the SmallGroups library. By 1 they have the same order multiset, by 2 both are nilpotent or
both are not, and in the nilpotent case G ~2 H by 3. Otherwise n is not a prime power and both lie in
one class C with |C| ≥ 2. If they lie in the same block
with representative R, then f_H⁻¹ ∘ f_G: G → H is a power-preserving bijection (with f_R = id), so
G ~2 H. If they lie in different blocks with representatives R ≠ R′, then Γ_t(G) ≅ Γ_t(R) and
Γ_t(H) ≅ Γ_t(R′) for all t by (b), while Γ_t(R) ≇ Γ_t(R′) for some t by (c); so G ~5 H fails.
In particular the blocks are at the same time the ~2-classes and the ~5-classes of C.

## Files

| file | role |
|---|---|
| `cert/o<n>.txt` | **the certificate**: one plain-text file for each of the 25 orders n < 288 that have at least one class C |
| `cert/INDEX.txt` | one line for every non-prime-power n in [2, 287] (209 lines) with the counts for that order, and a `TOTAL` line |
| `control/o288_class610.txt` | same format, for the order-multiset class of SmallGroup(288,610) only (positive control) |
| `verify_minimality.g` | **the verifier**, GAP only |
| `export_powers.g`, `gen_cert.py` | the generator (GAP export, then Python 3 with nauty's `dreadnaut`); not trusted |
| `direct_check.g` | optional second check of all stored bijections, GAP only, written differently (directly on group elements, t from −exp to 2·exp) |
| `test_verifier.py` | negative tests: the unchanged verifier must reject 15 damaged copies of the certificate |
| `compare_previous_audit.py` | comparison of the ~2-classes with the audit of revision 1 (`../logs/audit_min.log`, `../code/audit_192_pairs.g`) |
| `SHA256SUMS` | checksums of the certificate, the control file, the programs and this README (`shasum -a 256 -c SHA256SUMS`) |
| `logs/` | logs of the export, the generator, the complete verifier run, the negative tests and the cross-checks |
| `work/` | intermediate data of the generator (power sequences exported from GAP, about 10 MB); regenerable, not part of the certificate, may be deleted |

Choice of packaging: **one uncompressed text file per order** (GAP reads them without any package or
external tool). Total size of `cert/`: 470 635 bytes in 26 files (largest: `o192.txt`, 316 969 bytes);
the control file has 1 265 bytes.

## Certificate format

Elements are numbered by their position (starting at 1) in GAP's `AsSSortedList(SmallGroup(n,i))`,
SmallGroups library as shipped with GAP 4.16.1 (SmallGrp 1.7.0).

```
# comment
ORDER <n> CLASSES <c> GROUPS <g>
CLASS <k> GROUPS <g_k> P2CLASSES <p_k>     k = 1..c, classes in order of their smallest id
REP <r>                                    a block (~2-class) with representative SmallGroup(n,r)
BIJ <i> <r> : v_1 v_2 ... v_n              a bijection f: SmallGroup(n,i) -> SmallGroup(n,r)
...
END <n>
```

`BIJ i r : v_1 ... v_n` means: if x_1 < ... < x_n is `AsSSortedList(SmallGroup(n,i))` and
y_1 < ... < y_n is `AsSSortedList(SmallGroup(n,r))`, then f(x_k) = y_{v_k}. A `BIJ` line belongs to
the `REP` line preceding it; a `REP` line belongs to the `CLASS` line preceding it. Every group of a
class occurs exactly once, either in a `REP` line or as the source `i` of a `BIJ` line. The
representative of a block is its smallest id; blocks and members are listed by increasing id.

`cert/INDEX.txt`: lines `n c g p b` (classes, groups, ~2-classes, bijections of order n; zeros for the
184 orders without a class, for which there is no file) and the line `TOTAL 209 438 1987 1304 683`.

The files are data only. The verifier parses them token by token (decimal integers and the keywords
above) and rejects anything else; nothing from the certificate is executed.

## Running the verifier

From this directory, with GAP 4.16.1:

```
gap -q -A -b verify_minimality.g > verify.log
tail -1 verify.log
```

Run time: about 9 seconds on one core, well below 1 GB of memory. The last line is
`FINAL RESULT: PASS` or `FINAL RESULT: FAIL` (GAP's exit status is 0 in both cases; if GAP stops with
an error there is no such line, which counts as a failure). Expected end of the output
(`logs/verify.log` is the complete log of such a run):

```
SUMMARY OF PART 1 (orders < 288)
non-prime-power orders examined:                      209
groups of these orders in the SmallGroups library:    4429
  of which non-nilpotent:                             3475
orders with an order-multiset class of >= 2 groups:   25
order-multiset classes with >= 2 groups (recomputed): 438
groups in these classes (recomputed):                 1987
~2-classes in the certificate:                        1304
bijections verified:                                  683
equalities f(x^t) = f(x)^t checked:                   3555130
members with the same forms as their representative:  683 of 683 (consistency check of the invariant)
pairs of representatives separated by some Gamma_t:   3517
smallest separating t, [t, number of pairs]:          [ [ 2, 3510 ], [ 3, 4 ], [ 6, 3 ] ]
pairs of representatives NOT separated:               0 [  ]
cert/INDEX.txt consistent with the recomputation:     true
rooted-tree codes / functional-graph codes in use:    2085 / 5832
PART 1 RESULT: PASS -- ...

PART 2: positive control, order 288, order-multiset class of SmallGroup(288,610)
  !!!!!!!! NOT SEPARATED: SmallGroup(288,610) and SmallGroup(288,621) have identical Gamma_t invariants for all t in [0..11] and the certificate contains no power-preserving bijection between them (they are representatives of different ~2-classes) !!!!!!!!
order 288 (one class only): 7 groups; certificate: 6 ~2-classes, 1 bijections verified, 14 representative pairs separated, 1 NOT separated
smallest separating t, [t, number of pairs]: [ [ 2, 14 ] ]
PART 2 RESULT: AS EXPECTED -- ...

PART 3 (informational): Phi(SmallGroup(288,610)) = 24, Phi(SmallGroup(288,621)) = 0  (different values: the control pair is not ~2)

dictionaries of codes: 2091 rooted trees, 5853 functional graphs; keys strictly sorted and codes pairwise distinct: true

CPU time: ... ms; wall-clock time: ... ms
FINAL RESULT: PASS
```

Before the summary the log has one line per order (209 lines) and one line `SEP n i j t=..` for every
pair of representatives (3517 lines in part 1, 14 in part 2): Γ_t(SmallGroup(n,i)) ≇ Γ_t(SmallGroup(n,j)),
t being the smallest such t in [0, exp−1].

`FINAL RESULT: PASS` means: part 0 passed, part 1 passed, part 2 came out as expected, and the
dictionaries passed their integrity check.

## What the verifier does

It uses only the GAP library and the SmallGroups library: no nauty, no other program, no theorem of the
source paper, and no code or data of the generator other than the certificate files.

- **Part 0, self-test.** The canonical form of functional graphs used in (c) is compared with
  brute-force isomorphism (orbits of Sym(n) on all n^n maps) for n ≤ 6. The two partitions must agree
  and the numbers of classes must be 1, 3, 7, 19, 47, 130.
- **Part 1 (a), completeness.** For every non-prime-power n in [2, 287] all groups `SmallGroup(n,i)` are
  run through; the non-nilpotent ones (`IsNilpotentGroup`) are sorted into classes by
  `Collected(List(AsSSortedList(G), Order))`. The classes with at least two groups must be exactly the
  classes of `cert/o<n>.txt` (as a set of sets of ids, no id twice); if there is no such class there
  must be no file. `cert/INDEX.txt` must agree with the recomputed counts.
- **Part 1 (b), bijections.** For every group of a class the table k ↦ (positions of x_k^0, x_k^1, ...,
  x_k^(ord−1)) is computed from the group multiplication. For every `BIJ` line the verifier checks that
  the list is a permutation of 1..n and that f(x^t) = f(x)^t for all x and all t in [0, exp−1], where
  exp is the common exponent (checked to be equal for all groups of the class). Since x^t depends only
  on t mod exp, this covers all t ∈ Z.
- **Part 1 (c), separation.** For every group of a class and every t in [0, exp−1], an exact canonical
  form of Γ_t is computed: the vertices that are not on a cycle are
  peeled off; the code of a vertex is the code of the rooted tree hanging at it, namely the sorted list
  of the codes of its non-cyclic preimages, looked up in an exact dictionary (sorted list of keys,
  binary search and equality test; no hashing) that is shared by all groups of the run; every cycle
  becomes the sequence of the codes of its vertices, read along the map and normalised to its
  lexicographically least rotation; the form is the sorted list of these sequences. Two functional
  graphs are isomorphic if and only if their forms are equal. For any two representatives of the same
  class the smallest t with different forms is printed. If there is none, the verifier prints a
  `!!!!!!!! NOT SEPARATED` line and the result is FAIL: such a pair would be a candidate for a pair with
  ~5 and without ~2 below 288 (or a bijection missing from the certificate).
  Two safeguards against an error in this invariant that would produce a false separation: every group
  joined to its representative by a verified bijection must have the same forms as the representative
  for all t (683 of 683 do), and at the end of the run the keys of both dictionaries must be strictly
  sorted with pairwise distinct codes, which shows that equal codes meant equal keys throughout.
- **Part 2, positive control.** The same function is applied to order 288, restricted to the
  order-multiset class of SmallGroup(288,610) (7 groups: ids 228, 607, 609, 610, 617, 620, 621), with
  `control/o288_class610.txt` as certificate (6 blocks, one bijection 617 → 607). Expected and required:
  exactly one pair of representatives is not separated, namely 610 and 621, which have identical
  canonical forms of Γ_t for all t in [0, 11]; they are representatives of different blocks, so the
  control certificate contains no power-preserving bijection between them.
- **Part 3, informational.** Φ(K) = #{x ∈ K : |x| = 12, r(x^6) = 84, s(x^4) = 19}, with
  r(z) = #{y : |y| = 4, y² = z} and s(a) = #{y : |y| = 6, y⁴ = a}, is invariant under power-preserving
  bijections (they preserve element orders). Φ = 24 for SmallGroup(288,610) and Φ = 0 for
  SmallGroup(288,621), so the control pair is not ~2. This line does not enter the result.

## What is and is not established

Established by a `PASS`, assuming that GAP computes correctly and that the SmallGroups library contains
every group of each order n < 288 exactly once up to isomorphism:

- For each of the 438 classes C (1987 groups in 25 orders) the partition into 1304 blocks is the
  partition into ~2-classes and also the partition into ~5-classes. 683 explicit power-preserving
  bijections join the members of the blocks (1203 pairs of groups lie in a common block), and each of
  the 3517 pairs of representatives is separated by Γ_t with t = 2 (3510 pairs), t = 3 (4 pairs) or
  t = 6 (3 pairs) as smallest witness.
- Hence no two non-nilpotent groups of the same order < 288 are ~5 without being ~2. Together with
  items 1–3 above this gives (\*).
- Part 2 shows that the method does detect a pair with identical Γ_t for all t and no bijection when
  there is one: SmallGroup(288,610) and SmallGroup(288,621) have isomorphic Γ_t for all t (equal
  complete invariants), and by part 3 they are not ~2.

Not established here:

- Items 1–3 above (the nilpotent case, including all prime-power orders, is not examined at all).
- The correctness of GAP 4.16.1 and of the SmallGroups library.
- Anything about orders ≥ 288 other than the one class of the control. In particular this directory
  does not show that (610, 621) is the only pair of order 288, and the explicit bijections f_t for that
  pair are stored elsewhere (`../certificates/cert_288_610_621.g`), not here.
- The certificate depends on the order of `AsSSortedList` and on the numbering of the SmallGroups
  library. With another version of GAP or SmallGrp the stored position lists may no longer fit; the
  verifier would then report errors (it cannot wrongly report PASS), and the certificate would have to be
  regenerated.

## The generator (not trusted)

```
echo 'Read("export_powers.g"); ExportRange(2,287); ExportClassOf(288,610); QUIT;' | gap -q -A -b
python3 gen_cert.py          # needs dreadnaut (nauty) on PATH, or DREADNAUT=/path/to/dreadnaut
```

`export_powers.g` writes the power sequences of all elements of the 1987 + 7 groups to `work/`.
`gen_cert.py` then, for every group, builds the poset of cyclic subgroups weighted by order, lets
nauty canonically label its Hasse diagram (C — C^p for the primes p dividing |C|, vertices coloured
by |C|), and puts groups with the same canonical graph into one block. For two groups G, R of a block
the two canonical labellings give an isomorphism φ of the weighted posets, and f: G → R is built as
follows. In each group every cyclic subgroup C gets a generator g_C such that g_C^p = g_{C^p} when |C|
is a power of the prime p, and g_C = ∏_p g_{C_p} (C_p the Sylow subgroups of C) in general; then
f(g_C^j) = h_{φ(C)}^j for all j coprime to |C|. This f is power-preserving because
g_C^{|C|/|D|} = g_D^u for D ≤ C with a unit u that depends only on |C| and |D|. The program checks every
f against all power maps before writing it, and it also computes the Γ_t canonical forms to predict
the separating t (`logs/generator_sep.txt`).

The generator is deterministic (no randomness, sorted iteration, smallest ids as representatives): it
was run three times, once before and twice after a restart of the machine, with byte-identical output
(`logs/sha256_first_generation.txt` lists the checksums of the first run; compare with `SHA256SUMS`).
Run time: under 10 s for the export in one GAP process (about 4 s when split over three processes, as
in `logs/export_*.log`) and 6 s for `gen_cert.py`.

## Tests and cross-checks (all logged in `logs/`)

- `logs/verify.log`: complete verifier run, with CPU and wall-clock time.
- `logs/mutation_tests.log` (`GAP=/path/to/gap python3 test_verifier.py`): the verifier passes the
  unchanged certificate and fails, with the expected message, on 15 damaged copies (images exchanged,
  repeated value, file deleted, class or group dropped, group listed twice or moved to another class,
  a bijection withheld so that a block is split, a false bijection between two blocks, a bogus file for
  an order without classes, altered index, malformed lines, and two damaged control files). The split
  block is reported as `NOT SEPARATED: SmallGroup(48,4) and SmallGroup(48,5)`, which is how a missing
  bijection or a genuine pair below 288 would show up.
- The `SEP` lines of the GAP verifier (3531 lines, parts 1 and 2) are identical to the witnesses
  predicted by the independent Python implementation of the canonical form (`logs/generator_sep.txt`).
- `logs/direct_check.log` (`gap -q -A -b direct_check.g`, about 10 s): all 684 stored bijections
  (683 + 1 of the control) checked once more in GAP by a differently written loop, directly on group
  elements and for all t in [−exp, 2·exp] (10 802 354 equalities).
- `logs/compare_previous_audit.log` (`python3 compare_previous_audit.py ../logs/audit_min.log ../code/audit_192_pairs.g`):
  the audit of revision 1 (`../logs/audit_min.log`, `../code/audit_192_pairs.g`) found 1250 pairs not separated by an in-degree invariant, of which 47 (order 192)
  had non-isomorphic posets of cyclic subgroups and 1203 were declared ~2 through a theorem of the
  source paper. The 1203 pairs are exactly the pairs of groups in a common block of this certificate,
  and the 47 pairs lie in different blocks. No discrepancy.

## Versions

GAP 4.16.1 with SmallGrp 1.7.0 (verifier and export); Python 3.15.2 and nauty 2.9.3 (`dreadnaut`
reports version 2.9301; generator only). Produced on 2026-12-09 by Claude (claude-fable-5-2) in Claude Code.
