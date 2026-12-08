# Problem 6.1 of arXiv:2609.20516 (Fernandes–Qureshi–Reis–Ribas): ~5 versus ~2

Definitions (read from the paper, Def. 1.5 and Remark 1.6):
- G ~5 H: for every t ∈ Z, the functional graphs Γ_t (x → x^t) of G and H are isomorphic, with a separate bijection for each t.
- G ~2 H: a single bijection f satisfies f(x^t) = f(x)^t for all x and t.
- Thm 1.7: P2 = P3 = P4 ≤ P5. Thm 1.8: P2 = P5 for nilpotent groups.
- Problem 6.1: do G ~5 H with G ≁2 H exist?

## Prior art (novelty audit, 2026-12-08)
Problem 6.1 is **claimed solved** by the-omega-institute in trureturing-source-theories, docs/develop/theory/FINITE_GROUP_POWER_MAP_SEPARATION.md.
Their pair: G = P_0 ⋊ C_2 and H = P_1 ⋊ C_2, of order 2·3^7 = 4374, built from F_3-bilinear class-2 groups (Wilson's construction). **We have not verified it.**
No minimality claim was found there. So the *smallest order* of a ~5 / ≁2 pair appears to be an open refinement, and our pilot addresses it.
Also in the same ecosystem: Problem 6.2 is addressed in trureturing Problems/fernandes-2026-intermediate-group-invariant.md. google-deepmind/formal-papers-2026 formalises the paper itself.

## Pilot search (GAP 4.16.1 SmallGroups)
Method:
1. Only non-nilpotent groups are considered. ~5 ⇒ ~6 (same order multiset), and the order multiset determines nilpotency, so a ~5 pair is either all nilpotent, which Thm 1.8 excludes, or all non-nilpotent.
   Prime-power orders are skipped because p-groups are nilpotent.
2. GAP (`export.g`) groups the non-nilpotent groups of each order by order multiset (~6). For classes of size ≥ 2 it exports every element's power sequence.
3. `analyze2.py`:
   - ~2 is decided through ~3, using Thm 1.7 (P2 = P3). The test is a nauty certificate of Λ, computed from the order-coloured Hasse diagram of the cyclic-subgroup poset; this is an equivalent complete invariant.
   - Within each ~6 class, blocks are refined by the canonical form of Γ_t for t = 0..exp−1 (Γ_t depends only on t mod exp). Refinement continues while a block still holds two groups with different Λ.
   - Any surviving block with two or more Λ-classes would be a ~5 / ≁2 pair.
4. Validation:
   - `test_fgcanon.py`: the functional-graph canonical form agrees with networkx isomorphism on 3,000 random pairs.
   - `test_lamcert.py`: the Λ certificate agrees with VF2 on weighted inclusion digraphs for all 116 candidate pairs of order ≤ 72.
   - Non-vacuity: up to order 200 there are 313 classes with ≥ 2 groups. 244 of them contain groups with different Λ, and all 244 are separated by Γ_t with t ≤ 6.

## Results (2026-12-08)
**Smallest example found: order 288.** G = SmallGroup(288,610) ≅ (C3×C3):((C4×C2×C2):C2) and H = SmallGroup(288,621) ≅ (C3×C3):(C4×D8).
Both have exponent 12, are non-nilpotent, share the same order multiset, and each has 136 cyclic subgroups.
- **G ~5 H (certified).** cert_288_610_621.g gives explicit bijections f_t for t = 0..11. verify_cert.g checks f_t(x^t) = f_t(x)^t in GAP directly from the group multiplication, and the result is `true`.
  Since x^t depends only on t mod 12, this covers all t ∈ Z.
- **G ≁2 H (computational, two independent programs).** Λ(G) and Λ(H) are non-isomorphic:
  (a) pynauty certificate of the order-coloured Hasse diagram;
  (b) Homebrew nauty `dreadnaut` on the full order-coloured strict-inclusion digraph. The canonical hashes are [N3f8a8a79 35995c41 2585fa8e] versus [N375a230b 63264456 3e5ecc0], with identical colour-class sizes. A relabelling control gives an unchanged hash.
  Elementary step: a single power-preserving bijection f maps ⟨x⟩ = {x^t} onto ⟨f(x)⟩, preserving order and inclusion, so ~2 ⇒ Λ ≅. Hence Λ non-iso ⇒ ≁2. This step does not need Thm 1.7.
  No small human-readable distinguishing invariant has been found yet. Maximal-cyclic intersection patterns up to triples and local overgroup profiles all agree.
- **Further examples, certified the same way:**
  - (432,95) vs (432,96)
  - (486,165) vs (486,166)
  - (486,103) vs (486,236)
  - (486,105) vs (486,177) and (486,105) vs (486,238). Here 177 and 238 have equal Λ, so by Thm 1.7 they are ~2-equivalent.
- **Minimality (conditional).** No such pair exists of order < 288, and the complete list up to order 500 is the one above. The search covers all SmallGroups of orders 2..500 (orders 256 and other prime powers are skipped as nilpotent).
  This depends on:
  (i) Thm 1.8, nilpotent ~5 ⇒ ~2;
  (ii) Thm 1.7, the direction ~3 ⇒ ~2, used to discard pairs with isomorphic Λ;
  (iii) the fact that the order multiset determines nilpotency, by Frobenius: there are exactly |G|_p p-elements iff the Sylow p-subgroup is normal;
  (iv) the correctness of the code (validated as above).
  Note: google-deepmind/formal-papers-2026 has a Lean formalisation of the paper (MainTheorem.lean, NilpotentTheorem.lean). We have not checked whether (i) and (ii) are fully proved there.

## Status
- **Problem 6.1 itself:** prior art. A trureturing pair of order 4374 exists; we have not verified it.
- **New (pending independent verification):** a much smaller explicit pair of order 288, and the minimality of 288 under (i)–(iv). The ~5 part is GAP-certified. The ≁2 part rests on two nauty programs. A human-checkable proof of Λ(G) ≇ Λ(H) is still missing.
- **Unresolved:** a conceptual explanation of the 288 pair, and whether a single structural reason underlies all five examples.

## Reproduce
    gap -q -A -b run1.g ; gap -q -A -b run2.g          # export.g, orders 2..200 and 201..500 (about 10 min, mostly order 384)
    awk '/^G /{f="split/o"$2".txt"} {print > f}' cand_201_500.txt
    python analyze2.py cand_2_200.txt ; for f in split/*.txt; do python analyze2.py $f; done
    python fg_iso.py 288 610 621 split/o288.txt ; gap: Read("cert_288_610_621.g"); Read("verify_cert.g");
    python dre_hash.py 288 split/o288.txt 610 621
The large cand_201_500.txt (261 MB) and split/ are regenerable and can be deleted.

## Provenance
- Claude Opus 5.5 (claude-opus-5-5) in Claude Code, 2026-12-08, under the human researcher's direction, which included the instruction to exploit Thm 1.8 and use cheap invariants first.
- GAP 4.16.1 core from github.com/gap-system/gap (SHA-256 verified), with packages GAPDoc 1.6.10, primgrp 4.0.3, SmallGrp 1.7.0 and transgrp 3.6.5 (SHA-256 from the official package-infos.json). Built locally from source.
- nauty 2.9.3 (Homebrew dreadnaut), pynauty 2.8.8.1, Python 3.15.2, networkx 3.7.
- Compute: about 12 min GAP export plus about 5 min analysis. Excluding the discarded slow first analyzer attempts, this is about 25–30 CPU-minutes.
