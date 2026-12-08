# Two Finite Groups with Isomorphic Power Maps and No Common Bijection

- **Research question.** Can two finite groups have isomorphic digraphs for each power map while admitting no single bijection that preserves all powers? [Fernandes et al., Problem 6.1](https://arxiv.org/abs/2609.20516).
- **Result.** GAP’s `SmallGroup(288,610)` and `SmallGroup(288,621)` form such a pair. An invariant counting elements of order 12 gives 24 and 0. The search through order 500 found no smaller pair.
- **Novelty.** An earlier report gave an order-4374 pair. The experiment reports the order-288 pair, its counting proof and conditional minimality as new based on its prior-art search.
- **Verification and limitations.** GAP checked explicit bijections for all exponents modulo 12. GAP and Python independently computed the invariant. Minimality depends on results from the source paper, the GAP SmallGroups catalogue and the computational search. Independent human review is pending.
- **Reproduce.** From this directory with GAP 4.16.1 and SmallGrp, run `gap -q code/invariant.g`. In a fresh GAP session, run `Read("certificates/cert_288_610_621.g"); Read("code/verify_cert.g");` and check for `true`.
- **Artifacts.** [Experiment page](index.html), [pilot notes](NOTES.md), [PDF](note.pdf), [LaTeX](note.tex), [bijection certificate](certificates/cert_288_610_621.g), [minimality audit log](logs/audit_min.log).
