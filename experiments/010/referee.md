# Independent review request · Experiment 010

[Revision 8 (PDF)](paper.pdf) · [Manuscript](paper.md) · [Technical self-review of revision 1](review.md)

**Question for the referee.** Do the proposed reconstructions actually yield one simultaneous bijection against an arbitrary comparison group of exponent 42, even though each tested pair has a separate witness? Please identify any unsupported inference by theorem and paragraph. A counterexample to a lemma or a suggested repair would be especially useful. The general implication for all groups is left open.

### Revision 8

Start with **python3 replay.py** from the experiment directory. It needs Python 3.10+ and no GAP installation. For an independent GAP run see [extended.md](extended.md) and [boundary.md](boundary.md).

Please check whether each of Propositions C–E transfers its hypotheses without implicitly requiring the pair witnesses to coincide. In Proposition E examine the role of the universal involutions in counting moving columns. The [109 mixed cases](mixed.txt) include the final three examples at order 1,764. Also check Appendix B independently if possible.

### Revision 7

Please prioritise Corollary 10.1 and Appendix B. Check why E is normal, why its complement is the normaliser, and why the ternary characters exhaust the nonnormal case. The [order-2,016 computation](boundary.md) deliberately permits repeated groups. Can its completeness be verified independently?

For Theorem B, check that [the decoder](coverage.py) receives only the promised information and that the sparse subset inversion suffices.

### Revision 6

Please try to break the reconstruction in Theorem B when one relation is complete or empty. Does the separate third-axis size suffice to transfer the hypothesis? Check the multiplicity formula and direct indecomposability in Section 9.2. Theorem A now has direct checks for p = 3 at dimensions two and three and p = 7 at dimension two.

### Revision 5

Please start with Theorem A. Verify the two list witnesses and the distinct row count for each possible action on the cyclic factor of order seven. The base groups were already listed in Experiment 004. Which aspects of the general construction or the list criterion overlap with other work?

The [stored permutations](permutations.txt.gz) now permit direct GAP verification without the search. See [instructions](extended.md).

### Points to examine

1. **Proposition 1 and Theorem 2.** Check both directions of graph reconstruction, especially the origin in the largest link fibre and the choices along a base generator orbit.
2. **Gluing lemma and Theorem 3.** Do the two endpoint replacements preserve the odd incidence relation? Are the joint sizes transferred without importing a common labelling?
3. **Theorem 5 and Theorem 6.** Check the one-row case and the probe alignment. Does support determine the entire Z profile after transfer?
4. **Theorem 7 and Appendix A.** Please check completeness independently, ideally by a SmallGroups census for the six orders 42, 84, 126, 168, 252 and 294. Scrutinise the exceptional order-168 case and the action parameters at 252 and 294. Can you confirm that the four counts suffice through order 335?
5. **Proposition 8.** Check necessity by element orders and sufficiency by affine centres.
6. **Theorem 9.** Can you independently reproduce the [87 matching pairs](pairs.txt) using a different implementation? Review the [verification chain](extended.md) and check the extra histogram match at 1,134.
7. **Proposition 10.** Check both functional graphs at order 2,058. Check the exclusion of order 2,016 in Appendix B. For the [diagonal example](diagonal.md) check the support count for 99 cube roots.
8. **Section 11.** Does the 5,376-state abstract control satisfy all stated congruences? What additional conditions could rule out such systems?

### Revision 4

The new [GAP calculation](extended.md) supersedes the old computational bound. The manuscript adds the cyclic classification, the limits of squaring, and the connection with ordinary power graphs.

### Revision 3

The graph criterion now opens the argument. The two-sided gluing step is explicit. The manuscript explains the scope of the period method at 30, 42 and nonsquarefree exponents. The new computation compares actual groups and verifies all 42 powers for each positive pair. The prior structural survey and amplification discussion remain in separate notes. No assertion of minimal test counts or priority is intended.

Run the following from experiments/010 with Python 3.10 or later and assertions enabled.

```sh
shasum -a 256 -c SHA256SUMS
python3 face.py
python3 separation.py
python3 small_square.py
python3 square_limit.py
python3 census.py
python3 local_control.py
python3 nine.py
python3 entropy.py
python3 degree.py
python3 supports.py
python3 review_check.py
python3 check.py
```

The two structural lines of work can be checked separately with cycles.py, branches.py, paths.py, triangles.py, anchors.py and mixing.py. These finite tests do not prove the claims or replace independent review.

### Source links

* [Fernandes, Qureshi, Reis and Ribas](https://arxiv.org/abs/2609.20516) and [Larson](https://arxiv.org/abs/1707.06696)
* [Experiment 004, Theorem A](../004/note.tex)
* [The Omega Institute, Theorem 1.3 and Section 5](https://github.com/the-omega-institute/trureturing-source-theories/blob/e3db527f10259abf148de25ec088a6928fd6bf03/docs/develop/theory/FINITE_GROUP_POWER_MAP_SEPARATION.md)
* [PowerDigraphs in Lean Playground](https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/README.md)

The manuscript and earlier self-review are AI-generated under human direction. No independent verdict is claimed. Please distinguish any mathematical objection from a question of exposition or priority.
