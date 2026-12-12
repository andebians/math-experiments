# Independent review request · Experiment 010

[Revision 2 (PDF)](paper.pdf) · [Manuscript](paper.md) · [Technical self-review of revision 1](review.md)

**Question for the referee.** Do the proposed reconstructions actually yield one simultaneous bijection against an arbitrary comparison group of exponent 42, even though each tested pair has a separate witness? Please identify any unsupported inference by theorem and paragraph. A counterexample to a lemma or a suggested repair would be especially useful. The general implication for all groups is left open.

### Points to examine

1. **Lemma 1 and Theorem 2, pp. 2–3.** Can the origin be reserved in the largest link fibre, and can unit-equivariant choices be made consistently along each base orbit? Does the cut argument handle the indistinguishable supports on faces containing 2?
2. **Theorem 3, p. 4.** Do the four witnesses transfer the required marginal and joint entropies? In particular, the two odd cuts give unlabelled multiplicities. Does the equality case force an intersection table compatible with the separately chosen labels?
3. **Lemma 3.2 and examples, pp. 5–6.** Check that the one-row or one-column argument works with different choices on each axis and degree. The order-756 example has a nonconstant table on purpose.
4. **Theorem 4, pp. 7–8.** Check the probe component count and alignment in a comparison group with no assumed decomposition. Does the Z profile follow from support alone after transfer? The claimed list for an extra odd factor omits the cut at 7.
5. **Context, pp. 9–13.** Are there earlier results that subsume the pairwise tests or the use of common support? The structural results on p. 9 are related work and do not enter Theorems 2–4.

### Changes and evidence

The earlier draft used four tests in both affine applications. Revision 2 uses two for the directly indecomposable example and three for the family with an added odd factor. These are sufficient bounds. Section 4 gives an integer check, Section 5 a nonconstant example, and Section 8 the two square-root rows. The text distinguishes prior separation results from the present reconstruction question.

Run the following from experiments/010 with Python 3.10 or later and assertions enabled.

```sh
shasum -a 256 -c SHA256SUMS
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
