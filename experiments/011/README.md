# 011 · Affine classification of power maps in a family with elementary abelian Sylow subgroups

**Current version, 22 December 2026:** [certxiv:2612.00126v2](https://certxiv.org/abs/certxiv:2612.00126v2) (joint article of Experiments 011 and 014), [PDF](https://certxiv.org/pdf/certxiv:2612.00126v2.pdf), bound to commit [37f3a50](https://github.com/andebians/experiment-011-lean/tree/37f3a5062a475b2c7090048502415a26d3d3ee2c) of experiment-011-lean. certXiv status: TCB-0; the article lists which results are checked in Lean and which are proved in the text only. The automated AI review, which is not human peer review, gave 71 of 100. Working draft 6 and its records are kept below unchanged.

[Joint paper](../011-014/note.pdf) · [Revision record and build](../011-014/) · [Literature comparison](../011-014/PRIORITY.md)

[Companion PDF](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Check output](checks.txt)

AI-assisted working draft 6 · 17 December 2026. No independent human peer review. No priority claim is made. The finite checks do not prove the theorems.

[Current Lean sources and replay](lean/README.md) · [Proof details](lean/WitnessCounts.md)

Lean proves both marker degree histograms, the individual witnesses, the closed witness products, their logarithmic expansion and the growth dichotomy. The Burnside enumeration has a written proof.

## Question and result

Can groups with elementary abelian Sylow subgroups agree on every individual power but disagree on a common pair? This follows [Experiment 004](../004/) and Problem 6.1 of [Fernandes, Qureshi, Reis and Ribas](https://arxiv.org/abs/2609.20516).

For a prime q and a field of size Q containing the q-th roots of unity, we associate a finite group to each m-element subset of the prime field. All individual power maps have the same functional digraphs for fixed parameters. A single bijection respecting the two prime exponents exists precisely when the subsets are affinely equivalent. In this family that condition also characterises group isomorphism. We count the resulting classes by affine orbits and give an example with two classes at q = 7.

## Prior work and limits

The draft extends the three-marker argument in 004 to arbitrary admissible marker sets. The classification concerns this family only. The initial checks cover the original examples and affine orbit counts through q = 23. Weighted profiles for the general family were checked at q = 7, 11 and 13.

[Original addendum](../004/abelian-sylow.md) · [Working argument](../../MARKERS.md) · [Companion draft 014](../014/) · [Research plan](../../RESEARCH.md)

## Reproduction

Run in this directory with Python 3.9+ and the standard library. Keep assertions enabled. The recorded runs used Python 3.15.2. Tectonic 0.17.0 built the PDF from the article source.

```sh
python3 check_abelian.py
python3 check_markers.py
python3 check_matchings.py
tectonic note.tex
```

[check_abelian.py](check_abelian.py) is copied from 004. [check_markers.py](check_markers.py) is a snapshot of the [root checker](../../check_markers.py).

[check_matchings.py](check_matchings.py) · Enumeration gives 14 and 21 row-preserving self-matchings and zero between the examples.
