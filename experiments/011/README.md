# 011 · Affine classification of power maps in a family with elementary abelian Sylow subgroups

[Paper (PDF)](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Check output](checks.txt)

AI-assisted working draft 3 · 16 December 2026. Partial Lean verification. No independent review. Priority remains open. The finite checks do not prove the theorems.

[Earlier Lean verification](https://github.com/andebians/experiment-011-lean/tree/9c5ace4dd561a1ee8901f5a2208dc9e419a5057a) · [Current Lean sources and replay](lean/README.md) · [Proof details](lean/WitnessCounts.md)

Lean proves the general class product, the normalised row count and the bound on the fraction of all-power witnesses. The explicit identification and sizes of the marker classes still use written arguments.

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
