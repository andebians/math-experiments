# 014 · Two power maps suffice for coprime split extensions with abelian kernel and complement

[Paper (PDF)](note.pdf) · [LaTeX](note.tex) · [Experiment page](index.html) · [Check output](checks.txt)

AI-assisted working draft 1 · 16 December 2026. No independent review or Lean proof of these results. Priority remains open. The finite checks do not prove the theorems.

## Question and result

When can two specified powers reconstruct all power maps of a coprime split extension? This follows [Experiment 004](../004/) and Problem 6.1 of [Fernandes, Qureshi, Reis and Ribas](https://arxiv.org/abs/2609.20516).

Let a finite group be a split extension of an abelian kernel by an abelian complement of coprime order. For two such groups with matching factor orders, one bijection respecting the powers given by the radicals of the two orders determines the existence of a possibly different bijection respecting every power. We recover the complement by counting maps of coloured rooted trees. We also give a criterion using bounded intersections of fixed subgroups and explain how to dispense with matching presentations under the all-pairs hypothesis.

## Prior work and limits

The draft combines the Hall argument from 004 with a bounded intersection test. The fixed pair assumes matching factor orders. The class result assumes a witness for every pair. The checks cover a group of order 2100 and all 5040 complement permutations fixing zero in the sign example. Of these, 48 pass singleton tests and 16 pass all subset tests.

[Original addendum](../004/hall-pair.md) · [Working argument](../../FIXED-INTERSECTIONS.md) · [Companion draft 011](../011/) · [Research plan](../../RESEARCH.md)

## Reproduction

Run in this directory with Python 3.9+ and the standard library. Keep assertions enabled. The recorded runs used Python 3.15.2. Tectonic 0.17.0 built the PDF from the article source.

```sh
python3 check_hall.py
python3 check_intersections.py
tectonic note.tex
```

[check_hall.py](check_hall.py) is copied from 004. [check_intersections.py](check_intersections.py) tests the sign action of Section 4.1.
