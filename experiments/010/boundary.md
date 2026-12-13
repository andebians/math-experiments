# Why order 2,016 matters

For exponent 42, the order is divisible by 42. Between the [catalogue comparison](extended.md) through 2,000 and the [example](small_square.py) at 2,058 only 2,016 remains. Corollary 10.1 of the [paper](paper.md) uses the calculation here to establish minimality for failure of reconstruction from squaring at exponent 42. This is a different question from failure of reconstruction from all exponent pairs.

## Reproduction

Run in experiments/010 with Python 3.10+ (standard library, assertions enabled) and GAP 4.16.1 with [SmallGrp 1.7.0](https://gap-packages.github.io/smallgrp/) and [PerfGrp 1.0.0](https://gap-packages.github.io/perfgrp/). The commands generate local tables and compare the summary with [boundary.txt](boundary.txt).

```sh
set -e
shasum -a 256 -c SHA256SUMS
mkdir run2016
(cd run2016 && gap -A -q -r -b --quitonbreak ../complements.g > boundary.log)
(cd run2016 && gap -A -q -r -b --quitonbreak ../affine.g)
python3 boundary.py run2016 >> run2016/boundary.log
diff boundary.txt run2016/boundary.log
```

## What is counted

SmallGroupsAvailable(2016) returns false in this installation. Appendix B proves coverage by extensions, conditional on the two catalogues. [complements.g](complements.g) checks the perfect-group exclusion and selects all groups Q of exponent six at orders 288 and 36. It writes the order and index, six power maps starting at power zero, then the number and values of all binary and ternary characters. The group element indices in these tables are zero-based.

* When a Sylow 7-subgroup is normal, each Q of order 288 acts on the additive group modulo seven. The multiplier is (−1)^s times 2^j for character values s and j.
* Otherwise Q has order 36. The kernel of the projection to Q is the group of affine maps x ↦ α^i x + v over the field of eight elements. Its size is 56. Q acts by the j-th power of Frobenius on both coefficients. Only the ternary character is used.

The 586 + 23 parameter choices include isomorphic models. The final line of the summary counts **first** representatives of square signatures by the order and catalogue index of Q. It does not count isomorphism types.

## Verification

[boundary.py](boundary.py) computes powers of (h,q) with first coordinate h · q(h) · … · q^(t−1)(h) and second coordinate q^t. Its field arithmetic uses binary polynomials modulo x³+x+1. [affine.g](affine.g) checks the local calculation independently with GAP permutations on seven and eight points. In the GAP right-action convention, the permutation for h after the action φ is written φ h. Removing φ^t from the right-action product by left multiplication with φ^(−t) recovers the local coordinate. Python compares every table entry for powers 0 through 42.

The [functional graph algorithm](check.py) gives 54 signatures. For each of the other 555 models [the incidence search](extended.py) constructs a bijection to its representative. The checker verifies every element for all 42 residues against the extension power tables, in addition to the internal primary-coordinate check. Composition via the representative covers every comparison within a signature. Distinct signatures rule out simultaneous equivalence by restriction to squaring. The separate histograms for powers 2 and 14 also suffice on this list.

The two implementations share the mathematical classification and the complement data. The local permutation check cannot detect a missing extension family. The classification in Appendix B and the catalogue coverage are essential inputs.
