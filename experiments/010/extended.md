# Experiment 010 · Reproducing Theorem 9

## Without GAP

From experiments/010 run **python3 replay.py** with Python 3.10+ (standard library, including LZMA support, assertions enabled). It checks the SHA256 manifest, reads the [archived GAP outputs](tables.tar.xz) into a temporary directory and compares the results of extended.py, coverage.py, mixed.py and boundary.py against the published tables. It independently evaluates the [87 stored permutations](permutations.txt.gz) against all 42 powers reconstructed from the exports.

This repeats the Python computations. It does not regenerate the catalogue data, verify their completeness, run the GAP code or check all the other examples in the manuscript. In particular, the perfect-group report is a stored input. For a fresh check use the commands below and the [order-2,016 instructions](boundary.md).

To rebuild the archive in a scratch copy, collect gap.log and the 19 order files from run42 together with q36.txt, q288.txt, affine.txt and boundary.log from run2016 in one directory DIRECTORY. Run **python3 replay.py --pack DIRECTORY**. This overwrites the archive. Compare the decompressed contents as compression can differ by library version.

## Fresh GAP exports

Use a fresh output directory, GAP 4.16.1 with [SmallGrp 1.7.0](https://gap-packages.github.io/smallgrp/), and Python 3.10+ with assertions enabled. Run from experiments/010. Keep the same GAP installation throughout because the permutation indices refer to AsSSortedList. The output directory contains generated files only.

```sh
set -e
shasum -a 256 -c SHA256SUMS
mkdir run42
(cd run42 && gap -A -q -r -b --quitonbreak ../export.g > gap.log)
python3 coverage.py run42 > run42/coverage.txt
diff coverage.txt run42/coverage.txt
python3 mixed.py run42 > run42/mixed.txt
diff mixed.txt run42/mixed.txt
python3 extended.py run42 > run42/extended.txt
diff extended.txt run42/extended.txt
diff pairs.txt run42/pairs.txt
(cd run42 && gap -A -q -r -b --quitonbreak ../verify.g)
python3 small_square.py
python3 square_limit.py
```

## Reconstructing uniform faces

[coverage.py](coverage.py) runs the decoder in Section 5.1 on just two commonly relabelled maps and one projection image size. It obtains the maps from the same export as Theorem 9. Only the validation stage compares with the full graph. In [coverage.txt](coverage.txt), covered and mixed partition the groups by whether at least one face qualifies. The other six columns count complete and empty relations on active points for each pair of primes. A group may qualify on several faces. There were 797 successful graph reconstructions and 1,024 mixed faces.

For the additional order 2,016 use the [separate instructions](boundary.md).

## Three mixed relations

[mixed.txt](mixed.txt) lists exactly the 109 groups with three mixed faces, one row per SmallGroups identifier. Each flag is a separate Boolean test. The first flag checks the normality of a Sylow 7-subgroup by counting the union of the elementary abelian Sylow subgroups. The following flags test Theorems 5 and 3, Proposition C (two degrees), Proposition D (saturation of cell counts) and Proposition E (disjoint blocks). The last column gives the first success in that order. The conditions can overlap. In the Theorem 3 calculation checking positive cells suffices since their total mass is already one.

## Direct check without the catalogue search

The [compressed witnesses](permutations.txt.gz) give complete permutations. Images of group generators alone would be insufficient because the bijections need not respect multiplication. To check the positive comparisons without running the enumeration, use the same GAP and SmallGrp versions as above.

```sh
set -e
mkdir check87
gzip -dc permutations.txt.gz > check87/permutations.txt
awk '{print $1,$2,$3}' check87/permutations.txt | diff pairs.txt -
(cd check87 && gap -A -q -r -b --quitonbreak ../verify.g)
```

This check still uses the catalogue and its element ordering. It validates the listed positives only. Reproduce the negative comparisons and completeness using the full procedure above.

## Reading the output

Each row of [extended.txt](extended.txt) compares distinct isomorphism types at one order. The columns count the following quantities independently.

* **catalogue** includes all groups at this order, regardless of exponent.
* **models** counts groups with exponent exactly 42.
* **pairs** counts unordered pairs among the models.
* **four** requires equal solution counts for x^d = 1 at d = 2, 3, 6, 7.
* **nine** requires equal multisets of nonempty joint fibre sizes separately for the nine pairs in Theorem 2. These necessary conditions give one false positive, SmallGroup(1134,154) versus SmallGroup(1134,158).
* **square** requires isomorphic functional graphs of squaring.
* **all** counts constructed and checked simultaneous witnesses, one per successful comparison. Every other pair already fails squaring.

The 87 rows of [pairs.txt](pairs.txt) give order, first SmallGroups index and second index. Each generated permutations.txt row continues with the image of each element in order, using one-based indices.

## Verification chain

1. [export.g](export.g) selects orders by prime factors and divisibility. For each retained group it writes the group index, identity index and maps of powers 21, 28, 36, 14, 24, 2. GAP also counts matching pairs using the odd-order and square-root signature proved in Section 9.3.
2. [extended.py](extended.py) generates orders independently. The first three maps are primary projections. On the last two odd axes 14 and 24 act by generators 2 and 3 of the respective unit groups. The script reconstructs powers by coordinate lookup, checks the square map against GAP and uses the cycle and tree routine in [check.py](check.py). It compares the set of square matches with matches for the two individual fibre multisets and a degree signature of neighbourhood classes. These equalities are specific to this sample.
3. For each square match it searches for an incidence isomorphism, lifts it by matching cyclic generator sets and checks all powers. [verify.g](verify.g) then reads the permutations back and evaluates all 42 powers directly in GAP. Both passes depend on the same catalogue. The smaller [census.py](census.py) enumeration is independent of GAP.
4. [small_square.py](small_square.py) checks Proposition 10 directly at order 2,058. [square_limit.py](square_limit.py) checks the [diagonal example](diagonal.md) using thirteen lines and 128 supports. It does not enumerate 44 million elements. The example fails an individual test, so the pairwise reconstruction question remains open.
