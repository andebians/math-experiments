# Changes in version 5

Version 5 answers the two AI reviews of version 4 on certXiv (commit `5a5e254`). No theorem has changed.

| Point of the reviews | Change |
|---|---|
| The plain-language summary on certXiv omitted that both sets must span the plane | An error of the submission form, not of the paper. The summary now states the hypothesis. Without it the statement is false: the review gives five points against three collinear points with a field of degree eight. |
| The list of claims on certXiv ends at Theorem 5 | certXiv lists only the first 15 theorems it finds. The statements of all six theorems are now linked to their Lean declarations in the submission. |
| `theorem_6_sharp_infinite` does not say that the second set has three points | Added to the statement (`B.Finite ∧ B.ncard = 3`). |
| An old transcript was read in place of the current ones | `logs/` now holds only the transcripts of the current version. Earlier ones are in the Git history. |
| r ≥ 2 is not needed in Theorem 1 | Section 1 says that Theorem 1 also holds for r = 1. |
| Section 8, small example: the collinearity argument describes only one of two symmetric cases | Reworded so that it covers both hexagons. |
| Section 9: the sixth point after scaling | The point is added before scaling. Reflection gives the lengths, the conic gives the rank. |
| Section 11: two steps of the quadratic equation | The identity eᵀGe = c and the nonvanishing of the relation are written out. |
| Initials of Dixon; missing DOI of Stachel (2014) | zbMATH lists A. C. Dixon (JFM 30.0622.02), now cited. The DOI is added. |

While checking the sources one attribution was found to be too coarse: Kovalev and Orevkov credit Dixon
with the motion of three points against three and say that the case of four against four was apparently
first described by Bottema (1960). The paper now says so.
