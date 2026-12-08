# Infinitely Many Squarefree Volumes with Nonunique Minimum-Surface Integral Boxes

- **Research question.** Are there infinitely many volumes with two minimum-surface integral 3-boxes that cannot be obtained by scaling a smaller example? [Yu’s note, §6, question 1](https://doi.org/10.5281/zenodo.24889582).
- **Result.** At prime points of nine explicit linear forms in a cone, the row and column products give exactly two minimizing 3-boxes of squarefree volume. A conventional proof gives infinitely many such volumes.
- **Novelty.** The family and squarefree infinitude were absent from the reported literature search. The failure of uniqueness itself independently replicates prior work. [Novelty audit](novelty.html).
- **Verification and limitations.** Lean 4 kernel-checked the conditional family theorem. The infinitude proof was checked by AI only. Independent human review and examination of the Green–Tao–Ziegler erratum are pending. [Verification audit](audit.html).
- **Reproduce.** From this directory, run `python3 code/verify.py` and `python3 code/prop43_certificate.py check`. With elan, run `(cd lean && ./verify.sh)` to check the formal proof with pinned dependencies. [Full instructions](NOTES.md#reproduce).
- **Artifacts.** [Experiment page](index.html), [PDF](note.pdf), [LaTeX](note.tex), [Lean theorem](lean/BoxFamily/Main.lean), [coefficient certificate](certificates/prop43_coefficients.txt), [verifier log](logs/verify_output.txt).
