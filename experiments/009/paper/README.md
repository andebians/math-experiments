# Manuscript draft: Rational S-unit equations via realizations of a single sparse graph

**Status.**
- Draft of 12 December 2026, based on the [checkpoint of 11 December 2026](../checkpoint-2026-12-11/) of experiment 009. It was revised after two rounds of simulated internal review and a focused third round on the attributions in Remark 7.5.
- It has not been submitted anywhere and has not been peer-reviewed. The author line is a placeholder.
- After the comparison with Brešar (2004), the draft is not recommended for submission as a standalone paper in this form. Its graph-theoretic part is known, the direction from equations to the graph is known qualitatively, and the new part is short and elementary. See the verdict in [submission_assessment.md](submission_assessment.md).
- The research and this manuscript were produced with substantial AI assistance (Claude Opus 5.5 in Claude Code). Every proof was re-derived and the formal part rebuilt for this draft, but no human expert has checked the arguments.
- The referee reports in this directory are simulated internal reports, written by separate AI instances. They are not external peer review.

**Result in one paragraph.**
- **Construction.** For every k ≥ 3 the manuscript constructs a graph G_k that depends only on k. It has N = 2^⌊k/2⌋ + 2^⌊(k−1)/2⌋ − 1 vertices and 3(N − 1)/2 edges, which is the minimum for an S-prime graph on N vertices.
- **Rook-rigidity.** G_k is rook-rigid: every injective placement of its vertices in a grid in which adjacent vertices share a row or a column is collinear. In graph-theoretic terms, G_k is S-prime, and even basic S-prime. For k ≥ 4 both properties also follow from results of Brešar (2004) on S-prime graphs of connectivity 2; the manuscript proves them directly and explains the derivation from Brešar's results (Remark 4.8).
- **Transfer.** Let U ⊆ ℚ^× satisfy −U = U and 2U = U, for example the S-units with 2 ∈ S. Then height bounds for injective U-realizations of G_k and height bounds for nondegenerate zero sums of length k in U determine each other, with explicit constants:
  - a bound β for G_k gives (4^{j+1}β)^j for every length 2 ≤ j ≤ k;
  - a bound α for length k gives (4α)^M for G_k.
  - The shorter lengths come from dyadic splitting, not from the graph.
- **Lists.** Complete lists of solutions convert into each other by an explicit finite computation. It is not practical.
- **Not claimed.** The manuscript gives no new finiteness or effectivity result for S-unit equations. The qualitative content of the direction from equations to the graph is known: it follows from a finiteness criterion of Evertse and Győry (1988) and is implicit in a proof of Győry, Hajdu and Tijdeman (2016). The manuscript says so and explains the derivation (Remark 7.5).

## Files

| File | Content |
|---|---|
| [main.pdf](main.pdf) | the compiled manuscript, 29 pages |
| [main.tex](main.tex), [references.bib](references.bib), [figures/](figures/) | LaTeX source (amsart, TikZ) |
| [proof_audit.md](proof_audit.md) | audit of every proof: dependency map, results added in the revision, counterexample attempts |
| [lean_correspondence.md](lean_correspondence.md) | formal statements against the manuscript: axioms, negative tests, vacuity, what is not formalized |
| [novelty_assessment.md](novelty_assessment.md) | classification of every claim; the literature, with the level of verification and a bibliography check |
| [referee_reports.md](referee_reports.md) | the simulated internal referee reports of all rounds, and the responses |
| [submission_assessment.md](submission_assessment.md) | verdict after the Brešar comparison; correctness, originality, significance, readiness, possible journals |
| [lean/Audit.lean](lean/Audit.lean), [lean/verify_audit.sh](lean/verify_audit.sh) | statement audit on top of the checkpoint development |
| [lean/ArcsDump.lean](lean/ArcsDump.lean), [lean/verify_arcs.sh](lean/verify_arcs.sh) | comparison of the formal edge list with Definitions 3.1 and 3.3 |
| [lean/lean-toolchain](lean/lean-toolchain) | the Lean version, for elan |
| [checks/](checks/) | independent Python checks (standard library only) and the logs of the runs |
| [SHA256SUMS](SHA256SUMS) | checksums of the files in this directory |

## What is machine-checked

The following are proved in Lean 4.24.0, using the core library and `Std` but not Mathlib:
- Theorem 1.2, for arbitrary admissible U;
- Corollary 1.3, (i)⇔(ii) and (i)⇒(iii);
- Corollary 1.4;
- Lemma 4.1 and Theorem 4.2 (rook-rigidity of G_k);
- the counts in Theorem 1.1;
- the lemmas behind these, partly in an integer form.

The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The corner lemma and the rook-rigidity theorem use none. The formal edge relation was compared with the definitions by inspection, and for 3 ≤ k ≤ 10 by `lean/verify_arcs.sh`, against the recursive definitions and against a closed form.

Not formalized:
- Proposition 3.7(ii)–(iv): triangles and bipartiteness, the series-parallel structure, 2-connectedness, cycle lengths;
- Lemma 4.4, Corollary 4.5 and Proposition 4.7 (matching cuts; G_k is basic S-prime), and Remark 4.8 (the derivation from Brešar 2004);
- Remark 5.3, Proposition 7.4 and Remark 7.5;
- the examples of Section 9, the sharper constants of Remarks 6.2 and 7.2, and Remark 8.1 (its k = 4 statement rests on the search script `checks/k4_search.py`);
- the finiteness theorems for S-unit equations.

The text of the manuscript as a whole is not machine-checked. See [lean_correspondence.md](lean_correspondence.md).

## Reproduce

From `experiments/009`:

```sh
cd checkpoint-2026-12-11 && sh verify_lean.sh
cd ../paper
ELAN_TOOLCHAIN=leanprover/lean4:v4.24.0 sh lean/verify_audit.sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.24.0 sh lean/verify_arcs.sh
python3 -I -B checks/graph_checks.py 7
python3 -I -B checks/arith_checks.py 2026 300
python3 -I -B checks/arith_checks.py 1 10 exhaustive 6
python3 -I -B checks/k4_search.py
```

**Lean.**
- The scripts need Lean 4.24.0 and refuse other versions.
- With elan, the `ELAN_TOOLCHAIN` prefix selects the toolchain; install it once with `elan toolchain install leanprover/lean4:v4.24.0`. Without elan, put that toolchain's `bin` directory on the `PATH`.
- `verify_lean.sh` is the historical script of the checkpoint. It builds inside the checkpoint directory.
- `verify_audit.sh` and `verify_arcs.sh` compile in a temporary directory, leave nothing behind, and took about 10 s each on one Apple Silicon laptop. They check the Lean version inside the temporary directory, so the check and the build use the same toolchain. `verify_audit.sh` treats warnings as errors and switches automatic implicit arguments off.

**Python.**
- The checks use the standard library only. They were tested with Python 3.15.2.
- The graph check takes about 34 s, the exhaustive arithmetic check about 32 s, the random check a few seconds, and the k = 4 search well under a second, on one Apple Silicon laptop.
- The logs of these runs are [checks/run_k7.log](checks/run_k7.log), [checks/run_arith.log](checks/run_arith.log) and [checks/run_k4.log](checks/run_k4.log).

**PDF.** Build with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1797033600 tectonic -Z deterministic-mode main.tex
```

- On first use, Tectonic downloads the TeX support files it needs.
- With these settings, two builds from a clean checkout gave byte-identical PDFs that match `SHA256SUMS`.
- A conventional `pdflatex`/`bibtex` run should also work, but was not tested.

**Checksums.** Run `shasum -a 256 -c SHA256SUMS` from this directory.

## Dependencies on other parts of the repository

- `lean/verify_audit.sh` and `lean/verify_arcs.sh` read the Lean files from `../checkpoint-2026-12-11/`.
- `checks/compare_arcs.py` uses `checks/graph_checks.py`.
- The experiment summary is [../README.md](../README.md).
- The earlier novelty notes are in the checkpoint (`009_novelty.md`, `009_prior.md`). One misattribution in them is corrected in [novelty_assessment.md](novelty_assessment.md), §5.
