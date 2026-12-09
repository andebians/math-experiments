# Experiment 001: the maximum Manhattan length of Hamiltonian paths in grids

Research log, verification status and reproduction instructions. The mathematics is in `note.pdf` (source `note.tex`); the audits are summarised in `audit.html`.

## Question

J. Yuan, *The maximum length of a Hamiltonian path in the grid graph P_m × P_n*, arXiv:2611.19908v1 (15 November 2026), Section 6.3, Problem 1:
determine κ_r(D) = U_r(D) − M(D) for boxes D = d_1 × ⋯ × d_r with r ≥ 3. Here M(D) is the maximum of Σ_t d(v_t, v_{t+1}) over all orderings v_1, …, v_N of the points of D, d is the Manhattan distance, and U_r is Yuan's upper bound (formula (6) of the preprint).
Problems 2 and 3 of the same section ask for a characterisation of the extremal labellings and for a genuinely higher-dimensional argument.

## Result

Let N = |D|, S(D) = Σ_i (N/n_i)·⌊n_i²/2⌋ and let k be the number of even sides (all sides ≥ 2).

- **Theorem 1.** M(D) = S(D) − c(D), where c = 1 if k = 0, c = 2 if D is 2 × n with n odd, and c = k + 2^(k−1) − 1 otherwise.
- **Corollary 2.** For r ≥ 3: κ_r(D) = 2^(k−1) − 1 if k ≥ 1, and κ_r(D) = 1 if k = 0. For example M(2×3×4) = 101.
- **Theorem 10.** A description of all optimal orderings by conditions on the two endpoints, on the individual steps and on the number of changes of class.

### Classification

Formally verified; new, as far as the searches show, for dimension r ≥ 4 (other than hypercubes); independent rediscovery for r = 3; known for r ≤ 2 and for hypercubes. Not reviewed by a human.

Earlier work, found in the audit of 8 December 2026 (details and references: `index.html`, section "Related discussions", and `audit/novelty/REPORT.md`):

- M(G) is the upper traceable number t⁺(G) of Okamoto, Zhang and Saenpholphat (2008), who give the values for paths and hypercubes.
- r = 2: Jiang (arXiv:1401.6583, 2014) gives the value, with a proof, for a × b grids with a, b > 2; Fried determined it up to 1; Yuan proved it for all rectangles.
- r = 3: `LuminaBench/solved-conjectures`, entry `manhattan-box-24` (1 December 2026), proves M(2×3×4) = 101 in Lean. `incrediblecrab/armchair-mathematics`, `results/arxiv-sweeps/kill/28` (1 December 2026), contains two programs whose comments give the complete argument for the upper bound (it does not depend on the dimension), which construct optimal orderings from a computer search, and whose recorded output asserts the formula for all three-dimensional boxes; no proof is written out, and the repository describes such outputs as leads for human review. The first of these programs, committed eight hours before the LuminaBench entry, already reports that the bound is attained for 290 boxes including 2×3×4.
- This experiment did not know these sources when its proofs and its formalisation were made (7 and 8 December 2026).

Claimed as new: the formula for r ≥ 4 (the upper bound is obtained by the argument of the earlier programs; the optimal orderings are new); a complete written proof for r ≥ 3 with explicit optimal orderings in every dimension; Theorem 10 (for r ≥ 2; the optimal orderings of paths are well known); the formal proofs for all boxes (formal proofs of the special cases 2×3×4 and 3×n existed).

## Verification status

| Claim | Method | Status |
|---|---|---|
| Theorem 1, every box with r ≥ 1 and sides ≥ 2 | Lean 4.33.1 + Mathlib v4.33.1, `GridHP.exact_formula` (`lean/GridHP/Main.lean`) | compiles; axioms: propext, Classical.choice, Quot.sound |
| Theorem 10, every such box | Lean, `GridHP.optimal_iff_even`, `optimal_iff_odd`, `optimal_iff_two_odd` (`lean/GridHP/Extremal.lean`); `Audit.ends_odd`, `Audit.ends_two_odd` for the weights of the endpoints | same |
| Lemma 3 with λ as in the note; the three cases of c(D); Theorem 1 for orderings as lists | Lean, `Audit.lemma_step`, `Audit.excess_spec`, `Audit.exact_formula_lists` (`lean/GridHP/Audit/`) | same; written by the auditing instance, compiled with the project |
| The Lean listing in Section 8 of the note | `code/lean_ascii.py lean/GridHP --check note.tex` | identical to the sources up to transliteration |
| Theorem 1, the 59 boxes with N ≤ 27 | exact Held–Karp dynamic programme on raw distances (`code/heldkarp.c`), independent of the proofs; repeated by the referee with its own program (`audit/referee/hk.c`) | 0 mismatches (`logs/heldkarp_*.log`, `audit/referee/hk_*.log`) |
| Optimal orderings for these 59 boxes | explicit orderings (`certificates/`), checked with a 60-line program against the exact optima | 0 failures (`logs/verify_certificates.log`) |
| Construction of Section 5 | Python transcription of the formalised construction, all 30,168 sorted boxes with N ≤ 3000 and all 10,232 ordered boxes with N ≤ 400; a second implementation from the text by the referee (`audit/referee/constr.py`) | 0 failures (`logs/construct_v2_check.log`, `audit/referee/constr_*.log`) |
| The constructed orderings satisfy the conditions of Theorem 10 (2^(k−1) − 1 steps of loss 1, all others loss-free) | `code/ext_of_construction.py`, the same 40,400 boxes | 0 failures (`logs/ext_of_construction.log`) |
| Theorem 10, the 15 boxes with N ≤ 9 (side orders counted) | enumeration of all orderings (`code/char_check.py`; also `audit/referee/ext_enum.py`, `audit/lean/check_thm10.py`) | sets coincide (`logs/char_check.log`) |
| Theorem 10, the 52 sorted boxes with N ≤ 24 | counting dynamic programmes of the referee (`audit/referee/ext_dp.c`, `ext_dp2.c`) | number of orderings satisfying the conditions = number of optimal orderings, all of length M(D) |
| Remark 11 (examples, counts) | `code/char_check.py`; reproduced by the referee and by the Lean auditor | confirmed; not formalised |
| Corollary 2 | arithmetic from Theorem 1 and formula (6) of Yuan (read from v1 of the preprint) | not formalised |
| Proofs in the note | audit by a separate model instance (`audit/referee/REPORT.md`) | no mathematical error found; corrections of wording and presentation made (`audit.html`, Section 1) |
| Faithfulness of the Lean statements | audit by a separate model instance (`audit/lean/REPORT.md`) | no claim of the note found false; module descriptions corrected, limitations extended (`audit.html`, Section 2) |
| Statements about earlier work and novelty | compiled by the main session from the material of an interrupted audit (`audit/novelty/REPORT.md`); then checked against the sources by a separate model instance (`audit/novelty/RECHECK.md`), which confirmed the classification and required corrections | corrections made (`audit.html`, Section 3); not checked by a human |

What the formalisation does not cover: the reformulation of (E2) of Theorem 10 as "each class is consecutive" and the exact number 2^(k−1) of classes; the geometric descriptions of the endpoints after "that is" in Theorem 10 (b), (c); the remark that sides of length 1 can be deleted; Corollary 2; Example 9 and Remark 11; and all statements about the literature. The formal Theorem 1 is an existence statement: the orderings of Section 5 are the witnesses of its proof, but no formal theorem names a particular ordering of a box as optimal.

## AI contribution

Model: Claude Fable 5.2 (`claude-fable-5-2`) in Claude Code, working as an autonomous agent, on 7 and 8 December 2026.
The human researcher set the general goal (find an original and rigorously verifiable result on a recently stated open question), the constraints, the verification standards (formalisation of the constructions, all side lengths including the 2 × odd case, a characterisation of the extremal orderings, a final independent audit) and the publication requirements.
The AI scanned recent arXiv papers for open questions, selected this problem, found the formula from exact computations, found the proofs, wrote the programs and the Lean formalisation (partly through subordinate instances of the same model working from written specifications), and wrote the note.
Two further instances of the model, which had the note (and for the second audit the Lean files) but not the working documents of the main session, audited the proofs and the Lean statements (`audit/`, `audit.html`).
A third instance, charged with the references and the novelty claim, was stopped by a usage limit of the account after it had collected its material and before it reported; the main session evaluated the material, and a fourth instance then checked the rewritten statements about earlier work against the sources; it confirmed the classification and found errors of priority and of emphasis, which were corrected.
No human has checked the mathematics.

## Limitations

- Not reviewed by a human expert. All checks, including the audits, were made by instances of the same AI model. The audit of references and novelty was completed by the main session, not by an independent instance; the corrections required by the later check were made by the main session and not checked again. Most corrections made after the audits were checked by the main session only (`audit.html`, Section 4).
- The result is new only in part (see Classification). The claim for r ≥ 4 rests on searches (scope and limits: `audit.html`, Section 3); the first search of this experiment missed all the earlier work listed above, so the claim deserves caution.
- The two sources of 1 December 2026 were read, not executed. The proofs in the papers of Jiang, Fried and Yuan were not examined.
- The description of Yuan's results was read from version 1 of the preprint.
- A reader of the formal proof has to check that the Lean definitions and statements say what the note says; they are displayed in Section 8 of the note. Mathlib was used in its prebuilt form.

## Files

- `note.pdf`, `note.tex`: the note. `index.html`: the experiment page. `README.md`: short summary. `audit.html`: summary of the audits. `SHA256SUMS`: checksums of all files.
- `lean/`: Lake project (14 modules, about 3,600 lines). `GridHP/Upper.lean`, `TwoOdd.lean`: upper bounds. `ListModel`, `Reps`, `RepChain`, `EFib`, `Pairs`, `ClassPath`, `Doubling`, `Exists`: the constructions. `Main.lean`: Theorem 1. `Extremal.lean`: Lemma 4 and Theorem 10. `Audit/Statements.lean`, `Audit/Lists.lean`: statements proved by the auditing instance that connect the definitions with the wording of the note.
- `code/heldkarp.c`, `formula.py`, `run_all.py`: exact optimum versus formula.
- `code/construct_v2.py`: the construction of Section 5, as formalised; `code/make_certificates.py`, `code/verify_certificates.py`: certificates.
- `code/char_check.py`: enumeration check of Theorem 10 and of Remark 11. `code/ext_of_construction.py`: the constructed orderings against the conditions of Theorem 10.
- `code/lean_ascii.py`: generates the Lean listing of Section 8 of the note from the sources, and checks it.
- `certificates/optimal_orderings_N_le_27.jsonl`: one optimal ordering for each of the 59 boxes with N ≤ 27.
- `logs/`: outputs of the runs quoted above.
- `audit/referee/`, `audit/lean/`: the reports of the two completed audits (`REPORT.md` in each) with the programs and outputs of the auditing instances.
- `audit/novelty/`: the report of the main session on references and novelty (`REPORT.md`), the list of searches of the interrupted auditing instance (`search_log.txt`), its small programs, the report of the later check (`RECHECK.md`) and the arithmetic program and working notes of that check (`recheck/`).
- `first_run/`: the original write-up of 7 December 2026 (`RESULT.md`) with its programs, its Lean file and logs. It is superseded by the note and kept unchanged for the record. Its construction of optimal orderings (Section 6 there) is organised differently from the one in the note; where the two documents differ, the note is authoritative.

## Reproduction

Lean (needs `elan`; Lean 4.33.1 and Mathlib v4.33.1 are pinned by `lean-toolchain` and `lake-manifest.json`):

    cd lean
    lake exe cache get      # downloads the prebuilt Mathlib
    lake build              # about 80 s; prints the axioms of the main statements

`lake build` was run against an existing build of Mathlib v4.33.1 (`logs/lake_build.log`); the download step is the standard Mathlib procedure and was not re-run for this note.
Expected output: `Build completed successfully`, and for each of `GridHP.exact_formula`, `GridHP.optimal_iff_even`, `GridHP.optimal_iff_odd`, `GridHP.optimal_iff_two_odd` (and for the statements of the `Audit` modules) a line `depends on axioms: [propext, Classical.choice, Quot.sound]`.

Programs (Python 3 standard library and a C compiler; tested with Python 3.15.2 and Apple clang 21), from this directory:

    python3 code/verify_certificates.py certificates/optimal_orderings_N_le_27.jsonl logs/heldkarp_le22.log logs/heldkarp_23_27.log
    python3 code/char_check.py 9                    # Theorem 10 and Remark 11 by enumeration (seconds)
    python3 code/construct_v2.py 3000 400           # the construction on 40,400 boxes (about 1 minute)
    python3 code/construct_v2.py --box 2 3 4        # one box
    python3 code/ext_of_construction.py 3000 400    # constructed orderings against Theorem 10 (about 3 minutes)
    python3 code/lean_ascii.py lean/GridHP --check note.tex
    cd code
    cc -O3 -o heldkarp heldkarp.c
    python3 run_all.py 22                           # exact optimum vs formula, N ≤ 22 (seconds)
    python3 run_all.py 27 23                        # N = 23..27 (about 2 minutes, up to 7.2 GB of memory)

`tectonic note.tex` (or `pdflatex note.tex`, run twice) rebuilds the PDF; only Tectonic was used here.

## Research log

- 7 December 2026, first run (about 80 minutes). Scan of the abstracts of 11,381 recent arXiv papers and the full text of 516 of them for explicitly stated open questions; 31 candidates recorded, three piloted. For Yuan's Problem 1, exact values for all boxes with N ≤ 27 were computed first; the formula was read off these values, then proved. The upper bound was formalised in Lean; the constructions were checked by computer on about 50,000 boxes; a separate model instance refereed the write-up and re-implemented the constructions from the text. Result: `first_run/RESULT.md`.
- 8 December 2026, second run. The constructions were reorganised so that they could be formalised (list model with the even sides first, representatives of antipodal pairs, class path, doubling), and formalised; the sharp bound for 2 × odd boxes and the characterisation of optimal orderings were formalised; the note was written. Three audits by separate model instances were started (proofs; Lean statements; novelty and references). The first two were completed and their findings incorporated: wording and presentation, a shorter argument for the doubling step, all four independence examples in one box, the complete Lean listing generated from the sources, corrected module descriptions and limitations. Two Lean files written by the auditing instance were added to the project. The third instance was stopped by a usage limit after 233 tool calls, before reporting. The main session read the material it had collected and found that the three-dimensional case had been treated on 1 December 2026 by two automated projects, that the two-dimensional case had been stated by Jiang in 2014, and that the quantity is known as the upper traceable number. The note was rewritten accordingly (abstract, introduction, Section 7, limitations, references), a fourth instance checked the rewritten statements against the sources. It confirmed the classification and corrected the account in several points: the value for 2 × 3 × 4 was first reported by the armchair program and only then proved formally by LuminaBench; the earlier programs contain the whole argument for the upper bound and a construction, not just the main idea; the published version of Fried's paper also uses the name disorder number; Jiang gives a proof, and the part of his conjecture that fails follows already from Yuan's Proposition 6.1. The note and the pages were corrected, and the result was published with the classification given above.
