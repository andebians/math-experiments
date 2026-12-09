# First run (7 December 2026)

Original write-up and programs of the first research run, unchanged. They are superseded by `../note.pdf` and kept for the record.

- `RESULT.md`: statement, proof, verification and novelty assessment as of 7 December 2026. At that time only the upper bound was formalised, and for 2 × odd boxes only in the weaker form S − 1.
- `construct.py`, `check.py`, `lemma_check.py`, `formula.py`: the first construction of optimal orderings (Section 6 of `RESULT.md`) and its checker. Logs: `construct_check.log`, `lemma_check.log`.
- `GridHP.lean`: the Lean file of the first run (the upper bound; the value for the box 2 × 3 × 4).
- `brute.py`, `construct_from_text.py`: programs written by the reviewing model instance of the first run (enumeration and counting of optimal orderings; a second implementation of the constructions from the text of `RESULT.md`). Outputs: `brute_output.txt`, `construct_from_text_output.txt`.

Paths mentioned inside these files refer to the working directory of that run, not to this repository. The Lean file mentioned there, `lean/GridHP.lean`, is `GridHP.lean` in this directory (upper bound only); `../lean/GridHP/Upper.lean` is a copy of it in which one paragraph of the header comment was changed. Where `RESULT.md` and the note differ, the note is authoritative.

**Superseded novelty assessment.** Section 10 of `RESULT.md` regards the formula as new for all dimensions r ≥ 3. The audit of 8 December 2026 found earlier work that the search of 7 December had missed: for r = 3 the formula and its main idea (two repositories dated 1 December 2026), for r = 2 a preprint of 2014, and the name upper traceable number for the quantity. See `../audit.html`, Section 3, and the classification on `../index.html`.
