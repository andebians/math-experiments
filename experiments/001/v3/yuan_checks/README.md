# Files of the checks of Jiajun Yuan (arXiv:2611.19908)

Jiajun Yuan, the author of the source of the problem (arXiv:2611.19908), checked parts of the
results of this experiment after reading version 2 of the note. His files are published here
unchanged, with his permission. In his message he describes his checks as a consistency check by an
interested reader, not as refereeing; the note has not been reviewed by a human expert.

- `yuan-checks-2026-12-11.zip`: the archive as received on 11 December 2026 (12,528 bytes,
  SHA-256 `78000b965468b63261957d5e65548f5a15b26d5c45b473f194cef13a6d4aeabb`, the checksum stated in
  his message). It is a corrected form of the archive he had sent on 10 December, which it replaces
  at his request; three files differ: `README.md`, `hk.c` and `results_upto24.txt`.
- `files/`: its 19 files, unpacked and byte-identical to the entries of the archive. His
  description of the files, with the commands and their output, is `files/README.md`; its first
  section states which files are derived from the code of this experiment.

His programs were not run for this experiment. The program `../code/check_yuan_data.py` reads his
data files as text and checks them against the results of this experiment; its output is
`../logs/check_yuan_data.log`.

Independent of the code of this experiment, according to his README:

- `path235.txt`: an ordering of all 30 vertices of 2 × 3 × 5 of length 141 = S − c that satisfies
  the conditions of Theorem 10 (a), found by simulated annealing on the length (`hunt235.py`). It
  is not the ordering that `../code/construct_v2.py` outputs for this box, nor its image under a
  reflection of the box or reversal. The file says that the ordering is printed in version 2 of
  arXiv:2611.19908; arXiv listed that version, submitted on 10 December 2026, on 11 December 2026,
  and it was not read for this experiment. `verify235.py` contains the same ordering, 0-based, in
  its source.
- `files/README.md` reports, as the output of his `ordcount.py`, the numbers of optimal orderings
  of 2 × 2, 2 × 3, 2 × 4, 3 × 3 and 2 × 2 × 2 (8, 8, 28, 464, 48); they agree with the exhaustive
  enumeration in `../logs/char_check.log`.
- `files/README.md` also reports comparisons of his closed form for rectangles and of Jiang's
  formula with S − c (`cmp2d.py`, `jiang.py`; `jiang.py` compares Jiang's formula for sides from 3
  to 60, the range of Jiang's theorem); comparisons of the same closed forms with Theorem 1, for all
  sides up to 200, are made by `../code/check_r2_formulas.py`, whose check 3 covers the ladders
  2 × n.

Derived from the code of this experiment, as his README states:

- `results_upto24.txt`: exact maxima computed with his programme `hk.c`, which is adapted from
  `../code/heldkarp.c`; they re-compute the exact optima of this experiment with an adaptation of
  its program and are not an independent confirmation. All 47 values agree with the formula of
  Theorem 1 and with the exact optima of `../logs/heldkarp_le22.log` and
  `../logs/heldkarp_23_27.log`. The 47 lines concern 44 boxes up to the order of the sides (three
  boxes appear in two orders), with at most 27 points (the paths up to 13 points); 27 further lines
  name the boxes that were too large for his programme.
- `ord_*.txt` with `checkord.py` and `checkord2.py`: his check of the orderings of the
  construction. For 6 × 6, 7 × 7, 3 × 4 × 5, 4 × 4 × 4, 5 × 5 × 5, 2 × 3 × 4 × 5, 3 × 3 × 3 × 3 and
  2 × 3 × 4 × 5 × 6, each file is identical to the output of `../code/construct_v2.py --box` for
  that box, including its last line; his programs check that an ordering lists every vertex once
  and compute its length. Each of these orderings lists every vertex once, has length S − c and
  satisfies the conditions of Theorem 10; the construction is checked for these boxes also by
  `../code/construct_v2.py` itself and by `../code/ext_of_construction.py`.

Where `files/README.md` and the files differ in details, this description follows the files.
