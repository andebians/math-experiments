# Verification of version 4

The numbered transcripts were written by `sh tools/replay.sh` for the input files whose digest is
recorded in `01_environment.txt`. The package was built from scratch with cached dependencies.
All five Python checks, 65 named axiom checks and the kernel replay of all 30 package modules
passed. Mathlib itself was not replayed.

`06_all_theorems.txt` is a separate check of every theorem in the namespaces of the package, not
only of the 65 named declarations. It is produced by `lake env lean tools/AllAxioms.lean`.

The transcripts for commit 659dfb2 are in [archive/v3](archive/v3/), that for commit d117d93 in
[archive/v4-d117d93](archive/v4-d117d93/).
