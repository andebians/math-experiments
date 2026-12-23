## Version 3 archive

Written by `tools/replay.sh` (one run, on the machine named in `01_environment.txt`); absolute
paths of that machine are replaced by `<repo>` and `~`. Each file starts with the command and,
on the next line, the digest of the input files (`inputs: ...`, the SHA-256 of the list of
checksums in `01_environment.txt`), and ends with its exit status and wall time;
`05_python_checks.txt` records command and digest for each of its three runs.

| file | content |
|---|---|
| `01_environment.txt` | date, system, Lean/Lake/Python versions, the SHA-256 of every input file of the repository at the time of the run, and the digest of that list at the start and at the end of the run |
| `02_lake_build.txt` | `lake build` after removing the package's build directory: the sixteen modules of the package are compiled from source (Mathlib and the other dependencies were already built); includes the `#print axioms` output of `DistanceFields/Audit.lean` |
| `03_axioms.txt` | `lake env lean DistanceFields/Audit.lean`: the axioms of each main statement, and the main statements as elaborated |
| `04_leanchecker.txt` | `leanchecker` on the sixteen modules of the package: the kernel checks every declaration of the package once more, from the compiled files. Mathlib itself is not replayed |
| `05_python_checks.txt` | `checks/verify_1_hexagons.py`, `checks/verify_2_sharp.py`, `checks/verify_3_fields.py` |

The input files are all files of the repository except `logs/`, Markdown files, and hidden files
and directories other than `.gitignore`.
