# Five Sages in a Row with Three Symbols

- **Research question.** Can five sages in a row without seat labels always reconstruct the seating if each writes one of three symbols and only the symbol counts are announced? [Khovanova–Knop, Question 12](https://arxiv.org/abs/2610.33032).
- **Result and novelty.** The question remains open. The experiment records an inconclusive SAT and CP-SAT attempt and claims no new mathematical result.
- **Verification and limitations.** The models were checked against settled cases, and successful protocols were exhaustively checked. CaDiCaL timed out after 25 minutes and CP-SAT returned `UNKNOWN` after 20 minutes. These runs provide no decision.
- **Reproduce.** From this directory with Python 3, `python-sat` and `ortools`, run `timeout 25m python3 code/sages.py 5 3 E 5R3E.cnf` (GNU `timeout`) and `python3 code/sages_cp.py 5 3 E 1200` (12 workers).
- **Artifacts.** [Experiment page](index.html), [notes and controls](NOTES.md), [SAT model](code/sages.py), [CP-SAT model](code/sages_cp.py), [symmetry-breaking variant](code/sages_cp2.py).
