#!/usr/bin/env python3
"""Validation of code/exact_level.py (exp. 009): exact levels of all
S={2} box realisations of K23 (DFw) and F7 (F?o~_); expected maxima 4 and 5
(lower bounds by Satz 4/5, upper bounds by the prover), and no realisation
above the prover's level."""
import sys
from collections import Counter
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import from_g6
from realisation_levels import realisations
from exact_level import exact_level

B = int(sys.argv[1]) if len(sys.argv) > 1 else 3
for g6 in ('DFw', 'F?o~_'):
    lev = from_g6(g6).level(6)
    P = from_g6(g6)
    R = realisations(P, [2], B)
    hist = Counter(exact_level(from_g6(g6), x)[0] for x in R)
    print(f"{g6}: prover level {lev}; S={{2}} box {B}: {len(R)} realisations; exact levels {dict(sorted(hist.items(), key=str))}", flush=True)
