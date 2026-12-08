#!/usr/bin/env python3
"""Write explicit optimal orderings, one JSON object per line, for all boxes with sides >= 2
(sorted) and at most LIMIT points (default 27).  The orderings come from construct_v2.build,
the Python transcription of the construction that is formalised in Lean.

Usage:  python3 make_certificates.py [LIMIT] > ../certificates/optimal_orderings_N_le_27.jsonl
"""
import json
import sys
from math import prod

from construct_v2 import boxes, build

limit = int(sys.argv[1]) if len(sys.argv) > 1 else 27
for dims in sorted(boxes(limit, True), key=lambda d: (prod(d), len(d), d)):
    rec = {"dims": list(dims), "ordering": [list(v) for v in build(dims)]}
    print(json.dumps(rec, separators=(",", ":")))
