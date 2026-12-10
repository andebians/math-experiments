#!/usr/bin/env python3
"""Soundness check of level_prover.py (experiment 009).

The prover's winning strategy (move = cycle + pivot frame at every state) is
recorded and then REPLAYED on actual realisations x (search in an exponent box).
At each state the realisation's true minimal vanishing group through the pivot
selects the branch.  Checked along every path:
  * every linear constraint in M vanishes at x;
  * no collision branch is ever entered by a real x;
  * each step merges a group whose terms really vanish and have no vanishing
    proper subsum (non-degenerate) and has size <= k;
  * the path ends with all edges in the known frame.
"""
import sys
from fractions import Fraction
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from level_prover import Prover, Space, from_g6
from realisation_levels import realisations


class RecProver(Prover):
    """Prover that remembers the winning move of every proved state."""

    def solve(self, frames, M, k):
        frames = self.close(frames, M)
        known = next(F for F in frames if 0 in F)
        if len(known) == len(self.edges):
            return True
        key = self.key(frames, M)
        if key in self.memo:
            return self.memo[key]
        self.memo[key] = False
        frame_of = {e: i for i, F in enumerate(frames) for e in F}
        moves = []
        for ci, cyc in enumerate(self.cycles):
            phi = {}
            for e, s in cyc:
                i = frame_of[e]
                v = phi.get(i)
                d = self.dvec[e]
                phi[i] = tuple(a + s * b for a, b in zip(v, d)) if v else tuple(s * b for b in d)
            nz = [i for i, v in phi.items() if any(M.reduce(v))]
            if 2 <= len(nz) <= k:
                moves.append((len(nz), ci, nz, phi))
        moves.sort(key=lambda t: t[0])
        kidx = frames.index(known)
        for m, ci, nz, phi in moves:
            pivots = ([kidx] if kidx in nz else []) + [i for i in nz if i != kidx]
            for piv in pivots:
                ok = True
                others = [i for i in nz if i != piv]
                for r in range(len(others) + 1):
                    for sub in combinations(others, r):
                        G = (piv,) + sub
                        M2 = step_space(self, M, G, nz, phi)
                        if M2 is False:
                            ok = False; break
                        if self.collides(M2):
                            continue
                        if not self.solve(merge(frames, G), M2, k):
                            ok = False; break
                    if not ok:
                        break
                if ok:
                    self.memo[key] = True
                    self.strategy[key] = (frozenset(frames[piv]), ci)
                    return True
        return False


def step_space(P, M, G, nz, phi):
    if len(G) == len(nz):
        return M
    c = [Fraction(0)] * P.dim
    for i in G:
        c = [a + b for a, b in zip(c, phi[i])]
    M2 = M.add(c)
    if M2 is None:
        return False if len(G) < 2 else M
    return M2


def merge(frames, G):
    if len(G) < 2:
        return [set(F) for F in frames]
    out = [set(F) for t, F in enumerate(frames) if t not in G]
    out.append(set().union(*(frames[t] for t in G)))
    return out


def value(form, xs):            # form in coordinates x_1..x_{n-1}, x_0 = 0
    return sum(a * xs[i + 1] for i, a in enumerate(form) if a)


def replay(P, x, k):
    xs = [x[v] - x[0] for v in range(P.n)]
    frames = [{i} for i in range(len(P.edges))]
    M = Space(P.dim)
    steps = []
    while True:
        frames = P.close(frames, M)
        for _, r in M.rows:
            assert value(r, xs) == 0, "constraint violated"
        if len(next(F for F in frames if 0 in F)) == len(P.edges):
            return steps
        key = P.key(frames, M)
        assert P.memo.get(key) is True, "state not proved"
        pivframe, ci = P.strategy[key]
        frame_of = {e: i for i, F in enumerate(frames) for e in F}
        phi = {}
        for e, s in P.cycles[ci]:
            i = frame_of[e]
            v = phi.get(i)
            d = P.dvec[e]
            phi[i] = tuple(a + s * b for a, b in zip(v, d)) if v else tuple(s * b for b in d)
        nz = [i for i, v in phi.items() if any(M.reduce(v))]
        piv = next(i for i in nz if frames[i] == set(pivframe))
        t = {i: value(phi[i], xs) for i in nz}
        others = [i for i in nz if i != piv]
        G = None
        if t[piv] == 0:
            G = (piv,)
        else:
            for r in range(1, len(others) + 1):
                for sub in combinations(others, r):
                    if t[piv] + sum(t[i] for i in sub) == 0:
                        G = (piv,) + sub; break
                if G:
                    break
        assert G is not None, "full cycle sum does not vanish?!"
        if len(G) >= 2:   # non-degenerate: no vanishing proper subsum, no zero term
            assert all(t[i] != 0 for i in G)
            assert not any(sum(t[i] for i in H) == 0 for r in range(1, len(G)) for H in combinations(G, r))
            assert len(G) <= k
        M2 = step_space(P, M, G, nz, phi)
        assert M2 is not False and not P.collides(M2), "real x entered a closed branch"
        steps.append(len(G))
        frames, M = merge(frames, G), M2


if __name__ == "__main__":
    S = [int(p) for p in sys.argv[1].split(",")]
    B = int(sys.argv[2])
    for g6 in sys.argv[3:]:
        P0 = from_g6(g6)
        k = P0.level(7)
        P = RecProver(P0.n, P0.edges)
        P.strategy = {}
        assert P.solve([{i} for i in range(len(P.edges))], Space(P.dim), k)
        R = realisations(P, S, B)
        hist = {}
        for x in R:
            st = replay(P, x, k)
            m = max([s for s in st if s >= 2], default=2)
            hist[m] = hist.get(m, 0) + 1
        print(f"{g6} edges {P.edges} | level {k} | S={S} box {B}: {len(R)} realisations replayed, "
              f"all closed; largest step used per realisation: {dict(sorted(hist.items()))}", flush=True)
