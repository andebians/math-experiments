#!/usr/bin/env python3
"""Level prover for experiment 009 (experiment 009).

Question: which S-unit equations does one need to enumerate R_S(G)?  A
*derivation* starts from the normalised edge e0 and merges "frames" (sets of
edges whose mutual ratios are already determined up to finitely many choices).
A step takes a cycle relation sum_{e in C} sigma_e d_e = 0, groups its terms by
frames, c_F * lambda_F (lambda_F = S-unit scale of frame F, c_F fixed), and uses
a minimal vanishing group G of these terms: a NON-DEGENERATE |G|-term S-unit
equation with fixed coefficients.  It determines the ratios of the scales in G
(up to finitely many), so the frames in G merge.  Step size = |G|.

level <= k is PROVED for G by an AND-OR search over abstract realisations:
the adversary chooses which sub-sums vanish (linear constraints on the space of
potential vectors x, x_0 = 0); a branch is closed when one frame contains all
edges, or when the constraints force x_u = x_v for some u != v (no realisation).
All arguments are linear algebra over Q and hold for every S simultaneously.

Soundness: every realisation x (any S) follows the branch given by its true
minimal vanishing group G containing the pivot frame; in that branch the step
equation is non-degenerate, so effective bounds for <= k-term equations with
fixed coefficients give effective bounds for all edges.  Relations with more
than k non-zero frame terms are never used (their non-degenerate branch makes
no progress).
"""
import sys
from fractions import Fraction
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rook import parse_graph6, rook_embedding

sys.setrecursionlimit(10000)


class Space:
    """Row space of linear forms that vanish (RREF, pivots sorted)."""
    __slots__ = ("dim", "rows")

    def __init__(self, dim, rows=()):
        self.dim = dim
        self.rows = tuple(rows)

    def reduce(self, v):
        v = list(v)
        for p, r in self.rows:
            c = v[p]
            if c:
                for i in range(p, self.dim):
                    if r[i]:
                        v[i] -= c * r[i]
        return v

    def add(self, v):
        v = self.reduce(v)
        piv = next((i for i, a in enumerate(v) if a), None)
        if piv is None:
            return None
        c = v[piv]
        v = tuple(a / c for a in v)
        rows = []
        for p, r in self.rows:
            if r[piv]:
                c2 = r[piv]
                r = tuple(r[i] - c2 * v[i] for i in range(self.dim))
            rows.append((p, r))
        rows.append((piv, v))
        rows.sort()
        return Space(self.dim, rows)

    def contains(self, v):
        return not any(self.reduce(v))


class Prover:
    def __init__(self, n, edges, node_limit=2_000_000):
        self.n = n
        self.edges = edges
        self.dim = n - 1
        self.dvec = [self.diffvec(u, v) for u, v in edges]
        self.pairs = [self.diffvec(u, v) for u, v in combinations(range(n), 2)]
        self.cycles = self.simple_cycles()
        self.memo = {}
        self.nodes = 0
        self.node_limit = node_limit

    def diffvec(self, u, v):          # x_v - x_u, coordinates x_1..x_{n-1}
        w = [Fraction(0)] * self.dim
        if v:
            w[v - 1] += 1
        if u:
            w[u - 1] -= 1
        return tuple(w)

    def simple_cycles(self):
        n, idx = self.n, {}
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(self.edges):
            adj[u].append(v); adj[v].append(u)
            idx[(u, v)] = i; idx[(v, u)] = i
        seen, out = set(), []

        def dfs(start, path, onpath):
            last = path[-1]
            for w in adj[last]:
                if w == start and len(path) >= 3:
                    key = frozenset(idx[(path[i], path[(i + 1) % len(path)])] for i in range(len(path)))
                    if key not in seen:
                        seen.add(key)
                        terms = []
                        for i in range(len(path)):
                            a, b = path[i], path[(i + 1) % len(path)]
                            terms.append((idx[(a, b)], 1 if a < b else -1))
                        out.append(tuple(terms))
                elif w > start and w not in onpath:
                    onpath.add(w); path.append(w)
                    dfs(start, path, onpath)
                    path.pop(); onpath.discard(w)

        for s in range(n):
            dfs(s, [s], {s})
        out.sort(key=len)
        return out

    def collides(self, M):
        return any(M.contains(p) for p in self.pairs)

    def close(self, frames, M):
        """Merge frames F' into F when some edge of F' lies in span(F) mod M."""
        frames = [set(F) for F in frames]
        changed = True
        while changed:
            changed = False
            for i in range(len(frames)):
                S = M
                for f in frames[i]:
                    S2 = S.add(self.dvec[f])
                    if S2 is not None:
                        S = S2
                for j in range(len(frames)):
                    if j != i and any(S.contains(self.dvec[e]) for e in frames[j]):
                        frames[i] |= frames[j]
                        del frames[j]
                        changed = True
                        break
                if changed:
                    break
        return frames

    @staticmethod
    def key(frames, M):
        return (tuple(sorted(tuple(sorted(F)) for F in frames)), M.rows)

    def solve(self, frames, M, k):
        """True iff every realisation compatible with (frames, M) has a
        derivation with all steps <= k."""
        frames = self.close(frames, M)
        known = next(F for F in frames if 0 in F)
        if len(known) == len(self.edges):
            return True
        key = self.key(frames, M)
        if key in self.memo:
            return self.memo[key]
        self.nodes += 1
        if self.nodes > self.node_limit:
            raise RuntimeError("node limit")
        self.memo[key] = False          # provisional (no cycles in progress order)
        result = False
        frame_of = {}
        for i, F in enumerate(frames):
            for e in F:
                frame_of[e] = i
        moves = []
        for cyc in self.cycles:
            phi = {}
            for e, s in cyc:
                i = frame_of[e]
                v = phi.get(i)
                d = self.dvec[e]
                phi[i] = tuple((a + s * b) for a, b in zip(v, d)) if v else tuple(s * b for b in d)
            nz = [i for i, v in phi.items() if any(M.reduce(v))]
            if 2 <= len(nz) <= k:
                moves.append((len(nz), cyc, nz, phi))
        moves.sort(key=lambda t: t[0])
        kidx = frames.index(known)
        tried = set()
        for m, cyc, nz, phi in moves:
            sig = (frozenset(nz), tuple(sorted((i, phi[i]) for i in nz)))
            if sig in tried:
                continue
            tried.add(sig)
            pivots = [kidx] if kidx in nz else []
            pivots += [i for i in nz if i != kidx]
            for piv in pivots:
                others = [i for i in nz if i != piv]
                ok = True
                for r in range(0, len(others) + 1):
                    for sub in combinations(others, r):
                        G = (piv,) + sub
                        if len(G) == len(nz):
                            M2 = M
                        else:
                            c = [Fraction(0)] * self.dim
                            for i in G:
                                c = [a + b for a, b in zip(c, phi[i])]
                            M2 = M.add(c)
                            if M2 is None:
                                # this split is forced already; the adversary may
                                # take it: only fine if it merges (|G| >= 2)
                                if len(G) < 2:
                                    ok = False
                                    break
                                M2 = M
                        if self.collides(M2):
                            continue
                        if len(G) >= 2:
                            newframes = [set(F) for t, F in enumerate(frames) if t not in G]
                            merged = set()
                            for t in G:
                                merged |= frames[t]
                            newframes.append(merged)
                        else:
                            newframes = [set(F) for F in frames]
                        if not self.solve(newframes, M2, k):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    result = True
                    break
            if result:
                break
        self.memo[key] = result
        return result

    def level(self, kmax=6):
        if rook_embedding(self.n, self.edges) is not None:
            return None
        for k in range(2, kmax + 1):
            self.memo = {}
            self.nodes = 0
            frames = [{i} for i in range(len(self.edges))]
            if self.solve(frames, Space(self.dim), k):
                return k
        return ">" + str(kmax)


def from_g6(g6, **kw):
    n, edges = parse_graph6(g6)
    return Prover(n, edges, **kw)


if __name__ == "__main__":
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        g6 = line.split()[0]
        P = from_g6(g6)
        try:
            lv = P.level(kmax)
        except RuntimeError as exc:
            lv = f"? ({exc})"
        print(g6, len(P.edges), lv, flush=True)
