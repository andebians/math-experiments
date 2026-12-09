#!/usr/bin/env python3
"""Audit: Theorem 10 of the note, as worded in the note (classes {sigma, -sigma}, loss lambda as a
sum of minima over clashes, set form of the endpoint conditions, and the reformulations that are
NOT in Lean), against plain enumeration of all orderings of the boxes with at most 9 vertices.
Independent of the Lean development and of the programs of the project."""
from itertools import permutations, product
from math import prod

from check_tables import note_S, note_c, note_class, note_d, note_lambda, note_w, note_x


def check(sides):
    V = [tuple(c + 1 for c in v) for v in product(*[range(n) for n in sides])]  # 1-based
    N = len(V)
    k = sum(1 for n in sides if n % 2 == 0)
    two_odd = len(sides) == 2 and 2 in sides and any(n % 2 == 1 for n in sides)
    D = [[note_d(u, v) for v in V] for u in V]
    LAM = [[note_lambda(sides, u, v) for v in V] for u in V]
    Wt = [note_w(sides, v) for v in V]
    classes = [note_class(sides, v) for v in V]
    cid = {c: i for i, c in enumerate(dict.fromkeys(classes))}
    C = [cid[c] for c in classes]
    ncls = len(cid)
    Xs = [note_x(sides, v) for v in V]
    target = note_S(sides) - note_c(sides)
    best = 0
    n_opt = n_cond = n_bad = n_bad_reform = 0
    for perm in permutations(range(N)):
        L = 0
        for t in range(N - 1):
            L += D[perm[t]][perm[t + 1]]
        best = max(best, L)
        opt = (L == target)
        a, b = perm[0], perm[-1]
        steps = [(perm[t], perm[t + 1]) for t in range(N - 1)]
        if k >= 1 and not two_odd:
            e1 = Wt[a] == k and Wt[b] == k
            changes = sum(1 for u, v in steps if C[u] != C[v])
            e2 = changes == 2 ** (k - 1) - 1
            e3 = all(LAM[u][v] == 0 for u, v in steps if C[u] == C[v])
            e4 = all(LAM[u][v] == 1 for u, v in steps if C[u] != C[v])
            cond = e1 and e2 and e3 and e4
            # reformulation of (E2): the vertices of every class are consecutive
            seq = [C[i] for i in perm]
            blocks = 1 + sum(1 for t in range(N - 1) if seq[t] != seq[t + 1])
            e2_consec = (blocks == ncls)
            if e2 != e2_consec:
                n_bad_reform += 1
            # central = |x_i| = 1 on even sides, 0 on odd sides
            central = lambda i: all((abs(x) == 1) if n % 2 == 0 else (x == 0) for x, n in zip(Xs[i], sides))
            if (Wt[a] == k) != central(a) or (Wt[b] == k) != central(b):
                n_bad_reform += 1
        elif k == 0:
            lossfree = all(LAM[u][v] == 0 for u, v in steps)
            cond = lossfree and {Wt[a], Wt[b]} == {0, 2}
            # 'that is': one endpoint is the centre, the other a grid neighbour of the centre
            centre = tuple((n + 1) // 2 for n in sides)
            desc = any(V[x] == centre and note_d(V[y], centre) == 1 for x, y in ((a, b), (b, a)))
            if ({Wt[a], Wt[b]} == {0, 2}) != desc or (Wt[a] + Wt[b] == 2) != ({Wt[a], Wt[b]} == {0, 2}):
                n_bad_reform += 1
        else:
            lossfree = all(LAM[u][v] == 0 for u, v in steps)
            cond = lossfree and {Wt[a], Wt[b]} == {1, 3}
            # 'that is': one endpoint in the middle layer of the odd side, the other in a layer next to it
            j = 0 if sides[0] % 2 == 1 else 1
            mid = (sides[j] + 1) // 2
            desc = any(V[x][j] == mid and abs(V[y][j] - mid) == 1 for x, y in ((a, b), (b, a)))
            if ({Wt[a], Wt[b]} == {1, 3}) != desc or (Wt[a] + Wt[b] == 4) != ({Wt[a], Wt[b]} == {1, 3}):
                n_bad_reform += 1
        n_opt += opt
        n_cond += cond
        n_bad += (opt != cond)
    regime = 'a' if (k >= 1 and not two_odd) else ('b' if k == 0 else 'c')
    ok = (best == target and n_bad == 0 and n_bad_reform == 0)
    print(f"{'x'.join(map(str, sides)):6s} N={N} regime ({regime}) k={k} classes={ncls}: max={best} "
          f"S-c={target}; optimal orderings {n_opt}; orderings satisfying the conditions {n_cond}; "
          f"disagreements {n_bad}; disagreements of the unformalised reformulations {n_bad_reform}  "
          f"{'OK' if ok else 'MISMATCH'}", flush=True)
    return ok


if __name__ == "__main__":
    boxes = [(n,) for n in range(2, 10)] + [(2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (3, 3), (2, 2, 2)]
    res = [check(b) for b in boxes]
    print("all OK" if all(res) else "SOME MISMATCH", f"({len(boxes)} boxes)")
