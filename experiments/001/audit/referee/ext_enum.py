"""Task 2b: enumerate ALL orderings of every box with N <= 9 (every order of the sides,
sides >= 2) and test Theorem 'ext' exactly as stated in the note, in both directions.
Also checks Lemma 'step', the cost identity, the upper bound, and the counts of Remark 'indep'.

Everything is derived from the definitions in the text:
  x_i(v) = 2 v_i - n_i - 1,  w(v) = sum |x_i(v)|,  central <=> w(v) = k,
  clash i <=> x_i(u) x_i(v) > 0,  lambda(u,v) = sum over clashes of min(|x_i(u)|,|x_i(v)|),
  sigma(v) = signs on the even sides, class(v) = {sigma(v), -sigma(v)}.
Lengths are computed with |x-y| on the original coordinates only.
"""
import sys
import time
from itertools import permutations

from common import S_of, c_of, formula, ordered_boxes, points, dist

maxN = int(sys.argv[1]) if len(sys.argv) > 1 else 9


def analyse(sides):
    r = len(sides)
    pts = points(sides)
    N = len(pts)
    even = [i for i in range(r) if sides[i] % 2 == 0]
    k = len(even)
    two_odd = (r == 2 and 2 in sides and any(n % 2 == 1 for n in sides))
    X = [tuple(2 * v[i] - sides[i] - 1 for i in range(r)) for v in pts]
    W = [sum(abs(a) for a in x) for x in X]
    central = [W[v] == k for v in range(N)]
    sig = [tuple(1 if X[v][i] > 0 else -1 for i in even) for v in range(N)]
    cls = [frozenset([s, tuple(-a for a in s)]) for s in sig]
    classes = sorted(set(cls), key=lambda c: sorted(c))
    ncls = len(classes)
    clsid = [classes.index(c) for c in cls]
    D = [[dist(pts[u], pts[v]) for v in range(N)] for u in range(N)]
    LAM = [[sum(min(abs(X[u][i]), abs(X[v][i])) for i in range(r) if X[u][i] * X[v][i] > 0)
            for v in range(N)] for u in range(N)]
    # Lemma step: d = (w(u)+w(v))/2 - lambda, and parity statements
    for u in range(N):
        for v in range(N):
            assert 2 * D[u][v] == W[u] + W[v] - 2 * LAM[u][v], "Lemma step fails"
            for i in range(r):
                if X[u][i] * X[v][i] > 0:
                    m = min(abs(X[u][i]), abs(X[v][i]))
                    if sides[i] % 2 == 0:
                        assert m % 2 == 1 and m >= 1
                    else:
                        assert m % 2 == 0 and m >= 2
            if u != v and cls[u] != cls[v]:
                assert LAM[u][v] >= 1
    assert all(W[v] % 2 == k % 2 and W[v] >= k for v in range(N))
    if k >= 1:
        assert ncls == 2 ** (k - 1)
    S = S_of(sides)
    assert sum(W) == S
    c = c_of(sides)
    need_changes = (2 ** (k - 1) - 1) if k >= 1 else None
    # geometric descriptions used in (b), (c)
    centre = None
    if k == 0:
        centre = tuple((n + 1) // 2 for n in sides)
    best = -1
    nopt = 0
    ncond = 0
    mismatch = 0
    e2_equiv_bad = 0
    thatis_bad = 0
    mincost = None
    # statistics for Remark 'indep': number of non-optimal orderings violating exactly one of E1..E4
    viol_only = {1: 0, 2: 0, 3: 0, 4: 0}
    viol_example = {}
    lengths = {}
    results = []
    rng = range(N - 1)
    for p in permutations(range(N)):
        L = 0
        loss = 0
        for t in rng:
            L += D[p[t]][p[t + 1]]
        for t in rng:
            loss += LAM[p[t]][p[t + 1]]
        cost2 = W[p[0]] + W[p[-1]] + 2 * loss  # twice the cost
        assert 2 * L == 2 * S - cost2, "cost identity fails"
        if mincost is None or cost2 < mincost:
            mincost = cost2
        # --- conditions of Theorem ext ---
        if k >= 1 and not two_odd:
            E1 = central[p[0]] and central[p[-1]]
            s = 0
            E3 = True
            E4 = True
            for t in rng:
                u, v = p[t], p[t + 1]
                if clsid[u] != clsid[v]:
                    s += 1
                    if LAM[u][v] != 1:
                        E4 = False
                else:
                    if LAM[u][v] != 0:
                        E3 = False
            E2 = (s == need_changes)
            # reformulation: for every class its vertices are consecutive in pi
            seen_blocks = 1
            first = {}
            last = {}
            for t in range(N):
                ci = clsid[p[t]]
                if ci not in first:
                    first[ci] = t
                last[ci] = t
            consec = all(all(clsid[p[t]] == ci for t in range(first[ci], last[ci] + 1)) for ci in first)
            if consec != E2:
                e2_equiv_bad += 1
            cond = E1 and E2 and E3 and E4
            nviol = (not E1) + (not E2) + (not E3) + (not E4)
            if nviol == 1:
                which = 1 if not E1 else 2 if not E2 else 3 if not E3 else 4
                viol_only[which] += 1
                if which not in viol_example:
                    viol_example[which] = (p, L)
        elif k == 0:
            cond = (loss == 0) and (sorted([W[p[0]], W[p[-1]]]) == [0, 2])
            a, b = pts[p[0]], pts[p[-1]]
            thatis = (loss == 0) and ((a == centre and dist(b, centre) == 1) or (b == centre and dist(a, centre) == 1))
            if thatis != cond:
                thatis_bad += 1
        else:  # 2 x odd
            cond = (loss == 0) and (sorted([W[p[0]], W[p[-1]]]) == [1, 3])
            j = 0 if sides[0] % 2 == 1 else 1  # index of the odd side
            mid = (sides[j] + 1) // 2
            a, b = pts[p[0]][j], pts[p[-1]][j]
            thatis = (loss == 0) and ((a == mid and abs(b - mid) == 1) or (b == mid and abs(a - mid) == 1))
            if thatis != cond:
                thatis_bad += 1
        results.append((L, cond))
        if L > best:
            best = L
    import math
    assert len(results) == math.factorial(N), 'not all permutations enumerated'
    for (L, cond) in results:
        opt = (L == best)
        nopt += opt
        ncond += cond
        if opt != cond:
            mismatch += 1
    return dict(sides=sides, N=N, k=k, best=best, formula=formula(sides), S=S, c=c, mincost2=mincost,
                nopt=nopt, ncond=ncond, mismatch=mismatch, e2_equiv_bad=e2_equiv_bad, thatis_bad=thatis_bad,
                viol_only=viol_only, viol_example={w: ([pts[i] for i in pp], L) for w, (pp, L) in viol_example.items()},
                two_odd=two_odd)


def main():
    boxes = ordered_boxes(maxN)

    def prod(t):
        q = 1
        for x in t:
            q *= x
        return q

    boxes.sort(key=lambda b: (prod(b), len(b), b))
    print("number of boxes (every order of sides) with N <= %d: %d" % (maxN, len(boxes)))
    allok = True
    for b in boxes:
        t0 = time.time()
        res = analyse(b)
        ok = (res["best"] == res["formula"] and res["mismatch"] == 0 and res["e2_equiv_bad"] == 0
              and res["thatis_bad"] == 0 and res["mincost2"] == 2 * res["c"])
        allok = allok and ok
        print("x".join(map(str, b)), "N=%d k=%d" % (res["N"], res["k"]),
              "M=%d formula=%d" % (res["best"], res["formula"]),
              "#optimal=%d #satisfying-conditions=%d mismatches=%d" % (res["nopt"], res["ncond"], res["mismatch"]),
              "E2-reformulation-mismatches=%d" % res["e2_equiv_bad"],
              "'that is'-mismatches=%d" % res["thatis_bad"],
              "case=%s" % ("(c)" if res["two_odd"] else "(b)" if res["k"] == 0 else "(a)"),
              "violating-exactly-one(non-optimal):%s" % res["viol_only"] if (res["k"] >= 1 and not res["two_odd"]) else "",
              "OK" if ok else "FAIL", "[%.1fs]" % (time.time() - t0), flush=True)
    print("ALL OK" if allok else "SOME FAILED")


if __name__ == "__main__":
    main()
