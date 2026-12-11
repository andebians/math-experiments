import itertools
def pts(ns):
    return list(itertools.product(*[range(n) for n in ns]))
def run(ns):
    P = pts(ns); N = len(P)
    best = -1; cnt = 0
    for perm in itertools.permutations(range(N)):
        L = 0
        for a,b in zip(perm, perm[1:]):
            L += sum(abs(x-y) for x,y in zip(P[a],P[b]))
        if L > best: best, cnt = L, 1
        elif L == best: cnt += 1
    print(f"{'x'.join(map(str,ns)):10s} N={N:2d} M={best:3d} count={cnt}")
for ns in [(2,2),(2,3),(2,4),(3,3),(2,2,2)]:
    run(ns)
