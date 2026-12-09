#!/usr/bin/env python3
"""Search for pairs G ~5 H, G not~2 H among groups A : B with A elementary abelian p-group (diagonal action
through characters of B) and B abelian of order coprime to p -- groups all of whose Sylow subgroups are abelian.

usage: agroup_search.py p nmax e1 e2 ...      (B = Z_e1 x Z_e2 x ..., exp(B) | p-1)
Groups are grouped by the complete ~5 invariant (exact canonical forms of Gamma_t for all t mod exponent);
inside a ~5 class, a ~2 invariant (colour refinement of the structure (G, all power maps), with globally
consistent colour names) is compared.  Different refinement histograms inside one ~5 class = separating pair.

Caution: the test is one-sided.  Different histograms prove that there is no power-preserving bijection, but equal
histograms prove nothing: colour refinement fails to separate two of the separating pairs of order 486 (see
two_exponents.py).  So "separating classes: 0" means that this search detected no pair, not that none exists.  For
B = C_2^k the exact criteria of elab_search.py should be used instead.
"""
import sys, itertools, math
from collections import Counter, defaultdict
from family_a import Canon

GLOBAL = {}
def gid(key):
    return GLOBAL.setdefault(key, len(GLOBAL))

def build(p, es, chars):
    """chars: list of exponent vectors; character chi(g) = w^(sum_k chars[k]*g[k]*(E/e_k)) with w of order E=exp(B)."""
    E = 1
    for e in es: E = E * e // math.gcd(E, e)
    w = next(z for z in range(1, p) if all(pow(z, k, p) != 1 for k in range(1, E)) and pow(z, E, p) == 1)
    Bel = list(itertools.product(*[range(e) for e in es]))
    n = len(chars)
    def chi(c, g):
        return pow(w, sum(ck * gk * (E // ek) for ck, gk, ek in zip(c, g, es)) % E, p)
    act = {g: [chi(c, g) for c in chars] for g in Bel}
    Ael = list(itertools.product(range(p), repeat=n))
    elems = [(a, g) for g in Bel for a in Ael]
    idx = {x: i for i, x in enumerate(elems)}
    def mul(x, y):
        (a, g), (b, h) = x, y
        s = act[g]
        return (tuple((ai + si * bi) % p for ai, si, bi in zip(a, s, b)), tuple((gk + hk) % ek for gk, hk, ek in zip(g, h, es)))
    exp = E * p
    N = len(elems)
    cur = [idx[(tuple([0] * n), tuple([0] * len(es)))]] * N
    pw = []
    for t in range(exp):
        pw.append(cur)
        cur = [idx[mul(elems[cur[v]], elems[v])] for v in range(N)]
    assert cur == pw[0]
    return pw

def refine_global(pw, rounds=None):
    exp = len(pw); N = len(pw[0]); e = pw[0][0]
    col = []
    for v in range(N):
        o = next(t for t in range(1, exp + 1) if pw[t % exp][v] == e)
        col.append(gid(('o', o)))
    ncl = len(set(col))
    while True:
        roots = [[Counter() for _ in range(N)] for _ in range(exp)]
        for t in range(exp):
            row = pw[t]
            for v in range(N):
                roots[t][row[v]][col[v]] += 1
        new = [gid((col[v], tuple(col[pw[t][v]] for t in range(exp)),
                    tuple(tuple(sorted(roots[t][v].items())) for t in range(exp)))) for v in range(N)]
        n2 = len(set(new))
        col = new
        if n2 == ncl:
            return tuple(sorted(Counter(col).items()))
        ncl = n2

def main():
    p = int(sys.argv[1]); nmax = int(sys.argv[2]); es = [int(x) for x in sys.argv[3:]]
    allchars = [c for c in itertools.product(*[range(e) for e in es]) if any(c)]
    canon = Canon()
    total = 0; found = 0
    for n in range(1, nmax + 1):
        classes = defaultdict(list)
        for chars in itertools.combinations_with_replacement(allchars, n):
            pw = build(p, es, list(chars))
            key5 = tuple(canon.functional_graph(row) for row in pw)
            classes[key5].append(chars)
            total += 1
        nontrivial = 0
        for key5, members in classes.items():
            if len(members) < 2: continue
            keys2 = defaultdict(list)
            for chars in members:
                keys2[refine_global(build(p, es, list(chars)))].append(chars)
            if len(keys2) > 1:
                nontrivial += 1; found += 1
                print(f"SEPARATING ~5 class: p={p} B={es} n={n} order={p**n*math.prod(es)}")
                for k2, ms in keys2.items():
                    print("    ~2-refinement class:", ms[:3], f"({len(ms)} multisets)")
        print(f"p={p} B={es} n={n}: {sum(len(m) for m in classes.values())} character multisets, {len(classes)} ~5 classes, separating classes: {nontrivial}", flush=True)
    print(f"done: {total} groups, separating ~5 classes found: {found}")
if __name__ == '__main__':
    main()
