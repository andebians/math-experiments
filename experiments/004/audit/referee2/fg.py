"""Generic exact tools (written for the second-round referee report; independent of the package code).

* canon(f, intern): exact canonical form of the functional graph of f : [N] -> [N]
  (AHU canonical forms of the in-trees, interned through a dictionary shared by all graphs compared,
   and the lexicographically least rotation of the cyclic sequence of tree ids on every cycle).
  Two functional graphs are isomorphic iff their canonical forms (with the same intern dict) are equal.
* iso(f, g): an explicit isomorphism phi with phi[f[x]] == g[phi[x]] for all x, or None.
  The result is always re-checked by verify(); a returned phi is therefore a certificate on its own.
* refine(funcs_list): colour refinement of several structures (V; F_1, ..., F_r) at once (joint colour
  names), using images and multisets of preimages.  Returns the stable colouring of each structure.
"""
from collections import Counter, defaultdict


def cyclic_nodes(f):
    n = len(f)
    indeg = [0] * n
    for x in range(n):
        indeg[f[x]] += 1
    stack = [x for x in range(n) if indeg[x] == 0]
    alive = [True] * n
    while stack:
        x = stack.pop()
        alive[x] = False
        y = f[x]
        indeg[y] -= 1
        if indeg[y] == 0:
            stack.append(y)
    return alive  # True exactly for nodes on cycles


def tree_ids(f, cyc, intern):
    """tid[x] = interned id of the rooted in-tree at x (only non-cyclic preimages are children)."""
    n = len(f)
    children = [[] for _ in range(n)]
    for x in range(n):
        if not cyc[x]:
            children[f[x]].append(x)
    tid = [None] * n
    # iterative post-order
    for root in range(n):
        if tid[root] is not None:
            continue
        stack = [(root, False)]
        while stack:
            x, done = stack.pop()
            if done:
                key = tuple(sorted(tid[y] for y in children[x]))
                tid[x] = intern.setdefault(key, len(intern))
            else:
                stack.append((x, True))
                for y in children[x]:
                    if tid[y] is None:
                        stack.append((y, False))
    return tid, children


def least_rotation(seq):
    L = len(seq)
    best = None
    bi = 0
    for i in range(L):
        r = tuple(seq[i:] + seq[:i])
        if best is None or r < best:
            best, bi = r, i
    return best, bi


def cycles(f, cyc):
    seen = set()
    out = []
    for x in range(len(f)):
        if cyc[x] and x not in seen:
            c = [x]
            seen.add(x)
            y = f[x]
            while y != x:
                c.append(y)
                seen.add(y)
                y = f[y]
            out.append(c)
    return out


def canon(f, intern):
    cyc = cyclic_nodes(f)
    tid, _ = tree_ids(f, cyc, intern)
    comps = []
    for c in cycles(f, cyc):
        rot, _ = least_rotation([tid[x] for x in c])
        comps.append((len(c), rot))
    return tuple(sorted(comps))


def iso(f, g):
    """explicit isomorphism of functional graphs f -> g, or None"""
    if len(f) != len(g):
        return None
    intern = {}
    cf, cg = cyclic_nodes(f), cyclic_nodes(g)
    tf, chf = tree_ids(f, cf, intern)
    tg, chg = tree_ids(g, cg, intern)
    compsf = defaultdict(list)
    compsg = defaultdict(list)
    for c in cycles(f, cf):
        rot, i = least_rotation([tf[x] for x in c])
        compsf[(len(c), rot)].append(c[i:] + c[:i])
    for c in cycles(g, cg):
        rot, i = least_rotation([tg[x] for x in c])
        compsg[(len(c), rot)].append(c[i:] + c[:i])
    if {k: len(v) for k, v in compsf.items()} != {k: len(v) for k, v in compsg.items()}:
        return None
    phi = [None] * len(f)

    def match_tree(x, y):
        stack = [(x, y)]
        while stack:
            a, b = stack.pop()
            phi[a] = b
            ca = sorted(chf[a], key=lambda z: tf[z])
            cb = sorted(chg[b], key=lambda z: tg[z])
            assert [tf[z] for z in ca] == [tg[z] for z in cb]
            stack.extend(zip(ca, cb))

    for key, lst in compsf.items():
        for c1, c2 in zip(lst, compsg[key]):
            for a, b in zip(c1, c2):
                match_tree(a, b)
    return phi


def verify(phi, f, g):
    n = len(f)
    if sorted(phi) != list(range(n)):
        return False
    return all(phi[f[x]] == g[phi[x]] for x in range(n))


def refine(structs, max_rounds=10**6):
    """structs: list of lists of functions (each function a list), all structures with the same number of
    functions.  Joint colour refinement.  Returns (list of colourings, number of colours, rounds)."""
    r = len(structs[0])
    cols = [[0] * len(s[0]) for s in structs]
    pre = []
    for s in structs:
        n = len(s[0])
        pl = []
        for F in s:
            p = [[] for _ in range(n)]
            for x in range(n):
                p[F[x]].append(x)
            pl.append(p)
        pre.append(pl)
    ncol = 1
    rounds = 0
    while rounds < max_rounds:
        rounds += 1
        sigs = []
        for s, col, pl in zip(structs, cols, pre):
            n = len(col)
            sg = []
            for x in range(n):
                sg.append((col[x],
                           tuple(col[F[x]] for F in s),
                           tuple(tuple(sorted(col[y] for y in p[x])) for p in pl)))
            sigs.append(sg)
        allsig = sorted(set(z for sg in sigs for z in sg))
        name = {z: i for i, z in enumerate(allsig)}
        cols = [[name[z] for z in sg] for sg in sigs]
        if len(allsig) == ncol:
            break
        ncol = len(allsig)
    return cols, ncol, rounds
