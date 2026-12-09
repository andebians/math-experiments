#!/usr/bin/env python3
"""gen_cert.py -- generator of the minimality certificate (orders < 288).

NOT part of the trusted base: everything written by this program is re-checked
from scratch by verify_minimality.g (GAP only).  See README.md.

Input : work/pow_<n>.txt, produced by export_powers.g (power sequences of all
        elements of the non-nilpotent groups of order n that share their
        multiset of element orders with at least one other group).
Output: cert/o<n>.txt (one file per order that has such classes), cert/INDEX.txt,
        control/o288_class610.txt (positive control), a log on stdout, and
        logs/generator_sep.txt (the smallest separating t this program predicts
        for every pair of representatives; compared afterwards with the SEP
        lines printed by the GAP verifier).

Method, for every class C of groups with a common order multiset:
  1. Gamma_t signature of every group: exact canonical form of the functional
     graph x -> x^t for t = 0..exp-1 (only used to predict what the verifier
     will see and to report the smallest separating t).
  2. Poset of cyclic subgroups, coloured by order; its Hasse diagram (C -- C^p,
     p prime dividing |C|) is canonically labelled by nauty (dreadnaut).
     Equal canonical graphs  <=>  isomorphic weighted posets.
  3. For groups G, R with isomorphic posets (phi: cyclic subgroups of G ->
     cyclic subgroups of R) a power-preserving bijection f: G -> R is built:
     every group gets a coherent system of generators g_C of its cyclic
     subgroups (g_C^p = g_{C^p} for |C| a power of p; g_C = product of the
     g_{C_p} over the Sylow subgroups of C in general), and
     f(g_C^j) = h_{phi(C)}^j for all j coprime to |C|.
  4. Every f is checked here against all power maps t = 0..exp-1 before it is
     written (the GAP verifier checks it again, independently).

Deterministic: no randomness, all iteration orders are sorted; representatives
are the smallest SmallGroup ids of their classes.
"""
import math
import os
import subprocess
import sys
import time
from collections import Counter, defaultdict

LIMIT = 288
CONTROL = (288, 610, 621)
HERE = os.path.dirname(os.path.abspath(__file__))
DREADNAUT = os.environ.get("DREADNAUT", "dreadnaut")


def log(*a):
    print(*a, flush=True)


# ----------------------------------------------------------------------------
# loading
# ----------------------------------------------------------------------------
class Grp:
    __slots__ = ("n", "id", "seqs", "ords", "exp", "om", "sig", "sub_of", "gens",
                 "sord", "edges", "cg", "canon", "lab")

    def __init__(self, n, i, seqs):
        self.n, self.id, self.seqs = n, i, seqs
        assert len(seqs) == n, (n, i, len(seqs))
        self.ords = [len(s) for s in seqs]
        e = 1
        for o in self.ords:
            e = e * o // math.gcd(e, o)
        self.exp = e
        self.om = tuple(sorted(Counter(self.ords).items()))
        ident = seqs[0][0]
        assert self.ords[ident] == 1
        for k, s in enumerate(seqs):
            assert s[0] == ident and (len(s) == 1 or s[1] == k), (n, i, k)
            assert len(set(s)) == len(s)

    def pw(self, k, t):
        s = self.seqs[k]
        return s[t % len(s)]


def load(fn):
    groups, cur = [], None
    with open(fn) as fh:
        for line in fh:
            if line.startswith("G "):
                if cur is not None:
                    groups.append(Grp(*cur))
                _, n, i = line.split()
                cur = (int(n), int(i), [])
            else:
                cur[2].append([int(a) - 1 for a in line.strip().split(",")])
    if cur is not None:
        groups.append(Grp(*cur))
    return groups


# ----------------------------------------------------------------------------
# exact canonical form of a functional graph
# ----------------------------------------------------------------------------
class Interner(dict):
    """exact dictionary key -> small integer (Python dicts compare keys by equality)"""

    def code(self, key):
        v = self.get(key)
        if v is None:
            v = len(self) + 1
            self[key] = v
        return v


TREES = Interner()   # rooted trees: sorted tuple of child codes -> code
FORMS = Interner()   # canonical forms of functional graphs -> code


def fg_canon(img):
    n = len(img)
    deg = [0] * n
    for y in img:
        deg[y] += 1
    kids = [[] for _ in range(n)]
    removed = [False] * n
    stack = [v for v in range(n) if deg[v] == 0]
    while stack:
        v = stack.pop()
        removed[v] = True
        c = TREES.code(tuple(sorted(kids[v])))
        w = img[v]
        kids[w].append(c)
        deg[w] -= 1
        if deg[w] == 0:
            stack.append(w)
    comps = []
    seen = [False] * n
    for v in range(n):
        if not removed[v] and not seen[v]:
            cyc, x = [], v
            while not seen[x]:
                seen[x] = True
                cyc.append(TREES.code(tuple(sorted(kids[x]))))
                x = img[x]
            comps.append(min(tuple(cyc[r:] + cyc[:r]) for r in range(len(cyc))))
    comps.sort()
    return FORMS.code(tuple(comps))


def signature(g):
    return tuple(fg_canon([s[t % len(s)] for s in g.seqs]) for t in range(g.exp))


# ----------------------------------------------------------------------------
# poset of cyclic subgroups
# ----------------------------------------------------------------------------
def factor(m):
    f, p = {}, 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 1
            m //= p
        p += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


def build_poset(g):
    sub_id, sub_of, gens, sord = {}, [None] * g.n, [], []
    for k in range(g.n):
        key = frozenset(g.seqs[k])
        c = sub_id.get(key)
        if c is None:
            c = len(gens)
            sub_id[key] = c
            gens.append([])
            sord.append(len(key))
        sub_of[k] = c
        gens[c].append(k)
    edges = set()
    for c in range(len(gens)):
        x = gens[c][0]
        for p in factor(sord[c]):
            d = sub_of[g.pw(x, p)]
            assert sord[d] * p == sord[c]
            edges.add((c, d))
    g.sub_of, g.gens, g.sord, g.edges = sub_of, gens, sord, edges
    # coherent generators
    cg = [None] * len(gens)
    for c in sorted(range(len(gens)), key=lambda c: (sord[c], c)):
        m = sord[c]
        pf = factor(m)
        if m == 1:
            cg[c] = gens[c][0]
        elif len(pf) == 1:
            (p,) = pf
            for x in gens[c]:
                y = g.pw(x, p)
                if cg[sub_of[y]] == y:
                    cg[c] = x
                    break
        else:
            for x in gens[c]:
                ok = True
                for p, a in pf.items():
                    q = p ** a
                    mp = m // q
                    e = mp * pow(mp, -1, q) % m      # e = 1 mod q, e = 0 mod m/q
                    y = g.pw(x, e)                   # the p-part of x
                    if cg[sub_of[y]] != y:
                        ok = False
                        break
                if ok:
                    cg[c] = x
                    break
        assert cg[c] is not None, (g.n, g.id, c)
    g.cg = cg


def dreadnaut_canon(groups):
    """canonical labelling of the order-coloured Hasse diagram of every group"""
    inp = ["l=0", "c -a -m"]
    for g in groups:
        N = len(g.gens)
        adj = defaultdict(list)
        for (c, d) in sorted(g.edges):
            a, b = (c, d) if c < d else (d, c)
            adj[a].append(b)
        inp.append("n=%d g" % N)
        for a in sorted(adj):
            inp.append("%d: %s;" % (a, " ".join(map(str, sorted(adj[a])))))
        inp.append(".")
        cells = defaultdict(list)
        for c in range(N):
            cells[g.sord[c]].append(c)
        inp.append("f=[" + "|".join(",".join(map(str, cells[o])) for o in sorted(cells)) + "]")
        inp.append("x")
        inp.append('"MARK A %d\\n"' % g.id)
        inp.append("b")
        inp.append('"MARK B %d\\n"' % g.id)
    inp.append("q")
    res = subprocess.run([DREADNAUT], input="\n".join(inp) + "\n", capture_output=True,
                         text=True, check=True)
    lines = res.stdout.split("\n")
    byid = {g.id: g for g in groups}
    i, done = 0, 0
    while i < len(lines):
        if lines[i].startswith("MARK A "):
            gid = int(lines[i].split()[2])
            g = byid[gid]
            i += 1
            lab, graph = [], []
            while not lines[i].startswith("MARK B "):
                if ":" in lines[i]:
                    graph.append(" ".join(lines[i].split()))
                else:
                    assert not graph
                    lab.extend(int(a) for a in lines[i].split())
                i += 1
            assert int(lines[i].split()[2]) == gid
            N = len(g.gens)
            assert sorted(lab) == list(range(N)), (g.n, g.id)
            assert len(graph) == N, (g.n, g.id, len(graph), N)
            # prefix the colour profile so that equal text <=> isomorphic coloured graphs
            prof = sorted(Counter(g.sord).items())
            g.canon = repr(prof) + "\n" + "\n".join(graph)
            g.lab = lab
            done += 1
        i += 1
    assert done == len(groups), (done, len(groups))


def poset_iso(g, r):
    """isomorphism phi of the weighted cyclic-subgroup posets, from the canonical labellings"""
    assert g.canon == r.canon
    phi = [None] * len(g.gens)
    for a, b in zip(g.lab, r.lab):
        phi[a] = b
    # independent check that phi is an isomorphism of weighted posets (Hasse diagrams)
    assert sorted(phi) == list(range(len(r.gens)))
    assert all(g.sord[c] == r.sord[phi[c]] for c in range(len(phi)))
    assert {(phi[c], phi[d]) for (c, d) in g.edges} == r.edges
    return phi


def build_bijection(g, r, phi):
    f = [None] * g.n
    for c in range(len(g.gens)):
        m = g.sord[c]
        a, b = g.cg[c], r.cg[phi[c]]
        for j in range(m):
            if math.gcd(j, m) == 1:
                x = g.pw(a, j)
                assert f[x] is None
                f[x] = r.pw(b, j)
    assert sorted(f) == list(range(g.n))
    return f


def check_bijection(g, r, f):
    """f(x^t) = f(x)^t for all x and all t in [0..exp-1]"""
    if g.exp != r.exp or sorted(f) != list(range(g.n)):
        return False
    e = g.exp
    for k in range(g.n):
        sk, sr = g.seqs[k], r.seqs[f[k]]
        lk, lr = len(sk), len(sr)
        for t in range(e):
            if f[sk[t % lk]] != sr[t % lr]:
                return False
    return True


# ----------------------------------------------------------------------------
# one order
# ----------------------------------------------------------------------------
def process(n, groups, outfn, stats, tdist, seplines):
    t0 = time.time()
    for g in groups:
        g.sig = signature(g)
        build_poset(g)
    dreadnaut_canon(groups)
    byom = defaultdict(list)
    for g in groups:
        byom[g.om].append(g)
    classes = sorted((sorted(c, key=lambda g: g.id) for c in byom.values()), key=lambda c: c[0].id)
    assert all(len(c) >= 2 for c in classes)
    out = ["# order %d: partition of the order-multiset classes of non-nilpotent groups into ~2-classes" % n,
           "ORDER %d CLASSES %d GROUPS %d" % (n, len(classes), len(groups))]
    nbij = np2 = 0
    unsep = []
    for ci, cls in enumerate(classes, 1):
        bycanon = defaultdict(list)
        for g in cls:
            bycanon[g.canon].append(g)
        p2 = sorted(bycanon.values(), key=lambda c: c[0].id)
        out.append("CLASS %d GROUPS %d P2CLASSES %d" % (ci, len(cls), len(p2)))
        for sub in p2:
            rep = sub[0]
            out.append("REP %d" % rep.id)
            for g in sub[1:]:
                assert g.sig == rep.sig, ("nauty-isomorphic posets but different Gamma signatures", n, g.id, rep.id)
                phi = poset_iso(g, rep)
                f = build_bijection(g, rep, phi)
                if not check_bijection(g, rep, f):
                    raise RuntimeError("constructed bijection fails: %d %d %d" % (n, g.id, rep.id))
                out.append("BIJ %d %d : %s" % (g.id, rep.id, " ".join(str(v + 1) for v in f)))
                nbij += 1
            stats["pairs_in_same_p2class"] += len(sub) * (len(sub) - 1) // 2
        np2 += len(p2)
        stats["pairs_in_same_om_class"] += len(cls) * (len(cls) - 1) // 2
        # predicted separation of the representatives by Gamma_t
        reps = [sub[0] for sub in p2]
        for a in range(len(reps)):
            for b in range(a + 1, len(reps)):
                A, B = reps[a], reps[b]
                w = next((t for t in range(A.exp) if A.sig[t] != B.sig[t]), None)
                if w is None:
                    unsep.append((n, A.id, B.id))
                    log("!!! order %d: SmallGroup(%d,%d) and SmallGroup(%d,%d) have identical Gamma_t for all t "
                        "but non-isomorphic weighted posets of cyclic subgroups (no ~2 bijection found)"
                        % (n, n, A.id, n, B.id))
                else:
                    tdist[w] += 1
                    stats["rep_pairs_separated"] += 1
                    seplines.append("SEP %d %d %d t=%d" % (n, A.id, B.id, w))
    out.append("END %d" % n)
    with open(outfn, "w") as fh:
        fh.write("\n".join(out) + "\n")
    stats["orders_with_classes"] += 1
    stats["om_classes"] += len(classes)
    stats["groups"] += len(groups)
    stats["p2classes"] += np2
    stats["bijections"] += nbij
    stats["om_classes_single_p2class"] += sum(1 for c in classes if len({g.canon for g in c}) == 1)
    log("order %3d: %4d classes, %5d groups, %5d ~2-classes, %5d bijections, %d unseparated rep pairs, %.1fs"
        % (n, len(classes), len(groups), np2, nbij, len(unsep), time.time() - t0))
    return (len(classes), len(groups), np2, nbij), unsep


def is_prime_power(n):
    return len(factor(n)) == 1


def main():
    T0 = time.time()
    os.chdir(HERE)
    os.makedirs("cert", exist_ok=True)
    os.makedirs("control", exist_ok=True)
    ver = subprocess.run([DREADNAUT, "--version"], capture_output=True, text=True)
    log("generator: python %s, %s" % (sys.version.split()[0], (ver.stdout + ver.stderr).strip().split("\n")[0]))
    stats, tdist, index, allunsep, seplines = Counter(), Counter(), {}, [], []
    for n in range(2, LIMIT):
        if is_prime_power(n):
            continue
        fn = os.path.join("work", "pow_%d.txt" % n)
        if not os.path.exists(fn):
            index[n] = (0, 0, 0, 0)
            continue
        groups = load(fn)
        assert all(g.n == n for g in groups)
        index[n], unsep = process(n, groups, os.path.join("cert", "o%d.txt" % n), stats, tdist, seplines)
        allunsep += unsep
    with open(os.path.join("cert", "INDEX.txt"), "w") as fh:
        fh.write("# n  order-multiset-classes  groups  ~2-classes  bijections   (every non-prime-power n in [2..%d])\n" % (LIMIT - 1))
        for n in sorted(index):
            fh.write("%d %d %d %d %d\n" % ((n,) + index[n]))
        tot = [sum(v[k] for v in index.values()) for k in range(4)]
        fh.write("TOTAL %d %d %d %d %d\n" % ((len(index),) + tuple(tot)))
    log("")
    log("SUMMARY (orders < %d)" % LIMIT)
    log("non-prime-power orders in [2..%d]: %d" % (LIMIT - 1, len(index)))
    for k in ("orders_with_classes", "om_classes", "om_classes_single_p2class", "groups", "p2classes",
              "bijections", "pairs_in_same_om_class", "pairs_in_same_p2class", "rep_pairs_separated"):
        log("%-28s %d" % (k, stats[k]))
    log("smallest separating t (representative pairs): " + ", ".join("t=%d: %d" % kv for kv in sorted(tdist.items())))
    log("unseparated representative pairs below %d: %s" % (LIMIT, allunsep))
    # positive control
    n, i0, i1 = CONTROL
    fn = os.path.join("work", "pow_%d_class%d.txt" % (n, i0))
    cstats, ctd = Counter(), Counter()
    log("")
    log("POSITIVE CONTROL: order %d, order-multiset class of SmallGroup(%d,%d)" % (n, n, i0))
    groups = load(fn)
    _, unsep = process(n, groups, os.path.join("control", "o%d_class%d.txt" % (n, i0)), cstats, ctd, seplines)
    # predicted witnesses, to be compared with the SEP lines printed by the GAP verifier
    os.makedirs("logs", exist_ok=True)
    with open(os.path.join("logs", "generator_sep.txt"), "w") as fh:
        fh.write("\n".join(seplines) + "\n")
    log("control: groups %s" % [g.id for g in groups])
    log("control: smallest separating t: " + ", ".join("t=%d: %d" % kv for kv in sorted(ctd.items())))
    log("control: unseparated representative pairs: %s (expected [(%d, %d, %d)])" % (unsep, n, i0, i1))
    log("")
    ok = (not allunsep) and unsep == [(n, i0, i1)]
    log("generator finished in %.1fs: %s" % (time.time() - T0, "OK" if ok else "UNEXPECTED RESULT"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
