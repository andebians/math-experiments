#!/usr/bin/env python3
"""Cross-check of the theorem on the class A (abelian normal Hall subgroup with cyclic complement) against the
minimality certificate: inside every order-multiset class of non-nilpotent groups of order < 288, all groups
that belong to the class A must lie in one block (= ~2-class) of the certificate.

usage: classA_crosscheck.py <dir of the certificate> <gap binary>
"""
import sys, os, re, subprocess, tempfile
certdir, gap = sys.argv[1], sys.argv[2]
classes = []          # (n, [ [members of block], ... ])
for fn in sorted(os.listdir(certdir)):
    m = re.fullmatch(r'o(\d+)\.txt', fn)
    if not m: continue
    n = int(m.group(1)); cur = None
    for line in open(os.path.join(certdir, fn)):
        tok = line.split()
        if not tok or tok[0].startswith('#'): continue
        if tok[0] == 'CLASS':
            cur = []; classes.append((n, cur))
        elif tok[0] == 'REP':
            cur.append([int(tok[1])])
        elif tok[0] == 'BIJ':
            assert int(tok[2]) == cur[-1][0]
            cur[-1].append(int(tok[1]))
ids = sorted({(n, i) for n, blocks in classes for b in blocks for i in b})
prog = '''
InA := function(G)
  local A, p, P;
  A := TrivialSubgroup(G);
  for p in Set(Factors(Size(G))) do
    P := SylowSubgroup(G, p);
    if IsNormal(G, P) and IsAbelian(P) then A := ClosureGroup(A, P); fi;
  od;
  return IsCyclic(G / A);
end;
IsZ := G -> ForAll(Set(Factors(Size(G))), p -> IsCyclic(SylowSubgroup(G, p)));
L := %s;;
for x in L do G := SmallGroup(x[1], x[2]); Print(x[1], " ", x[2], " ", InA(G), " ", IsZ(G), "\\n"); od;
QUIT;
''' % ('[' + ','.join('[%d,%d]' % x for x in ids) + ']')
with tempfile.NamedTemporaryFile('w', suffix='.g', delete=False) as f:
    f.write(prog); name = f.name
out = subprocess.run([gap, '-q', '-A', '-b', name], capture_output=True, text=True).stdout
os.unlink(name)
inA = {}; isZ = {}
for line in out.split('\n'):
    t = line.split()
    if len(t) == 4:
        inA[(int(t[0]), int(t[1]))] = t[2] == 'true'; isZ[(int(t[0]), int(t[1]))] = t[3] == 'true'
assert len(inA) == len(ids), (len(inA), len(ids))
bad = 0; tested = 0; pairs = 0; nA = sum(inA.values()); nZ = sum(isZ.values()); noniso = []
for n, blocks in classes:
    hit = [k for k, b in enumerate(blocks) if any(inA[(n, i)] for i in b)]
    members = [i for b in blocks for i in b if inA[(n, i)]]
    if len(members) >= 2:
        tested += 1; pairs += len(members) * (len(members) - 1) // 2
        noniso.append((n, members))
    if len(hit) > 1:
        bad += 1; print("VIOLATION", n, [[i for i in blocks[k] if inA[(n, i)]] for k in hit])
    # mixed blocks are allowed: a block may contain groups outside the class A
print(f"groups in order-multiset classes below 288: {len(ids)}; in the class A: {nA}; with all Sylow subgroups cyclic: {nZ}")
print(f"order-multiset classes containing at least two groups of the class A: {tested} ({pairs} pairs of non-isomorphic groups)")
print(f"classes in which the groups of the class A meet more than one ~2-class: {bad}")
print("examples (order, ids of the class-A members of one order-multiset class):", noniso[:12])
