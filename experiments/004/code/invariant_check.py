# Independent recomputation of Phi from power sequences only (x^t = seq_x[t mod ord x]).
from analyze import load
gs={g[1]:g[2] for g in load('split/o288.txt') if g[1] in (610,621)}
for gid,seqs in gs.items():
    o=[len(s) for s in seqs]; pw=lambda x,t: seqs[x][t%o[x]]
    r=lambda z: sum(1 for x in range(288) if o[x]==4 and pw(x,2)==z)
    s=lambda a: sum(1 for y in range(288) if o[y]==6 and pw(y,4)==a)
    phi=sum(1 for x in range(288) if o[x]==12 and r(pw(x,6))==84 and s(pw(x,4))==19)
    print(f'SmallGroup(288,{gid}): Phi = {phi}')
