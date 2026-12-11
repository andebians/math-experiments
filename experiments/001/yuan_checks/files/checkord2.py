import sys
def formula(ns):
    N=1
    for n in ns: N*=n
    S=sum((N//n)*((n*n)//2) for n in ns)
    k=sum(1 for n in ns if n%2==0)
    if k==0: c=1
    elif len(ns)==2 and 2 in ns and sum(ns)%2==1: c=2
    else: c=k+(1<<(k-1))-1
    return S-c, N
def main():
    path, box = sys.argv[1], sys.argv[2]
    ns = tuple(int(x) for x in box.split(","))
    toks = [t for t in open(path).read().split() if t.isdigit() and len(t)==len(ns)]
    order = [tuple(int(ch) for ch in t) for t in toks]
    pred, N = formula(ns)
    ok = len(order)==N and len(set(order))==N and all(all(1<=v[i]<=ns[i] for i in range(len(ns))) for v in order)
    L = sum(sum(abs(x-y) for x,y in zip(a,b)) for a,b in zip(order, order[1:]))
    print(f"{'x'.join(map(str,ns)):>14} N={len(order):<5} len={L:<6} pred={pred:<6} perm={ok} {'OK' if ok and L==pred else 'FAIL'}")
main()
