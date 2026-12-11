import sys, itertools, ast
def formula(ns):
    N=1
    for n in ns: N*=n
    S=sum((N//n)*((n*n)//2) for n in ns)
    k=sum(1 for n in ns if n%2==0)
    if k==0: c=1
    elif len(ns)==2 and 2 in ns and sum(ns)%2==1: c=2
    else: c=k+(1<<(k-1))-1
    return S-c, N
def length(order, ns):
    tot=0
    for a,b in zip(order, order[1:]):
        tot+=sum(abs(x-y) for x,y in zip(a,b))
    return tot
def main():
    path=sys.argv[1]; ns=tuple(ast.literal_eval(sys.argv[2]))
    order=[tuple(p) for p in ast.literal_eval(open(path).read())]
    pred,N=formula(ns)
    ok_size = N==len(order)
    ok_perm = len(set(order))==N and all(0<=v[i]<ns[i] for v in order for i in range(len(ns)))
    L=length(order,ns)
    print(f"{ns} N={len(order)} len={L} formula={pred} perm={ok_perm} {'OK' if (ok_perm and L==pred) else 'FAIL'}")
main()
