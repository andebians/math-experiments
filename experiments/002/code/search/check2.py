# Independent verification of a claimed pair of minimisers (exact integers, full enumeration).
import sys
def factor(m):
    f={}; p=2
    while p*p<=m:
        while m%p==0: f[p]=f.get(p,0)+1; m//=p
        p+=1 if p==2 else 2
    if m>1: f[m]=f.get(m,0)+1
    return f
def check(d,e):
    d=tuple(sorted(d)); e=tuple(sorted(e))
    n=d[0]*d[1]*d[2]
    assert n==e[0]*e[1]*e[2], "products differ"
    Fd=d[0]*d[1]+d[1]*d[2]+d[0]*d[2]; Fe=e[0]*e[1]+e[1]*e[2]+e[0]*e[2]
    print("n =",n); print("d =",d,"F =",Fd); print("e =",e,"F =",Fe)
    fn={}
    for x in d:
        for p,k in factor(x).items(): fn[p]=fn.get(p,0)+k
    prod=1
    for p,k in fn.items(): prod*=p**k
    assert prod==n
    print("factorisation:", " * ".join(f"{p}^{k}" if k>1 else str(p) for p,k in sorted(fn.items())))
    divs=[1]
    for p,k in fn.items(): divs=[x*p**j for x in divs for j in range(k+1)]
    divs.sort(); print("number of divisors:",len(divs))
    vals=[]
    for a in divs:
        if a*a*a>n: break
        r=n//a
        for b in divs:
            if b<a: continue
            if b*b>r: break
            if r%b: continue
            c=r//b; vals.append((a*b+b*c+c*a,(a,b,c)))
    vals.sort()
    print("triples examined:",len(vals))
    for v in vals[:4]: print("   ",v)
    best=vals[0][0]; arg=[t for F,t in vals if F==best]
    return Fd==Fe and d!=e and best==Fd and sorted(arg)==sorted([d,e])
d=tuple(int(x) for x in sys.argv[1].split(',')); e=tuple(int(x) for x in sys.argv[2].split(','))
print("TWO DISTINCT MINIMISERS CONFIRMED" if check(d,e) else "NOT CONFIRMED")
