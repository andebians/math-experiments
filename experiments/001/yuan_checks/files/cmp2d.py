def Mc(ns):
    N=1
    for n in ns: N*=n
    S=sum((N//n)*((n*n)//2) for n in ns)
    k=sum(1 for n in ns if n%2==0)
    if k==0: c=1
    elif len(ns)==2 and 2 in ns and sum(ns)%2==1: c=2
    else: c=k+(1<<(k-1))-1
    return S-c, S, k
def kappa_user(m,n):
    if m%2==1 and m>=3 and n%2==0 and n>=4: return 0
    if n%2==1 and n>=3 and m%2==0 and m>=4: return 0
    return 1
bad=[]
for m in range(2,201):
    for n in range(2,201):
        M,S,k = Mc([m,n])
        if (S-k)-M != kappa_user(m,n): bad.append((m,n,(S-k)-M,kappa_user(m,n)))
print("pairs checked:", 199*199, "disagreements:", len(bad), bad[:8])
