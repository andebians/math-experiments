def Sc(a,b):
    N=a*b
    S=(N//a)*((a*a)//2)+(N//b)*((b*b)//2)
    k=(a%2==0)+(b%2==0)
    c=1 if k==0 else (k+(1<<(k-1))-1)
    return S-c
def jiang(a,b):
    if a%2==0 and b%2==0: return (a*a*b+b*b*a)//2-3
    if a%2==0 and b%2==1: return (a*a*b+b*b*a-a)//2-1
    if a%2==1 and b%2==1: return (a*a*b+b*b*a-a-b)//2-1
    if a%2==1 and b%2==0: return jiang(b,a)
bad=[(a,b) for a in range(3,61) for b in range(3,61) if jiang(a,b)!=Sc(a,b)]
print("pairs:", 58*58, "mismatches:", len(bad), bad[:5])
