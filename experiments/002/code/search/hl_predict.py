# Hardy-Littlewood / Green-Tao-Ziegler prediction for the number of (s,u) with 1<=s<=N, t1 s<=u<=t2 s and all nine forms prime
import math
M=[1367,277,87,107,1877,193,238,61,2273]; B=[59,1,-1,-1,65,1,1,-1,71]
t1,t2=-4.9,0.95
def primes_upto(n):
    sv=bytearray([1])*(n+1); sv[0]=sv[1]=0
    for i in range(2,int(n**0.5)+1):
        if sv[i]: sv[i*i::i]=bytearray(len(sv[i*i::i]))
    return [i for i in range(n+1) if sv[i]]
S=1.0; table=[]
for p in primes_upto(20000):
    # number of (s,u) mod p with all forms nonzero = p^2 - 1 - (p-1)*(number of distinct projective roots)
    roots=set()
    for k in range(9):
        m=M[k]%p; b=B[k]%p
        if m==0 and b==0: roots=None;break
        # form m s + b u = 0 -> projective point (s:u) = (b : -m)
        if b==0: roots.add(('inf',))          # s = 0
        else: roots.add(((-m*pow(b,-1,p))%p,))  # u/s... store u = -m/b * s  (s=1)
    c=len(roots)
    good=p*p-1-(p-1)*c
    beta=(good/p**2)/((1-1/p)**9)
    if p<=13: table.append((p,c,good,beta))
    S*=beta
print("local factors for small p (p, #covered points of P^1(F_p), #good pairs, beta_p):")
for t in table: print("   ",t)
print("singular series (primes <= 20000): %.1f"%S)
def integral(N,steps=400):
    tot=0.0
    ds=N/steps
    for i in range(steps):
        s=(i+0.5)*ds
        lo,hi=t1*s,t2*s; du=(hi-lo)/steps
        for j in range(steps):
            u=lo+(j+0.5)*du
            pr=1.0
            for k in range(9): pr*=math.log(M[k]*s+B[k]*u)
            tot+=ds*du/pr
    return tot
for N in (6000,20000,40000):
    print("N=%d: predicted count %.1f"%(N,S*integral(N)))
