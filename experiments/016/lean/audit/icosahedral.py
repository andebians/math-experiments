import itertools,math
from collections import Counter
p=11
def mul(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))%p for j in range(3)) for i in range(3))
I=((1,0,0),(0,1,0),(0,0,1))
u=(1,8,7)
A0=tuple(tuple((6*u[i]*u[j]-(i==j))%p for j in range(3)) for i in range(3))
Am=((5,4,9),(4,9,8),(9,8,7))
B=((0,0,1),(1,0,0),(0,1,0))
det=lambda M:(M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))%p
def order(M):
    n=1;X=M
    while X!=I:
        X=mul(X,M);n+=1
        if n>5000:return None
    return n
print("6uu^T-I =",A0,"; printed in the first draft (wrong):",Am)
for name,A in(("formula",A0),("first draft",Am)):
    AB=mul(A,B)
    print(name,"det",det(A),"ord A,B,AB",order(A) if det(A) else None,order(B),order(AB) if det(AB) else None,"tr AB",sum(AB[i][i] for i in range(3))%p)
def gen(gs):
    S={I};fr=[I]
    while fr:
        n=[]
        for x in fr:
            for g in gs:
                y=mul(x,g)
                if y not in S:S.add(y);n.append(y)
        fr=n
        if len(S)>10**5:break
    return S
G=gen([A0,B]);print("|<A,B>|",len(G),Counter(order(g) for g in G))
print("exponent of F11^3:A5 =",math.lcm(11,*[order(g) for g in G]))
fix=lambda M:sum(1 for v in itertools.product(range(p),repeat=3) if all(sum(M[i][j]*v[j] for j in range(3))%p==v[i] for i in range(3)))
print("(order, number of fixed vectors), with multiplicity:",dict(Counter((order(g),fix(g)) for g in G)))
