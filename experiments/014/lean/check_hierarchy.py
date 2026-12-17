"""Verify the strict inclusion on the left, using all 55 exponent residues."""
from itertools import product

G = list(product(range(11),range(11),range(5)))
def mul(x,y,k):
    a,b,t=x
    c,d,u=y
    return ((a+pow(3,t,11)*c)%11,(b+pow(3,k*t,11)*d)%11,(t+u)%5)

def witness(x):
    a,b,t=x
    return (a,b*(1+pow(3,t,11))%11,t) if t else x

assert set(map(witness,G))==set(G)
for x in G:
    u=v=(0,0,0)
    for _ in range(55):
        assert witness(u)==v
        u,v=mul(u,x,1),mul(v,witness(x),2)
    assert u==v==(0,0,0)

def invariant(k):
    reps=[(1,b) for b in range(11)]+[(0,1)]
    return sum((a*pow(3,k,11)*b-b*3*a)%11==0 for a,b in reps)
assert (invariant(1),invariant(2))==(12,2)
print('Order 605: 605 x 55 powers, normal lines 12 vs 2')
