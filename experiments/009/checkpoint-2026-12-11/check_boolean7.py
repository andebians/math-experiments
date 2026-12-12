"""Independent bounded search for L(7). Python 3.10+, standard library."""

def solve(d,limit):
    top=(1<<d)-1
    sets=set(range(top+1))
    def representations(j):
        return [(p,p|j) for p in sets if not p&j]
    pairs={j:representations(j) for j in range(1,top+1)}
    order=sorted(pairs,key=lambda j:len(pairs[j]))
    def gains(f,x):
        return {x^y for y in f if (x&y) in (x,y)}
    calls=0
    def visit(f,free,wanted):
        nonlocal calls
        calls+=1
        if not wanted:
            return f
        r=limit-len(f)
        if r<=0: return None
        if r<=6:
            best=sorted((len(gains(f,x)&wanted) for x in free),reverse=True)
            if sum(best[:r])+r*(r-1)//2<len(wanted): return None
        j=next(i for i in order if i in wanted)
        # Overlapping branches are intentional here.
        for p,q in pairs[j]:
            add={p,q}-f
            if add<=free and len(add)<=r:
                ext=f|add
                left=wanted-gains(ext,p)-gains(ext,q)
                result=visit(ext,free-add,left)
                if result is not None: return result
        return None
    # A and B denote singleton-only and co-singleton-only counts.
    # All remaining indices have both members present.
    for a in range(d+1):
        for b in range(a,d-a+1):
            f={0,top}
            free=sets-f
            for i in range(d):
                u=1<<i
                v=top^u
                free-={u,v}
                if not a<=i<a+b: f.add(u)
                if i>=a: f.add(v)
            if len(f)>limit: continue
            wanted=set(order)
            for x in f: wanted-=gains(f,x)
            result=visit(f,free,wanted)
            if result is not None: return calls,result
    return calls,None

if __name__=='__main__':
    for d in range(3,8):
        bound=(1<<(d//2))+(1<<((d+1)//2))-1
        calls,answer=solve(d,bound-1)
        assert answer is None
        _,example=solve(d,bound)
        assert example and len(example)==bound
        assert {y^x for x in example for y in example if x&y==x}==set(range(1<<d))
        print(d,bound,calls,flush=True)
