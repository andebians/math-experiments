"""Minimum comparable-difference bases, exhaustive branching. Python 3.10+."""
from functools import lru_cache

def decide(d,limit):
    top=(1<<d)-1
    bit=[1<<i for i in range(top+1)]
    pairs={}
    for j in range(1,top+1):
        a=top^j
        pairs[j]=[]
        while True:
            pairs[j].append(bit[a]|bit[a|j])
            if not a: break
            a=(a-1)&(top^j)
    calls=0
    @lru_cache(maxsize=100000)
    def run(f):
        nonlocal calls
        calls+=1
        left=limit-f.bit_count()
        if left<0: return 0
        choice=None
        for j in sorted(pairs,key=lambda z:-z.bit_count()):
            options=[]
            for p in pairs[j]:
                need=p&~f
                if not need: break
                if need.bit_count()<=left: options.append(need)
            else:
                if not options: return 0
                if choice is None or len(options)<len(choice):
                    choice=options
                    if len(options)==1: break
        if choice is None: return f
        for add in sorted(choice,key=int.bit_count):
            ans=run(f|add)
            if ans: return ans
        return 0
    for r in range(d//2+1):
        f=bit[0]|bit[top]
        for i in range(d):
            f|=bit[(1<<i) if i<r else top^(1<<i)]
        ans=run(f)
        if ans: return calls,[i for i in range(top+1) if bit[i]&ans]
    return calls,None

if __name__=='__main__':
    for d in range(2,7):
        mid=(1<<(d//2))-1
        F={a for a in range(1<<d) if a&mid==a or a&mid==mid}
        assert {b^a for a in F for b in F if a&b==a}==set(range(1<<d))
        other=(F-{mid})|{((1<<d)-1)^mid}
        assert {b^a for a in other for b in other if a&b==a}==set(range(1<<d))
        calls,smaller=decide(d,len(F)-1)
        print(d,len(F),calls,smaller,flush=True)
        assert smaller is None
