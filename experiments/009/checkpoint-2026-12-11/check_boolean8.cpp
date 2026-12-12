// Exhaustive search for comparable-difference families. C++17 with libstdc++.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

#include <bitset>
using Bits=std::bitset<256>;
static Bits bit(int i) { return Bits(1)<<i; }
static int size_of(const Bits& x) { return x.count(); }
static int first(const Bits& x) { return x._Find_first(); }
static Bits full(int top) { return ~Bits(0)>>(255-top); }
struct Search {
    int d, top, limit;
    std::vector<int> order;
    std::array<Bits,256> comp{};
    std::array<std::vector<Bits>,256> pairs;
    uint64_t nodes=0;
    explicit Search(int dimension,int bound):d(dimension),top((1<<d)-1),limit(bound) {
        for (int i=0;i<=top;i++) for (int j=0;j<=top;j++)
            if ((i&j)==i || (i&j)==j) comp[i]|=bit(j);
        for (int k=d;k>=1;k--) for (int j=1;j<=top;j++)
            if (__builtin_popcount(unsigned(j))==k) {
                order.push_back(j);
                for (int i=0;i<=top;i++) if (!(i&j))
                    pairs[j].push_back(bit(i)|bit(i|j));
            }
    }
    Bits cover(Bits F,int i) const {
        Bits ans=0;
        for (Bits x=F&comp[i];x.any();x.reset(first(x))) ans|=bit(i^first(x));
        return ans;
    }
    bool dfs(Bits F,Bits ban,Bits missing) {
        ++nodes;
        int slots=limit-size_of(F);
        if (slots<0) return false;
        if (missing.none()) {
            std::cout<<"Witness:";
            for (Bits x=F;x.any();x.reset(first(x))) std::cout<<" "<<first(x);
            std::cout<<"\n";
            return true;
        }
        if (slots==0) return false;
        // The last vertices give at most their best individual gains plus
        // one new difference for each pair of new vertices.
        if (slots<=11) {
            int budget=size_of(missing)-slots*(slots-1)/2;
            int histogram[257]={};
            for (Bits x=full(top)&~(F|ban);x.any();x.reset(first(x)))
                ++histogram[size_of(cover(F,first(x))&missing)];
            int r=slots;
            for (int i=size_of(F);i>0 && r && budget>0;--i) {
                int take=std::min(r,histogram[i]);
                budget-=i*take;
                r-=take;
            }
            if (budget>0) return false;
        }
        int best=0, length=257;
        for (int j:order) if (missing[j]) {
            int alternatives=0;
            for (const Bits& e:pairs[j]) {
                if ((e&ban).none() && (slots>=2 || (e&F).any())) ++alternatives;
                if (alternatives>=length) break;
            }
            if (!alternatives) return false;
            if (alternatives<length) { best=j; length=alternatives; }
            if (length==1) break;
        }
        for (const Bits& e:pairs[best]) {
            if ((e&ban).any()) continue;
            Bits add=e&~F;
            if (size_of(add)>slots) continue;
            Bits G=F, rest=missing;
            for (Bits z=add;z.any();z.reset(first(z))) {
                int i=first(z);
                rest&=~cover(G,i);
                G|=bit(i);
            }
            if (dfs(G,ban,rest)) return true;
            // Earlier branches with one missing endpoint are exhausted.
            if (size_of(add)==1) ban|=add;
        }
        return false;
    }
    bool solve() {
        // Every i requires {i} or its complement. Partition by which of
        // these occur, up to permutations and global complementation.
        for (int c=0;c<=d;c++) for (int a=0;2*a+c<=d;a++) {
            int b=d-a-c;
            Bits f=bit(0)|bit(top),ban=0;
            for (int i=0;i<d;++i) {
                int t=1<<i;
                if (i<a || i>=a+b) f|=bit(t); else ban|=bit(t);
                if (i>=a) f|=bit(top^t); else ban|=bit(top^t);
            }
            Bits missing=full(top)&~bit(0);
            for (Bits z=f;z.any();z.reset(first(z))) missing&=~cover(f,first(z));
            if (dfs(f,ban,missing)) return true;
        }
        return false;
    }
};
int main() {
    for (int d=3;d<=8;d++) {
        int m=(1<<(d/2))+(1<<((d+1)/2))-1;
        // Explicit construction from the two halves, checked as an upper bound.
        Search lower(d,m-1);
        int mid=(1<<(d/2))-1;
        Bits witness, covered;
        for (int i=0;i<=lower.top;++i) if ((i&mid)==i || (i&mid)==mid)
            witness.set(i);
        for (int i=0;i<=lower.top;++i) if (witness[i]) covered|=lower.cover(witness,i);
        if (size_of(witness)!=m || covered!=full(lower.top)) return 2;
        if (lower.solve()) return 1;
        std::cout<<"D="<<d<<" excluded through "<<m-1<<", nodes="<<lower.nodes<<std::endl;
    }
}
