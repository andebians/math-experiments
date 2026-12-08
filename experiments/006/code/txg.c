#include <stdio.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
int N; u64 adj[64];
int best;
// min independent dominating set; dom = dominated mask; sz=current size
void rec(u64 dom,int sz){
  if(sz>=best) return;
  u64 all = (N==64)?~0ULL:((1ULL<<N)-1);
  if(dom==all){best=sz;return;}
  int v=__builtin_ctzll(~dom & all);
  u64 cand = (adj[v]|(1ULL<<v)) & ~dom; // vertices in N[v] not dominated (so independent of chosen)
  while(cand){int u=__builtin_ctzll(cand); cand&=cand-1;
    rec(dom|adj[u]|(1ULL<<u),sz+1);}
}
int idom(int n,u64*a){N=n;memcpy(adj,a,sizeof(u64)*n);best=n+1;rec(0,0);return best;}
int main(){
  char s[512]; long cnt=0,eq=0;
  while(fgets(s,sizeof s,stdin)){
    int n=s[0]-63; u64 a[64]={0}; int k=0,bit=5; 
    int ei=0; int eu[300],ev[300];
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
      if(bit<0){k++;bit=5;}
      int b=((s[1+k]-63)>>bit)&1; bit--;
      if(b){a[i]|=1ULL<<j;a[j]|=1ULL<<i;eu[ei]=i;ev[ei]=j;ei++;}
    }
    int i1=idom(n,a);
    if(ei>64){printf("too many edges\n");continue;}
    u64 L[64]={0};
    for(int x=0;x<ei;x++)for(int y=0;y<ei;y++) if(x!=y && (eu[x]==eu[y]||eu[x]==ev[y]||ev[x]==eu[y]||ev[x]==ev[y])) L[x]|=1ULL<<y;
    int mu=idom(ei,L);
    cnt++;
    if(i1>=mu){eq++;} if(i1>mu){printf("COUNTEREXAMPLE n=%d i=%d mu*=%d %s",n,i1,mu,s);fflush(stdout);}
  }
  fprintf(stderr,"checked %ld equal %ld\n",cnt,eq);
}
