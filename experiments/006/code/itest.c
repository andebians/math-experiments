// read graph6 lines; for each, decide whether an independent dominating set of size <= K exists.
// prints lines with no such set (i > K) prefixed "HIT", and counts.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; int N; u64 adj[64]; int K; int found; long nodes,lim;
void rec(u64 dom,int sz,u64 chosen){
  if(found) return; nodes++;
  u64 all=(N==64)?~0ULL:((1ULL<<N)-1); if(dom==all){found=1;return;}
  int und=__builtin_popcountll(all&~dom); if(sz+(und+3)/4>K) return;
  // branch on undominated vertex with fewest candidates
  int bv=-1,bc=99; u64 bm=0;
  for(u64 t=all&~dom;t;t&=t-1){int v=__builtin_ctzll(t); u64 c=(adj[v]|(1ULL<<v))&~dom; // candidates: not dominated => independent of chosen
     int pc=__builtin_popcountll(c); if(pc<bc){bc=pc;bv=v;bm=c; if(pc<=1)break;}}
  if(bc==0) return;
  for(u64 c=bm;c;c&=c-1){int u=__builtin_ctzll(c); rec(dom|adj[u]|(1ULL<<u),sz+1,chosen|(1ULL<<u)); if(found)return;}
}
int main(int argc,char**argv){ K=atoi(argv[1]); char s[1024]; long tot=0,hits=0;
  while(fgets(s,sizeof s,stdin)){ int n=s[0]-63; N=n; for(int i=0;i<n;i++)adj[i]=0;
    int k=0,bit=5; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit<0){k++;bit=5;} if(((s[1+k]-63)>>bit)&1){adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;} bit--; }
    found=0; nodes=0; rec(0,0,0); tot++; if(!found){hits++; printf("HIT %s",s); fflush(stdout);} }
  fprintf(stderr,"tested %ld, with i>%d: %ld\n",tot,K,hits); }
