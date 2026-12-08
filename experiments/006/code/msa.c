// SA over cubic graphs: matching M = {(2j,2j+1)}, j<m; clause vertices 2m..n-1 (independent, nbrs in literals);
// q extra literal-literal edges. Maximize i(G) (counterexample iff i>=m+1); secondary: minimise #min-IDS.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64;
int n,m,q,N; u64 adj[64];
int best; long cntsol; long cap;
void rec(u64 dom,u64 forb,int sz,u64 chosen){
  if(sz>best) return;
  u64 all=(1ULL<<N)-1;
  if(dom==all){ if(sz<best){best=sz;cntsol=1;} else if(cntsol<cap) cntsol++; return;}
  int und=__builtin_popcountll(all&~dom); if(sz+(und+3)/4>best) return;
  int v=__builtin_ctzll(~dom&all);
  u64 c=(adj[v]|(1ULL<<v))&~dom&~forb; u64 f=forb;
  while(c){int u=__builtin_ctzll(c);c&=c-1;
    rec(dom|adj[u]|(1ULL<<u),f,sz+1,chosen|(1ULL<<u)); f|=1ULL<<u; if(best<sz+1) {} }
}
// returns i and count of min IDS (capped)
int ids(long *cnt){best=N+1;cntsol=0;cap=1000000;rec(0,0,0,0);*cnt=cntsol;return best;}
// edge list of non-M edges
int E[200][2]; int ne;
int isLit(int v){return v<2*m;}
void build(){for(int i=0;i<N;i++)adj[i]=0; for(int j=0;j<m;j++){adj[2*j]|=1ULL<<(2*j+1);adj[2*j+1]|=1ULL<<(2*j);}
  for(int e=0;e<ne;e++){adj[E[e][0]]|=1ULL<<E[e][1];adj[E[e][1]]|=1ULL<<E[e][0];}}
int valid(){ // simple, no clause-clause edge, no loops
  for(int i=0;i<N;i++)adj[i]=0; for(int j=0;j<m;j++){adj[2*j]|=1ULL<<(2*j+1);adj[2*j+1]|=1ULL<<(2*j);}
  for(int e=0;e<ne;e++){int a=E[e][0],b=E[e][1]; if(a==b) return 0; if(!isLit(a)&&!isLit(b)) return 0;
    if(adj[a]>>b&1) return 0; adj[a]|=1ULL<<b; adj[b]|=1ULL<<a;}
  return 1;}
int connected(){u64 seen=1,fr=1;while(fr){u64 nf=0;for(u64 t=fr;t;t&=t-1)nf|=adj[__builtin_ctzll(t)];nf&=~seen;seen|=nf;fr=nf;}return seen==((1ULL<<N)-1);}
void randinit(){
  for(;;){ int st[200],ns=0;
    for(int v=0;v<2*m;v++){st[ns++]=v;st[ns++]=v;}
    // clause stubs paired with literal stubs; q extra literal-literal edges
    int nc=n-2*m; for(int i=ns-1;i>0;i--){int j=rand()%(i+1);int t=st[i];st[i]=st[j];st[j]=t;}
    ne=0; int p=0;
    for(int c=0;c<nc;c++)for(int k=0;k<3;k++){E[ne][0]=2*m+c;E[ne][1]=st[p++];ne++;}
    for(int k=0;k<q;k++){E[ne][0]=st[p++];E[ne][1]=st[p++];ne++;}
    if(valid()&&connected()) return; }
}
void dumpg6(FILE*f){ // graph6
  char s[512]; int k=0,bit=5; s[0]=63+N; int pos=1; int val=0;
  for(int j=1;j<N;j++)for(int i=0;i<j;i++){ if(adj[i]>>j&1) val|=1<<bit; bit--; if(bit<0){s[pos++]=63+val;val=0;bit=5;} }
  if(bit!=5) s[pos++]=63+val; s[pos]=0; fprintf(f,"%s\n",s);}
int main(int argc,char**argv){
  n=atoi(argv[1]); m=atoi(argv[2]); int seed=atoi(argv[3]); double T=atof(argv[4]); N=n;
  q=(10*m-3*n); if(q<0||q%2){printf("bad n,m\n");return 1;} q/=2;
  srand(seed); randinit(); build(); long c; int iv=ids(&c);
  double cur=iv*20.0-log((double)c); double bestsc=cur; int besti=iv;
  time_t t0=time(0); long it=0; double temp=1.0;
  printf("n=%d m=%d q=%d start i=%d cnt=%ld\n",n,m,q,iv,c); fflush(stdout);
  int saveE[200][2];
  while(difftime(time(0),t0)<T){ it++;
    for(int e=0;e<ne;e++){saveE[e][0]=E[e][0];saveE[e][1]=E[e][1];}
    int a=rand()%ne,b=rand()%ne; if(a==b) continue;
    if(rand()&1){int t=E[a][1];E[a][1]=E[b][1];E[b][1]=t;} else {int t=E[a][1];E[a][1]=E[b][0];E[b][0]=t;}
    if(!valid()||!connected()){for(int e=0;e<ne;e++){E[e][0]=saveE[e][0];E[e][1]=saveE[e][1];} continue;}
    iv=ids(&c); double sc=iv*20.0-log((double)c);
    if(iv>=m+1){ printf("COUNTEREXAMPLE n=%d m=%d i=%d it=%ld\n",n,m,iv,it); dumpg6(stdout); fflush(stdout); return 0;}
    if(sc>=cur || exp((sc-cur)/temp) > (double)rand()/RAND_MAX){cur=sc; if(sc>bestsc){bestsc=sc;besti=iv;}}
    else for(int e=0;e<ne;e++){E[e][0]=saveE[e][0];E[e][1]=saveE[e][1];}
    temp=1.0*pow(0.99999,(double)it); if(temp<0.05)temp=0.05;
    if(it%20000==0){printf(" it=%ld cur=%.2f best i=%d\n",it,cur,besti);fflush(stdout);}
  }
  printf("done it=%ld best i=%d (need %d)\n",it,besti,m+1);
}
