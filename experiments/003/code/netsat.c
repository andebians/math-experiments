// Read graph6; print graphs that are net-free and net-saturated.
// net = triangle abc + three distinct pendant vertices x~a, y~b, z~c (x,y,z outside triangle).
#include <stdio.h>
#include <stdint.h>
typedef uint32_t u32; int n; u32 adj[32];
static int hasnet(void){
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(adj[a]>>b&1) for(int c=b+1;c<n;c++) if((adj[a]>>c&1)&&(adj[b]>>c&1)){
    u32 T=(1u<<a)|(1u<<b)|(1u<<c);
    u32 A=adj[a]&~T,B=adj[b]&~T,C=adj[c]&~T;
    for(u32 x=A;x;x&=x-1){int xi=__builtin_ctz(x); for(u32 y=B&~(1u<<xi);y;y&=y-1){int yi=__builtin_ctz(y); if(C&~(1u<<xi)&~(1u<<yi)) return 1;}}
  }
  return 0;}
int main(){ char s[256]; long tot=0,hit=0;
  while(fgets(s,sizeof s,stdin)){ n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0;
    int k=0,bit=5; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit<0){k++;bit=5;} if(((s[1+k]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} bit--; }
    tot++; if(hasnet()) continue; int sat=1;
    for(int i=0;i<n&&sat;i++)for(int j=i+1;j<n;j++) if(!(adj[i]>>j&1)){ adj[i]|=1u<<j;adj[j]|=1u<<i; int h=hasnet(); adj[i]&=~(1u<<j);adj[j]&=~(1u<<i); if(!h){sat=0;break;} }
    if(sat){hit++; printf("%s",s);} }
  fprintf(stderr,"tested %ld net-saturated %ld\n",tot,hit); }
