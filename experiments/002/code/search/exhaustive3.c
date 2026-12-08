// Exhaustive search: for every n in [lo,hi] compute the minimal half-surface ab+bc+ca over all a*b*c=n and ALL
// boxes attaining it; report every n with at least two distinct minimal boxes.
// Exact 64-bit integer arithmetic (requires hi < 2^40). Segmented sieve gives the factorisation of every n.
//   usage: exhaustive3 lo hi          (compile with -DVERBOSE to print 'N n minimalF #minimalBoxes' for every n)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned int u32;
#define SEG (1u<<18)
static u64 rem_[SEG]; static unsigned char cnt[SEG]; static u32 fp[SEG][11]; static unsigned char fe[SEG][11];
static u32 *primes; static int nprimes;
static u64 D[1<<16], T1[1<<16], T2[1<<16];
static u64 isqrt64(u64 m){ u64 r=(u64)sqrt((double)m); while(r*r>m) r--; while((r+1)*(r+1)<=m) r++; return r; }
static u64 icbrt64(u64 m){ u64 r=(u64)cbrt((double)m); while(r*r*r>m) r--; while((r+1)*(r+1)*(r+1)<=m) r++; return r; }
static long long ties=0, examined=0;
static void process(u64 n,int k,const u64*P,const unsigned char*E){
  // sorted divisor list by merging
  int nd=1; D[0]=1;
  for(int i=0;i<k;i++){
    int base=nd; // D[0..base) sorted; block = D*p^t
    memcpy(T1,D,sizeof(u64)*base); int nb=base; // T1 = current block (starts as copy of D)
    for(int t=1;t<=E[i];t++){
      for(int q=0;q<nb;q++) T1[q]*=P[i];
      // merge D[0..nd) and T1[0..nb) into T2
      int a=0,b=0,c=0; while(a<nd&&b<nb){ if(D[a]<T1[b]) T2[c++]=D[a++]; else T2[c++]=T1[b++]; }
      while(a<nd) T2[c++]=D[a++]; while(b<nb) T2[c++]=T1[b++];
      memcpy(D,T2,sizeof(u64)*c); nd=c;
    }
  }
  u64 cb=icbrt64(n);
  int lo=0,hi=nd-1; while(lo<hi){ int mid=(lo+hi+1)/2; if(D[mid]<=cb) lo=mid; else hi=mid-1; }
  u64 best=~(u64)0; u64 T[8][3]; int nt=0; double dn=(double)n;
  for(int i=lo;i>=0;i--){
    u64 x=D[i]; u64 m=n/x;
    if(best!=~(u64)0){ double g=(double)m+2.0*sqrt(dn*(double)x); if(g>(double)best+2.0) break; }
    u64 r=isqrt64(m);
    int a=0,b=nd-1; while(a<b){ int mid=(a+b+1)/2; if(D[mid]<=r) a=mid; else b=mid-1; }
    int j=a; while(m%D[j]) j--;
    u64 y=D[j], z=m/y; u64 F=m+x*(y+z);
    u64 t0=x,t1=y,t2=z; u64 s;
    if(t0>t1){s=t0;t0=t1;t1=s;} if(t1>t2){s=t1;t1=t2;t2=s;} if(t0>t1){s=t0;t0=t1;t1=s;}
    if(F<best){ best=F; T[0][0]=t0;T[0][1]=t1;T[0][2]=t2; nt=1; }
    else if(F==best){ int dup=0; for(int q=0;q<nt;q++) if(T[q][0]==t0&&T[q][1]==t1&&T[q][2]==t2) dup=1; if(!dup&&nt<8){ T[nt][0]=t0;T[nt][1]=t1;T[nt][2]=t2; nt++; } }
  }
#ifdef VERBOSE
  printf("N %llu %llu %d\n",n,best,nt);
#endif
  if(nt>=2){ ties++; printf("TIE n=%llu =",n); for(int i=0;i<k;i++) printf(" %llu^%d",P[i],E[i]); printf(" F=%llu #min=%d:",best,nt);
    for(int q=0;q<nt;q++) printf(" (%llu,%llu,%llu)",T[q][0],T[q][1],T[q][2]); printf("\n"); fflush(stdout); }
}
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  u32 lim=(u32)isqrt64(hi)+1;
  char*sv=calloc(lim+1,1); primes=malloc(sizeof(u32)*(lim/2+10)); nprimes=0;
  for(u32 i=2;i<=lim;i++){ if(!sv[i]){ primes[nprimes++]=i; for(u64 j=(u64)i*i;j<=lim;j+=i) sv[j]=1; } }
  for(u64 L=lo;L<=hi;L+=SEG){
    u64 len=hi-L+1; if(len>SEG) len=SEG;
    for(u64 q=0;q<len;q++){ rem_[q]=L+q; cnt[q]=0; }
    for(int pi=0;pi<nprimes;pi++){ u64 p=primes[pi]; if(p*p>L+len-1) break;
      u64 st=(L+p-1)/p*p;
      for(u64 v=st;v<L+len;v+=p){ u64 q=v-L; int e=0; while(rem_[q]%p==0){ rem_[q]/=p; e++; } fp[q][cnt[q]]=(u32)p; fe[q][cnt[q]]=(unsigned char)e; cnt[q]++; }
    }
    for(u64 q=0;q<len;q++){
      u64 n=L+q; if(n<2) continue;
      u64 P[12]; unsigned char E[12]; int k=cnt[q];
      for(int i=0;i<k;i++){ P[i]=fp[q][i]; E[i]=fe[q][i]; }
      if(rem_[q]>1){ P[k]=rem_[q]; E[k]=1; k++; }
      examined++;
      if(k<1) continue;
      process(n,k,P,E);
    }
  }
  fprintf(stderr,"range [%llu,%llu]: examined=%lld ties=%lld\n",lo,hi,examined,ties);
  return 0;
}
