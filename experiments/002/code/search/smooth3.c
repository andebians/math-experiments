// Exhaustive search over volumes n supported on a given set of primes (every exponent >= 1), n < 2^maxbits:
// find all n with at least two distinct 3-boxes of minimal half-surface ab+bc+ca.
// Method: the minimum over boxes equals min over divisors x <= n^(1/3) of n/x + x*(y+z), where (y,z) is the
// most balanced factorisation of n/x (the 2-dimensional optimum is unique). Exact 128-bit arithmetic.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef unsigned long long u64;
#define MAXP 8
#define MAXD 400000
static int r; static u64 pr[MAXP]; static int ex[MAXP]; static double maxlog; static int minOmegaBits=0;
typedef struct { u128 v; u64 e; } dv;   // value and packed exponents (8 bits per prime)
static dv D[MAXD]; static int nd;
static int cmpdv(const void*a,const void*b){ u128 x=((const dv*)a)->v,y=((const dv*)b)->v; return x<y?-1:x>y; }
static void pr128(u128 v){ char buf[64]; int i=0; if(v==0){printf("0");return;} while(v){buf[i++]='0'+(int)(v%10); v/=10;} while(i--) putchar(buf[i]); }
static long long ncount=0, found=0;
static inline int divides(u64 ey,u64 em){ // componentwise <= on 8-bit fields (fields < 128)
  return (((em|0x8080808080808080ULL)-ey)&0x8080808080808080ULL)==0x8080808080808080ULL; }
static void process(void){
  // build divisors
  nd=1; D[0].v=1; D[0].e=0; u128 n=1; u64 en=0;
  for(int i=0;i<r;i++){ int base=nd; u128 pw=1; for(int t=1;t<=ex[i];t++){ pw*=pr[i]; for(int q=0;q<base;q++){ D[nd].v=D[q].v*pw; D[nd].e=D[q].e+((u64)t<<(8*i)); nd++; } } n*=pw; en|=((u64)ex[i]<<(8*i)); }
  qsort(D,nd,sizeof(dv),cmpdv);
  ncount++;
  // largest index with D^3<=n
  int lo=0,hi=nd-1; while(lo<hi){ int mid=(lo+hi+1)/2; u128 x=D[mid].v; if(x<=(n/x)/x) lo=mid; else hi=mid-1; }
  int icb=lo;
  u128 best=~(u128)0; u128 T[8][3]; int nt=0;
  double dn=(double)n;
  for(int i=icb;i>=0;i--){
    u128 x=D[i].v; u128 m=n/x; u64 em=en-D[i].e;
    if(best!=~(u128)0){ double g=(double)m+2.0*sqrt(dn*(double)x); if(g>(double)best*(1.0+1e-9)+2.0) break; }
    // largest divisor y of m with y^2<=m
    int a=0,b=nd-1; while(a<b){ int mid=(a+b+1)/2; u128 y=D[mid].v; if(y<=m/y) a=mid; else b=mid-1; }
    int j=a; while(j>=0 && !divides(D[j].e,em)) j--;
    u128 y=D[j].v, z=m/y; u128 F=m+x*(y+z);
    u128 t[3]={x,y,z}; // sort
    if(t[0]>t[1]){u128 s=t[0];t[0]=t[1];t[1]=s;} if(t[1]>t[2]){u128 s=t[1];t[1]=t[2];t[2]=s;} if(t[0]>t[1]){u128 s=t[0];t[0]=t[1];t[1]=s;}
    if(F<best){ best=F; nt=0; T[0][0]=t[0];T[0][1]=t[1];T[0][2]=t[2]; nt=1; }
    else if(F==best){ int dup=0; for(int q=0;q<nt;q++) if(T[q][0]==t[0]&&T[q][1]==t[1]&&T[q][2]==t[2]) dup=1; if(!dup && nt<8){ T[nt][0]=t[0];T[nt][1]=t[1];T[nt][2]=t[2]; nt++; } }
  }
  if(nt>=2){ found++; printf("TIE n="); pr128(n); printf(" ="); for(int i=0;i<r;i++) printf(" %llu^%d",pr[i],ex[i]); printf(" F="); pr128(best); printf(" #min=%d:",nt);
    for(int q=0;q<nt;q++){ printf(" ("); pr128(T[q][0]); printf(","); pr128(T[q][1]); printf(","); pr128(T[q][2]); printf(")"); } printf("\n"); fflush(stdout); }
}
static void rec(int i,double lg,long long tau){
  if(i==r){ if(lg>=minOmegaBits*log(2.0)) process(); return; }
  double lp=log((double)pr[i]);
  for(int e=1;;e++){ double l2=lg+e*lp; if(l2>maxlog) break; if(tau*(e+1)>=MAXD) break; if(e>120) break; ex[i]=e; rec(i+1,l2,tau*(e+1)); }
}
int main(int argc,char**argv){
  int maxbits=atoi(argv[1]); minOmegaBits=atoi(argv[2]); r=argc-3; for(int i=0;i<r;i++) pr[i]=strtoull(argv[3+i],0,10);
  maxlog=maxbits*log(2.0);
  rec(0,0.0,1);
  fprintf(stderr,"primes:"); for(int i=0;i<r;i++) fprintf(stderr," %llu",pr[i]); fprintf(stderr," maxbits=%d: %lld volumes examined, %lld with >=2 minimal boxes\n",maxbits,ncount,found);
  return 0;
}
