// Structured generator of exact k=3 ties via transport matrices.
// M = [[x,m12,m13],[m21,w,m23],[m31,m32,z]], rows d_i, cols e_j.
// With P1=m21*m31-m12*m13, P5=m21*m23-m12*m32, P9=m13*m23-m31*m32 the tie equation is
//    m23*m32*(P1/x) + m12*m21*(P9/z) = m13*m31*(P5/w).
// Enumerate off-diagonal entries from S={1} U primes<=B, zeta1|P1, zeta3|P9, zeta2 from the linear relation, zeta2|P5.
// For each tie: test pairwise optimality (PO) of both triples; for PO-PO ties run the full global check.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long i64; typedef unsigned long long u64; typedef unsigned __int128 u128;
#define MAXV 4000000
static int *spf;
static int S[400], nS;
static int fac(u64 v, u64*pr){ // factor v (<=MAXV) into primes with multiplicity
  int c=0; while(v>1){ int p=spf[v]; pr[c++]=p; v/=p; } return c; }
static int divisors(u64*pr,int np,u64*out){ // all divisors from prime multiset (sorted primes), dedup
  int nd=1; out[0]=1; int i=0;
  while(i<np){ int j=i; while(j<np&&pr[j]==pr[i]) j++; int e=j-i; int base=nd; u64 pw=1;
    for(int t=1;t<=e;t++){ pw*=pr[i]; for(int q=0;q<base;q++) out[nd++]=out[q]*pw; } i=j; }
  return nd; }
static int cmpu(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
// PO test for pair x<y given divisor lists (sorted)
static int pairPO(u64 x,u64*dx,int nx,u64 y,u64*dy,int ny){
  if(x==y) return 1;
  // exists u|x, w|y with u<w and w*x<u*y ?
  for(int i=0;i<nx;i++){ u64 u=dx[i];
    int lo=0,hi=ny; while(lo<hi){ int mid=(lo+hi)/2; if(dy[mid]>u) hi=mid; else lo=mid+1; }
    if(lo<ny){ u64 w=dy[lo]; if((u128)w*x<(u128)u*y) return 0; } }
  return 1; }
static u64 DV[3][70000]; static int ND[3];
static int triplePO(u64*t, u64 pr[3][64], int*np){
  for(int i=0;i<3;i++){ qsort(pr[i],np[i],sizeof(u64),cmpu); ND[i]=divisors(pr[i],np[i],DV[i]); qsort(DV[i],ND[i],sizeof(u64),cmpu); }
  for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j && t[i]<t[j]){ if(!pairPO(t[i],DV[i],ND[i],t[j],DV[j],ND[j])) return 0; }
  return 1; }
// full global check: count triples achieving minimal F; returns count of minimal triples, sets *Fmin
static u64 ALLD[2000000];
static int globalcheck(u64*pr,int np,u128 n,u128*Fmin){
  qsort(pr,np,sizeof(u64),cmpu);
  // divisors might overflow u64 if n huge; here n < 2^126 but each side < 2^63 assumed; we only need divisors a<=n^(1/3) and b<=sqrt(n/a)
  // generate all divisors as u128 would be heavy; assume n<2^120 and store as long double approximations? keep exact via u128 arrays
  static u128 D[2000000]; int nd=1; D[0]=1; int i=0;
  while(i<np){ int j=i; while(j<np&&pr[j]==pr[i]) j++; int e=j-i; int base=nd; u128 pw=1;
    for(int t=1;t<=e;t++){ pw*=pr[i]; for(int q=0;q<base;q++){ if(nd>=2000000) return -1; D[nd++]=D[q]*pw; } } i=j; }
  u128 best=~(u128)0; int cnt=0;
  for(int ia=0;ia<nd;ia++){ u128 a=D[ia]; if(a*a*a>n) continue; u128 r=n/a;
    for(int ib=0;ib<nd;ib++){ u128 b=D[ib]; if(b<a) continue; if(b*b>r) continue; if(r%b) continue; u128 c=r/b;
      u128 F=a*b+b*c+c*a; if(F<best){best=F;cnt=1;} else if(F==best) cnt++; } }
  *Fmin=best; return cnt; }
static void pr128(u128 v){ char buf[64]; int i=0; if(v==0){printf("0");return;} while(v){buf[i++]='0'+(int)(v%10); v/=10;} while(i--) putchar(buf[i]); }
int main(int argc,char**argv){
  int B=atoi(argv[1]); int verbose=argc>2?atoi(argv[2]):0;
  spf=malloc(sizeof(int)*(MAXV+1)); for(int i=0;i<=MAXV;i++) spf[i]=0;
  for(int i=2;i<=MAXV;i++) if(!spf[i]) for(int j=i;j<=MAXV;j+=i) if(!spf[j]) spf[j]=i;
  nS=0; S[nS++]=1; for(int p=2;p<=B;p++) if(spf[p]==p) S[nS++]=p;
  long long ties=0, popo=0, poone=0, counter=0, trivial=0;
  u64 prd[3][64], pre[3][64]; int npd[3], npe[3];
  for(int i12=0;i12<nS;i12++) for(int i13=0;i13<nS;i13++) for(int i21=0;i21<nS;i21++)
  for(int i23=0;i23<nS;i23++) for(int i31=0;i31<nS;i31++) for(int i32=0;i32<nS;i32++){
    i64 m12=S[i12],m13=S[i13],m21=S[i21],m23=S[i23],m31=S[i31],m32=S[i32];
    i64 P1=m21*m31-m12*m13, P5=m21*m23-m12*m32, P9=m13*m23-m31*m32;
    if(P1==0||P5==0||P9==0) continue;
    i64 s1=m23*m32, s2=m13*m31, s3=m12*m21;
    i64 a1=P1<0?-P1:P1, a5=P5<0?-P5:P5, a9=P9<0?-P9:P9; int g1=P1<0?-1:1, g5=P5<0?-1:1, g9=P9<0?-1:1;
    // divisors of a1 and a9 by trial (small numbers)
    static i64 D1[2000],D9[2000]; int n1=0,n9=0;
    for(i64 t=1;t*t<=a1;t++) if(a1%t==0){ D1[n1++]=t; if(t*t!=a1) D1[n1++]=a1/t; }
    for(i64 t=1;t*t<=a9;t++) if(a9%t==0){ D9[n9++]=t; if(t*t!=a9) D9[n9++]=a9/t; }
    for(int u=0;u<n1;u++) for(int v=0;v<n9;v++){
      i64 z1=g1*D1[u], z3=g9*D9[v]; i64 T=s1*z1+s3*z3; if(T==0) continue; if(T%s2) continue; i64 z2=T/s2;
      if((z2<0?-1:1)!=g5) continue; i64 az2=z2<0?-z2:z2; if(a5%az2) continue;
      i64 x=a1/D1[u], w=a5/az2, z=a9/D9[v];
      u64 d[3]={(u64)x*m12*m13,(u64)m21*w*m23,(u64)m31*m32*z}, e[3]={(u64)x*m21*m31,(u64)m12*w*m32,(u64)m13*m23*z};
      u128 Fd=(u128)d[0]*d[1]+(u128)d[0]*d[2]+(u128)d[1]*d[2], Fe=(u128)e[0]*e[1]+(u128)e[0]*e[2]+(u128)e[1]*e[2];
      if(Fd!=Fe){ fprintf(stderr,"BUG: not a tie\n"); exit(1); }
      u64 ds[3]={d[0],d[1],d[2]}, es[3]={e[0],e[1],e[2]}; qsort(ds,3,sizeof(u64),cmpu); qsort(es,3,sizeof(u64),cmpu);
      if(ds[0]==es[0]&&ds[1]==es[1]&&ds[2]==es[2]){ trivial++; continue; }
      ties++;
      // factor each side
      i64 ent[3][3]={{x,m12,m13},{m21,w,m23},{m31,m32,z}};
      for(int i=0;i<3;i++){ npd[i]=0; npe[i]=0; }
      for(int i=0;i<3;i++) for(int j=0;j<3;j++){ u64 tmp[64]; int c=fac((u64)ent[i][j],tmp); for(int q=0;q<c;q++){ prd[i][npd[i]++]=tmp[q]; pre[j][npe[j]++]=tmp[q]; } }
      int pd=triplePO(d,prd,npd); if(!pd && !verbose) continue;
      int pe=triplePO(e,pre,npe);
      if(pd&&pe){ popo++;
        u64 all[200]; int na=0; for(int i=0;i<3;i++) for(int q=0;q<npd[i];q++) all[na++]=prd[i][q];
        u128 n=(u128)d[0]*d[1]*d[2]; u128 Fmin; int cnt=globalcheck(all,na,n,&Fmin);
        printf("PO-PO tie: n="); pr128(n); printf(" d=(%llu,%llu,%llu) e=(%llu,%llu,%llu) F=",ds[0],ds[1],ds[2],es[0],es[1],es[2]); pr128(Fd); printf(" Fmin="); pr128(Fmin); printf(" #minimisers=%d M=[[%lld,%lld,%lld],[%lld,%lld,%lld],[%lld,%lld,%lld]]\n",cnt,x,m12,m13,m21,w,m23,m31,m32,z);
        if(Fmin==Fd){ counter++; printf("*** COUNTEREXAMPLE ***\n"); }
        fflush(stdout);
      } else if(pd||pe) poone++;
    }
  }
  printf("B=%d |S|=%d ties=%lld (trivial skipped %lld) one-PO=%lld PO-PO=%lld counterexamples=%lld\n",B,nS,ties,trivial,poone,popo,counter);
  return 0;
}
