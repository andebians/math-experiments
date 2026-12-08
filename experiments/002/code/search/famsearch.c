// Integer search inside the exact tie families:
//   zeta=(z1,z2,z3) positive integers; off-diagonal m12,m21,m23,m32 from S={1} U primes<=B;
//   m13*m31 = (m23*m32*z1 + m12*m21*z3)/z2 (all divisor pairs);
//   diagonal x=P1/z1, w=P5/z2, z=P9/z3 with P1=m21*m31-m12*m13, P5=m21*m23-m12*m32, P9=m13*m23-m31*m32 (all >0).
// Each such matrix is an exact tie between rows d and columns e. Test optimality.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long i64; typedef unsigned long long u64; typedef unsigned __int128 u128;
#define MAXV 20000000
static int *spf;
static int S[2000], nS;
static int fac(u64 v, u64*pr){ int c=0; while(v>1){ int p=spf[v]; pr[c++]=p; v/=p; } return c; }
static int cmpu(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
static int divisors(u64*pr,int np,u64*out){ int nd=1; out[0]=1; int i=0;
  while(i<np){ int j=i; while(j<np&&pr[j]==pr[i]) j++; int e=j-i; int base=nd; u64 pw=1;
    for(int t=1;t<=e;t++){ pw*=pr[i]; for(int q=0;q<base;q++) out[nd++]=out[q]*pw; } i=j; }
  return nd; }
static int pairPO(u64 x,u64*dx,int nx,u64 y,u64*dy,int ny){
  if(x==y) return 1;
  for(int i=0;i<nx;i++){ u64 u=dx[i];
    int lo=0,hi=ny; while(lo<hi){ int mid=(lo+hi)/2; if(dy[mid]>u) hi=mid; else lo=mid+1; }
    if(lo<ny){ u64 w=dy[lo]; if((u128)w*x<(u128)u*y) return 0; } }
  return 1; }
static u64 DV[3][200000]; static int ND[3];
static int triplePO(u64*t, u64 pr[3][64], int*np){
  for(int i=0;i<3;i++){ qsort(pr[i],np[i],sizeof(u64),cmpu); ND[i]=divisors(pr[i],np[i],DV[i]); qsort(DV[i],ND[i],sizeof(u64),cmpu); }
  for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j && t[i]<t[j]){ if(!pairPO(t[i],DV[i],ND[i],t[j],DV[j],ND[j])) return 0; }
  return 1; }
static u128 GD[4000000];
static int globalcheck(u64*pr,int np,u128 n,u128*Fmin){
  qsort(pr,np,sizeof(u64),cmpu);
  int nd=1; GD[0]=1; int i=0;
  while(i<np){ int j=i; while(j<np&&pr[j]==pr[i]) j++; int e=j-i; int base=nd; u128 pw=1;
    for(int t=1;t<=e;t++){ pw*=pr[i]; for(int q=0;q<base;q++){ if(nd>=4000000) return -1; GD[nd++]=GD[q]*pw; } } i=j; }
  // keep only divisors a with a^2 <= n (b<=sqrt(n/a)<=sqrt(n))
  int m=0; for(int q=0;q<nd;q++){ if(GD[q]*GD[q]<=n) GD[m++]=GD[q]; } nd=m;
  u128 best=~(u128)0; int cnt=0;
  for(int ia=0;ia<nd;ia++){ u128 a=GD[ia]; if(a*a*a>n) continue; u128 r=n/a;
    for(int ib=0;ib<nd;ib++){ u128 b=GD[ib]; if(b<a) continue; if(b*b>r) continue; if(r%b) continue; u128 c=r/b;
      u128 F=a*b+b*c+c*a; if(F<best){best=F;cnt=1;} else if(F==best) cnt++; } }
  *Fmin=best; return cnt; }
static void pr128(u128 v){ char buf[64]; int i=0; if(v==0){printf("0");return;} while(v){buf[i++]='0'+(int)(v%10); v/=10;} while(i--) putchar(buf[i]); }
// quick filter: single-entry moves and entry swaps within the matrix structure
static int quick(const i64 M[3][3], const u64 d[3], int byrow){
  for(int i=0;i<3;i++) for(int l=0;l<3;l++){ if(d[l]>=d[i]) continue; // box i bigger than box l
    for(int j=0;j<3;j++){ i64 m= byrow? M[i][j]:M[j][i]; if(m>1 && (u128)m*d[l]<(u128)d[i]) return 0; // moving m from i to l improves
      for(int j2=0;j2<3;j2++){ i64 m2= byrow? M[l][j2]:M[j2][l]; if(m>m2 && (u128)m*d[l]<(u128)m2*d[i]) return 0; } } }
  return 1; }
int main(int argc,char**argv){
  int B=atoi(argv[1]); int Zmax=atoi(argv[2]); int z1lo=argc>3?atoi(argv[3]):1, z1hi=argc>4?atoi(argv[4]):Zmax; int composite=argc>5?atoi(argv[5]):0;
  spf=malloc(sizeof(int)*(MAXV+1)); memset(spf,0,sizeof(int)*(MAXV+1));
  for(int i=2;i<=MAXV;i++) if(!spf[i]) for(int j=i;j<=MAXV;j+=i) if(!spf[j]) spf[j]=i;
  nS=0; S[nS++]=1; for(int p=2;p<=B;p++) if(composite || spf[p]==p) S[nS++]=p;
  long long ties=0, quickpass=0, popo=0, counter=0;
  u64 prd[3][64], pre[3][64]; int npd[3], npe[3];
  for(int z1=z1lo;z1<=z1hi;z1++) for(int z2=1;z2<=Zmax;z2++) for(int z3=1;z3<=Zmax;z3++){
   for(int i12=0;i12<nS;i12++) for(int i21=0;i21<nS;i21++) for(int i23=0;i23<nS;i23++) for(int i32=0;i32<nS;i32++){
    i64 m12=S[i12],m21=S[i21],m23=S[i23],m32=S[i32];
    i64 P5=m21*m23-m12*m32; if(P5<=0 || P5%z2) continue;
    i64 T=m23*m32*z1+m12*m21*z3; if(T%z2) continue; i64 N=T/z2;
    if(N>MAXV) continue;
    // divisor pairs of N
    u64 pf[64]; int c=fac((u64)N,pf); static u64 dn[100000]; int ndn=divisors(pf,c,dn);
    for(int q=0;q<ndn;q++){ i64 m13=dn[q], m31=N/m13;
      i64 P1=m21*m31-m12*m13; if(P1<=0||P1%z1) continue;
      i64 P9=m13*m23-m31*m32; if(P9<=0||P9%z3) continue;
      i64 x=P1/z1,w=P5/z2,z=P9/z3;
      if(x>MAXV||w>MAXV||z>MAXV) continue;
      u64 d[3]={(u64)x*m12*m13,(u64)m21*w*m23,(u64)m31*m32*z}, e[3]={(u64)x*m21*m31,(u64)m12*w*m32,(u64)m13*m23*z};
      u64 ds[3]={d[0],d[1],d[2]}, es[3]={e[0],e[1],e[2]}; qsort(ds,3,sizeof(u64),cmpu); qsort(es,3,sizeof(u64),cmpu);
      if(ds[0]==es[0]&&ds[1]==es[1]&&ds[2]==es[2]) continue;
      ties++;
      i64 M[3][3]={{x,m12,m13},{m21,w,m23},{m31,m32,z}};
      if(!quick(M,d,1) || !quick(M,e,0)) continue;
      quickpass++;
      u128 Fd=(u128)d[0]*d[1]+(u128)d[0]*d[2]+(u128)d[1]*d[2], Fe=(u128)e[0]*e[1]+(u128)e[0]*e[2]+(u128)e[1]*e[2];
      if(Fd!=Fe){ fprintf(stderr,"BUG: not a tie\n"); exit(1); }
      for(int i=0;i<3;i++){ npd[i]=0; npe[i]=0; }
      for(int i=0;i<3;i++) for(int j=0;j<3;j++){ u64 tmp[64]; int cc=fac((u64)M[i][j],tmp); for(int t=0;t<cc;t++){ prd[i][npd[i]++]=tmp[t]; pre[j][npe[j]++]=tmp[t]; } }
      if(!triplePO(d,prd,npd)) continue; if(!triplePO(e,pre,npe)) continue;
      popo++;
      u64 all[200]; int na=0; for(int i=0;i<3;i++) for(int t=0;t<npd[i];t++) all[na++]=prd[i][t];
      u128 n=(u128)d[0]*d[1]*d[2]; u128 Fmin; int cnt=globalcheck(all,na,n,&Fmin);
      printf("PO-PO tie zeta=(%d,%d,%d): n=",z1,z2,z3); pr128(n); printf(" d=(%llu,%llu,%llu) e=(%llu,%llu,%llu) F=",ds[0],ds[1],ds[2],es[0],es[1],es[2]); pr128(Fd); printf(" Fmin="); pr128(Fmin); printf(" #min=%d M=[[%lld,%lld,%lld],[%lld,%lld,%lld],[%lld,%lld,%lld]]\n",cnt,x,m12,m13,m21,w,m23,m31,m32,z);
      if(Fmin==Fd){ counter++; printf("*** COUNTEREXAMPLE ***\n"); }
      fflush(stdout);
    }
   }
   fprintf(stderr,"zeta=(%d,%d,%d) done: ties=%lld quick=%lld popo=%lld counter=%lld\n",z1,z2,z3,ties,quickpass,popo,counter);
  }
  printf("B=%d Zmax=%d z1 in [%d,%d]: ties=%lld quickpass=%lld PO-PO=%lld counterexamples=%lld\n",B,Zmax,z1lo,z1hi,ties,quickpass,popo,counter);
  return 0;
}
