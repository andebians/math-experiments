// Find integer points (s,u) on a line of matrices L_ij = M_ij*s + B_ij*u (tlo*s < u < thi*s) where all nine forms are prime.
// usage: primepts Smax tlo thi m11 m12 ... m33 b11 ... b33
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef long long i64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){ return (u128)a*b%m; }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static int isprime(u64 n){
  if(n<2) return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int r=0; while(!(d&1)){d>>=1;r++;}
  for(int i=0;i<12;i++){ u64 a=sp[i]; u64 x=powmod(a,d,n); if(x==1||x==n-1) continue; int comp=1;
    for(int j=1;j<r;j++){ x=mulmod(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
  return 1;
}
static i64 invmod(i64 a,i64 p){ a%=p; if(a<0)a+=p; i64 r=1,e=p-2,b=a; while(e){ if(e&1) r=r*b%p; b=b*b%p; e>>=1;} return r; }
int main(int argc,char**argv){
  i64 Smax=atoll(argv[1]); double tlo=atof(argv[2]),thi=atof(argv[3]);
  i64 M[9],B[9]; for(int i=0;i<9;i++){ M[i]=atoll(argv[4+i]); B[i]=atoll(argv[13+i]); }
  // small primes
  int np=0; static int pr[2000]; for(int p=2;np<300;p++){ int ok=1; for(int q=2;q*q<=p;q++) if(p%q==0){ok=0;break;} if(ok) pr[np++]=p; }
  long long hits=0;
  for(i64 s=1;s<=Smax;s++){
    i64 ulo=(i64)ceil(tlo*s+1e-9), uhi=(i64)floor(thi*s-1e-9); if(uhi<ulo) continue;
    i64 len=uhi-ulo+1; char*bad=calloc(len,1);
    for(int k=0;k<np;k++){ i64 p=pr[k];
      for(int f=0;f<9;f++){
        i64 b=((B[f]%p)+p)%p, m=((M[f]%p)*(s%p))%p;
        if(b==0){ if(m==0){ // form divisible by p for all u (unless value equals p): mark all
              memset(bad,1,len); } continue; }
        i64 u0=((p-m)%p)*invmod(b,p)%p;   // u = -m/b mod p
        i64 st=((u0-ulo)%p+p)%p;
        for(i64 x=st;x<len;x+=p){ // allow value == p itself
          i64 u=ulo+x; i64 v=M[f]*s+B[f]*u; if(v!=p) bad[x]=1; }
      }
    }
    for(i64 x=0;x<len;x++){ if(bad[x]) continue; i64 u=ulo+x; int ok=1; i64 v[9];
      for(int f=0;f<9&&ok;f++){ v[f]=M[f]*s+B[f]*u; if(v[f]<2||!isprime((u64)v[f])) ok=0; }
      if(!ok) continue;
      // distinctness
      for(int a=0;a<9&&ok;a++) for(int b=a+1;b<9;b++) if(v[a]==v[b]) ok=0;
      if(!ok) continue;
      hits++; printf("s=%lld u=%lld P=[[%lld,%lld,%lld],[%lld,%lld,%lld],[%lld,%lld,%lld]]\n",s,u,v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8]); fflush(stdout);
    }
    free(bad);
  }
  fprintf(stderr,"Smax=%lld hits=%lld\n",Smax,hits);
  return 0;
}
