// Real relaxation restricted to the exact tie families with integer zeta=(z1,z2,z3):
//   off-diagonal: m12,m13,m21,m23,m31,m32 with m23*m32*z1 + m12*m21*z3 = m13*m31*z2
//   diagonal: x=P1/z1, w=P5/z2, z=P9/z3,  P1=m21*m31-m12*m13, P5=m21*m23-m12*m32, P9=m13*m23-m31*m32
// Parameters: m12,m21,m23,m32, rho=m31/m13.  Maximise margin over all 3^9 assignments, with repulsion z_ij>=1.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static double rnd(){ return (rand()+0.5)/(RAND_MAX+1.0); }
static int cmpd(const void*a,const void*b){ double x=*(double*)a,y=*(double*)b; return x<y?-1:x>y; }
static double Z1,Z2,Z3;
static int build(const double p[5], double m[9]){
  double m12=p[0],m21=p[1],m23=p[2],m32=p[3],rho=p[4];
  double prod=(m23*m32*Z1+m12*m21*Z3)/Z2; if(prod<=1) return 0;
  double m13=sqrt(prod/rho), m31=sqrt(prod*rho); if(m13<1||m31<1) return 0;
  double P1=m21*m31-m12*m13, P5=m21*m23-m12*m32, P9=m13*m23-m31*m32;
  double x=P1/Z1,w=P5/Z2,z=P9/Z3; if(x<1||w<1||z<1) return 0;
  m[0]=x;m[1]=m12;m[2]=m13;m[3]=m21;m[4]=w;m[5]=m23;m[6]=m31;m[7]=m32;m[8]=z; return 1; }
// margin with early abort below thr; returns -1e9 if infeasible
static double eval(const double p[5], double thr, double*zminout){
  double m[9]; if(!build(p,m)) return -1e9;
  double d[3]={m[0]*m[1]*m[2],m[3]*m[4]*m[5],m[6]*m[7]*m[8]}, e[3]={m[0]*m[3]*m[6],m[1]*m[4]*m[7],m[2]*m[5]*m[8]};
  double F0=1/d[0]+1/d[1]+1/d[2], F1=1/e[0]+1/e[1]+1/e[2]; if(fabs(F0/F1-1)>1e-9) return -1e9;
  double zm=1e18; for(int i=0;i<3;i++) for(int j=0;j<3;j++){ double zz=fabs(d[i]-e[j])/(m[3*i+j]*m[3*i+j]); if(zz<zm) zm=zz; }
  if(zminout) *zminout=zm; if(zm<1.0) return -2.0+zm; // penalised
  double ds[3]={d[0],d[1],d[2]}, es[3]={e[0],e[1],e[2]}; qsort(ds,3,sizeof(double),cmpd); qsort(es,3,sizeof(double),cmpd);
  double s=0; for(int i=0;i<3;i++){ double t=fabs(log(ds[i]/es[i])); if(t>s) s=t; } if(s<0.01) return -1e9;
  double best=1e9;
  for(int phi=0;phi<19683;phi++){
    double h[3]={1,1,1}; int q=phi; for(int t=0;t<9;t++){ h[q%3]*=m[t]; q/=3; }
    double F=1/h[0]+1/h[1]+1/h[2]; double rel=F/F0-1;
    if(rel<best){
      double hs[3]={h[0],h[1],h[2]}; qsort(hs,3,sizeof(double),cmpd);
      double t1=0,t2=0; for(int i=0;i<3;i++){ double u=fabs(log(hs[i]/ds[i])); if(u>t1)t1=u; u=fabs(log(hs[i]/es[i])); if(u>t2)t2=u; }
      if(t1<1e-9||t2<1e-9) continue;
      best=rel; if(best<thr) return best;
    }
  }
  return best;
}
int main(int argc,char**argv){
  int seed=atoi(argv[1]); int zmax=atoi(argv[2]); int restarts=atoi(argv[3]); double range=atof(argv[4]); int z1only=argc>5?atoi(argv[5]):0;
  srand(seed);
  for(int a=1;a<=zmax;a++){ if(z1only && a!=z1only) continue;
   for(int b=1;b<=zmax;b++) for(int c=1;c<=zmax;c++){
    Z1=a;Z2=b;Z3=c; double gbest=-1e9, gp[5];
    for(int r=0;r<restarts;r++){
      double p[5]; double cur=-1e9;
      for(int tries=0;tries<3000 && cur<-1e8;tries++){ for(int t=0;t<4;t++) p[t]=exp(rnd()*range); p[4]=exp((rnd()-0.5)*4); cur=eval(p,-1e18,0); }
      if(cur<-1e8) continue;
      double step=0.4;
      for(int it=0;it<2500;it++){
        double p2[5]; for(int t=0;t<5;t++) p2[t]=p[t];
        int nmod=1+(rnd()<0.5); for(int q=0;q<nmod;q++){ int t=rand()%5; p2[t]*=exp((rnd()-0.5)*step); if(t<4&&p2[t]<1) p2[t]=1; }
        double v=eval(p2,cur,0); if(v>cur){ cur=v; for(int t=0;t<5;t++) p[t]=p2[t]; }
        if(it%500==499) step*=0.6;
      }
      if(cur>gbest){ gbest=cur; for(int t=0;t<5;t++) gp[t]=p[t]; }
    }
    if(gbest>0){ double m[9]; build(gp,m); double zm; eval(gp,-1e18,&zm);
      printf("zeta=(%d,%d,%d) best margin %.4e zmin %.2f M=[[%.2f,%.2f,%.2f],[%.2f,%.2f,%.2f],[%.2f,%.2f,%.2f]]\n",a,b,c,gbest,zm,m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7],m[8]); }
    else printf("zeta=(%d,%d,%d) best %.3e (no positive margin)\n",a,b,c,gbest);
    fflush(stdout);
  } }
  return 0;
}
