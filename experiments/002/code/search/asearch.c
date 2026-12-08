// Search 3x3 integer matrices A (a11=0 minimal, distinct entries) with the "cell condition":
// for every cell x: (product of differences to its two row mates) = (product of differences to its two column mates).
// These are exactly the A for which rows and columns of the matrix (u + a_ij s) give boxes with equal product
// and equal half-surface for ALL u,s (a line through J on the tie sextic).
#include <stdio.h>
#include <stdlib.h>
typedef long long i64;
int R;
static int okcell(i64 a[3][3],int i,int j){
  int j1=(j+1)%3,j2=(j+2)%3,i1=(i+1)%3,i2=(i+2)%3; i64 x=a[i][j];
  return (a[i][j1]-x)*(a[i][j2]-x)==(a[i1][j]-x)*(a[i2][j]-x);
}
int main(int argc,char**argv){
  R=atoi(argv[1]); long long cnt=0;
  i64 a[3][3]; a[0][0]=0;
  for(i64 a12=1;a12<=R;a12++) for(i64 a13=a12+1;a13<=R;a13++){
    i64 N=a12*a13;
    for(i64 a21=a12;a21<=R;a21++){ if(N%a21) continue; i64 a31=N/a21; if(a31<=a21||a31>R) continue;   // a21<a31, a12<=a21 (transpose symmetry)
      a[0][1]=a12;a[0][2]=a13;a[1][0]=a21;a[2][0]=a31;
      for(i64 a22=1;a22<=R;a22++){
        if(a22==a12||a22==a21) continue;
        // cell (1,2): (0-a12)(a13-a12) = (a22-a12)(a32-a12)
        i64 num=-a12*(a13-a12), den=a22-a12; if(num%den) continue; i64 a32=a12+num/den; if(a32<1||a32>R) continue;
        // cell (2,1): (a22-a21)(a23-a21) = (0-a21)(a31-a21)
        num=-a21*(a31-a21); den=a22-a21; if(num%den) continue; i64 a23=a21+num/den; if(a23<1||a23>R) continue;
        // cell (1,3): (0-a13)(a12-a13) = (a23-a13)(a33-a13)
        if(a23==a13) continue; num=-a13*(a12-a13); den=a23-a13; if(num%den) continue; i64 a33=a13+num/den; if(a33<1||a33>R) continue;
        a[1][1]=a22;a[1][2]=a23;a[2][1]=a32;a[2][2]=a33;
        int ok=1; for(int i=0;i<3&&ok;i++) for(int j=0;j<3;j++) if(!okcell(a,i,j)){ok=0;break;}
        if(!ok) continue;
        // distinctness
        i64 v[9]; int k=0; for(int i=0;i<3;i++)for(int j=0;j<3;j++) v[k++]=a[i][j];
        int dis=1; for(int p=0;p<9&&dis;p++)for(int q=p+1;q<9;q++) if(v[p]==v[q]){dis=0;break;}
        // degenerate? (symmetric or row sets == column sets)
        i64 Rs[3],Cs[3]; for(int i=0;i<3;i++){Rs[i]=a[i][0]+a[i][1]+a[i][2]; Cs[i]=a[0][i]+a[1][i]+a[2][i];}
        int deg=0; for(int i=0;i<3;i++)for(int j=0;j<3;j++) if(Rs[i]==Cs[j]) deg=1;
        cnt++;
        printf("%s%s A=[[%lld,%lld,%lld],[%lld,%lld,%lld],[%lld,%lld,%lld]] R=(%lld,%lld,%lld) C=(%lld,%lld,%lld)\n",dis?"DIST":"rep ",deg?" degen":" NONDEG",
          a[0][0],a[0][1],a[0][2],a[1][0],a[1][1],a[1][2],a[2][0],a[2][1],a[2][2],Rs[0],Rs[1],Rs[2],Cs[0],Cs[1],Cs[2]);
      }
    }
  }
  fprintf(stderr,"R=%d solutions=%lld\n",R,cnt);
  return 0;
}
