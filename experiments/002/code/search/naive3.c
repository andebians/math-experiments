// Independent naive reference for exhaustive3.c: for every n in [lo,hi] enumerate ALL triples a<=b<=c with
// a*b*c=n by trial division and print "N n minimalF #minimalBoxes" (same format as exhaustive3 -DVERBOSE).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  for(u64 n=lo;n<=hi;n++){
    if(n<2) continue;
    u64 best=~(u64)0; int cnt=0;
    for(u64 a=1;a*a*a<=n;a++){
      if(n%a) continue;
      u64 m=n/a;
      for(u64 b=a;b*b<=m;b++){
        if(m%b) continue;
        u64 c=m/b; u64 F=a*b+a*c+b*c;
        if(F<best){best=F;cnt=1;} else if(F==best) cnt++;
      }
    }
    printf("N %llu %llu %d\n",n,best,cnt);
  }
  return 0;
}
