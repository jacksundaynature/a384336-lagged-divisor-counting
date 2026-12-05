// Usage: cc -O2 -o dlag_miss dlag_miss.c && ./dlag_miss delta N
//   D_delta with seed a(0) = 1, a(1..delta) = 2; delta = 1 is A384336 (notes/02 §2, notes/04).
//
// For D_delta: least missing integer >= 4 at checkpoints, and number of missing values below max/8.
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int d=atoi(argv[1]); long N=atol(argv[2]);
  int *a=malloc(sizeof(int)*(N+2)); long *cnt=calloc(N+3,sizeof(long)); char*seen=calloc(N+3,1);
  a[0]=1; for(int i=1;i<=d;i++) a[i]=2; cnt[a[0]]++; for(int i=0;i<=d;i++) seen[a[i]]=1;
  long mx=2;
  for(long n=d;n<N;n++){ long x=a[n],v=0; for(long t=1;t*t<=x;t++) if(x%t==0){ v+=cnt[t]; if(t!=x/t) v+=cnt[x/t]; }
    a[n+1]=v; seen[v]=1; if(v>mx) mx=v; long idx=n+1-d; if(idx>=1) cnt[a[idx]]++;
    long m=n+1; if(m%1000000==0 || m==100000 || m==300000){ long lm=-1; for(long y=4;y<=mx;y++) if(!seen[y]){ lm=y; break;} long miss8=0; for(long y=4;y<=mx/8;y++) if(!seen[y]) miss8++;
      long small=0; for(long y=1;y<=3;y++) if(!seen[y]) small++;
      printf("delta %d N %ld max %ld least_missing>=4 %ld (= %.3f max) missing<=max/8 %ld, missing among 1..3: %ld\n",d,m,mx,lm,(double)lm/mx,miss8,small); }
  }
}
