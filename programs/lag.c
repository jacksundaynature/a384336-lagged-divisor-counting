// Usage: cc -O2 -o lag lag.c && ./lag delta N
//   the rejected model a(n+1) = occ_n(a(n - delta)) (notes/02 §1).
//
// Lagged self-count family L_delta: a(n+1) = occ_n(a(n - delta)), a(1..delta+1) = 1.
// Reports max, mex (least positive integer not yet seen), number of distinct values at checkpoints.
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int d=atoi(argv[1]); long N=atol(argv[2]);
  int *a=malloc(sizeof(int)*(N+2)); long *occ=calloc(N+2,sizeof(long)); char *seen=calloc(N+2,1);
  long mex=1, mx=0, dist=0;
  for(long n=1;n<=d+1;n++){ a[n]=1; occ[1]++; }
  seen[1]=1; dist=1; mx=1; while(seen[mex]) mex++;
  for(long n=d+1;n<N;n++){
    long v=occ[a[n-d]]; a[n+1]=v; occ[v]++;
    if(!seen[v]){ seen[v]=1; dist++; } if(v>mx) mx=v; while(seen[mex]) mex++;
    long m=n+1; if(m==1000||m==10000||m==100000||m==1000000||m==10000000||m==100000000) printf("delta %d N %ld max %ld mex %ld distinct %ld occ1 %ld\n",d,m,mx,mex,dist,occ[1]);
  }
}
