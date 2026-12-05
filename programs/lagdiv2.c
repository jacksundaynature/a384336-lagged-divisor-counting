// Usage: cc -O2 -o lagdiv2 lagdiv2.c && ./lagdiv2 delta N rel
//   as lagdiv.c, also reports the missing integers in [4, max/4] (notes/02 §2).
//
// D_delta: a(n+1) = #{ j <= n - delta : a(j) | a(n) } (relation 'div'), or with relation '<=' (rel=1).
// seed a(0..delta) = 1,2,...? use a(0)=1 and a(1..delta) = 2 (so that values are defined); prints statistics.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  int d=atoi(argv[1]); long N=atol(argv[2]); int rel=atoi(argv[3]);
  int *a=malloc(sizeof(int)*(N+2)); long *occ=calloc(N+3,sizeof(long)); char*seen=calloc(N+3,1);
  // multiplicity table: cnt[v] = number of j <= n-delta with a(j)=v
  long *cnt=calloc(N+3,sizeof(long));
  a[0]=1; for(int i=1;i<=d;i++) a[i]=2;
  for(int i=0;i<=d;i++){ occ[a[i]]++; seen[a[i]]=1; }
  // cnt includes indices <= n-delta; at n=d: indices <= 0
  cnt[a[0]]++;
  // for rel '<=' we need prefix counts: use Fenwick
  long *fw=calloc(N+3,sizeof(long)); long M=N+2;
  #define ADD(x) for(long _i=(x); _i<=M; _i+=_i&-_i) fw[_i]++
  if(rel==1) ADD(a[0]);
  long mex=1;
  for(long n=d;n<N;n++){
    long x=a[n], v=0;
    if(rel==0){ for(long t=1;t*t<=x;t++) if(x%t==0){ v+=cnt[t]; if(t!=x/t) v+=cnt[x/t]; } }
    else { long s=0; for(long _i=x;_i>0;_i-=_i&-_i) s+=fw[_i]; v=s; }
    a[n+1]=v; seen[v]=1; occ[v]++;
    // advance window: index n+1-delta enters
    long idx=n+1-d; if(idx>=1){ cnt[a[idx]]++; if(rel==1) ADD(a[idx]); }
    while(seen[mex]) mex++;
    long m=n+1; if(m==1000||m==10000||m==100000||m==1000000||m==10000000){ long mx=0; for(long i=0;i<=m;i++) if(a[i]>mx) mx=a[i];
      long miss=0,firstmiss4=-1; for(long y=4;y<=mx/4;y++) if(!seen[y]){ miss++; if(firstmiss4<0) firstmiss4=y; } printf("rel %s delta %d N %ld max %ld mex %ld missing in [4,max/4]: %ld first %ld occ1 %ld occ2 %ld\n",rel?"<=":"|",d,m,mx,mex,miss,firstmiss4,occ[1],occ[2]); }
  }
}
