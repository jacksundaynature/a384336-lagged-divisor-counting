// Usage: cc -O2 -o dlag_check dlag_check.c && ./dlag_check delta N [v]
//   pair injectivity, skips in the outputs of v (default 3), missing integers (notes/02 §2, notes/04).
//
// Independent check for the lagged divisor-count family D_delta:
//   a(n+1) = #{ j <= n - delta : a(j) | a(n) },  seed a(0)=1, a(1..delta)=2  (delta=1 with seed (1,2) is A384336).
// Reports: (1) pair-injectivity violations  a(u)=a(w), a(u+1)=a(w+1), u<w;
//          (2) for the value v=3 (or argv[3]): visits, how many visits have r_i < r_{i-1} (a 'drop', which can skip),
//              and how many integers in the range of its outputs are skipped by v's own outputs;
//          (3) missing integers in [lo, max/4].
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int x,y; } P;
int main(int argc,char**argv){
  int d=atoi(argv[1]); long N=atol(argv[2]); int V=argc>3?atoi(argv[3]):3;
  int *a=malloc(sizeof(int)*(N+2)); long *cnt=calloc(N+3,sizeof(long)); char*seen=calloc(N+3,1);
  a[0]=1; for(int i=1;i<=d;i++) a[i]=2; cnt[a[0]]++; for(int i=0;i<=d;i++) seen[a[i]]=1;
  for(long n=d;n<N;n++){ long x=a[n],v=0; for(long t=1;t*t<=x;t++) if(x%t==0){ v+=cnt[t]; if(t!=x/t) v+=cnt[x/t]; }
    a[n+1]=v; seen[v]=1; long idx=n+1-d; if(idx>=1) cnt[a[idx]]++; }
  // (1) pair injectivity via hashing pairs
  long H=1<<24; long *hk=malloc(sizeof(long)*H); memset(hk,-1,sizeof(long)*H); long viol=0, near=0;
  for(long n=0;n<N;n++){ unsigned long key=((unsigned long)a[n]<<32)|(unsigned)a[n+1]; unsigned long h=(key*11400714819323198485ULL)>>40; 
    while(hk[h]!=-1){ long m=hk[h]; if(((unsigned long)a[m]<<32|(unsigned)a[m+1])==key){ viol++; if(n-m<=d) near++; break;} h=(h+1)&(H-1);} if(hk[h]==-1) hk[h]=n; }
  // (2) renewal analysis for value V: outputs after visits
  long vis=0, drops=0, prevout=-1, skips=0; long lastvis[64]; 
  long *times=malloc(sizeof(long)*N); long nt=0;
  for(long n=0;n<N;n++) if(a[n]==V) times[nt++]=n;
  for(long i=1;i<nt;i++){ long o=a[times[i]+1], po=a[times[i-1]+1]; if(o-po>=2) skips+= (o-po-1); if(o<po) drops++; }
  long mx=0; for(long i=0;i<=N;i++) if(a[i]>mx) mx=a[i];
  long miss=0, firstmiss=-1; for(long y=10;y<=mx/4;y++) if(!seen[y]){ miss++; if(firstmiss<0) firstmiss=y; }
  printf("delta %d N %ld | pair-injectivity violations %ld (with w-u<=delta: %ld) | value %d: visits %ld, own-output skips %ld, decreases %ld | max %ld, missing in [10,max/4] %ld first %ld\n",
    d,N,viol,near,V,nt,skips,drops,mx,miss,firstmiss);
}
