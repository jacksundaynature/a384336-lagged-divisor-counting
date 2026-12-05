// Usage: cc -O2 -o closerep closerep.c && ./closerep delta N
//   close repeats a(t) = a(t+g), g < delta (notes/02 §2).
//
// Close repeats in D_delta: for gap g=1..delta-1, number of t with a(t)=a(t+g) (t>=delta), and max over values of
// the number of such t per value; also the largest value with a close repeat.
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int d=atoi(argv[1]); long N=atol(argv[2]);
  int *a=malloc(sizeof(int)*(N+2)); long *cnt=calloc(N+3,sizeof(long));
  a[0]=1; for(int i=1;i<=d;i++) a[i]=2; cnt[a[0]]++;
  for(long n=d;n<N;n++){ long x=a[n],v=0; for(long t=1;t*t<=x;t++) if(x%t==0){ v+=cnt[t]; if(t!=x/t) v+=cnt[x/t]; }
    a[n+1]=v; long idx=n+1-d; if(idx>=1) cnt[a[idx]]++; }
  for(int g=1; g<d || (d<=1 && g==1); g++){
    long *per=calloc(N+3,sizeof(long)); long tot=0,mxper=0,mxval=0,late=0;
    for(long t=d;t+g<=N;t++) if(a[t]==a[t+g]){ tot++; per[a[t]]++; if(per[a[t]]>mxper) mxper=per[a[t]]; if(a[t]>mxval) mxval=a[t]; if(t>N/2) late++; }
    printf("delta %d gap %d: #t %ld, max per value %ld, largest value %ld, in second half %ld\n",d,g,tot,mxper,mxval,late);
    free(per); if(d<=1) break;
  }
}
