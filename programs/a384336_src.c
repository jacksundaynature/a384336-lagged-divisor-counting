// Usage: cc -O2 -o a384336_src a384336_src.c && ./a384336_src N
//   N = number of terms (values must stay below VM = 2e7; N = 1e8 was used in notes/06 §1-§4).
//
// A384336 (D_1, seed 1,2): a(n+1) = #{ j <= n-1 : a(j) | a(n) }.  Divisor enumeration via spf sieve.
// At checkpoints: occurrence counts of v = 3..40, and the distribution of visit counts of odd primes in ranges.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define VM 20000000
int *spf; long *cnt; long *occ;
static long divsum(long x){ // sum of cnt[d] over d | x
  long ps[32]; int es[32]; int k=0; long y=x;
  while(y>1){ long p=spf[y]; int e=0; while(y%p==0){ y/=p; e++; } ps[k]=p; es[k]=e; k++; }
  long divs[4096]; int nd=1; divs[0]=1;
  for(int i=0;i<k;i++){ int cur=nd; long pp=1; for(int e=1;e<=es[i];e++){ pp*=ps[i]; for(int j=0;j<cur;j++) divs[nd++]=divs[j]*pp; } }
  long s=0; for(int i=0;i<nd;i++) s+=cnt[divs[i]]; return s;
}
int main(int argc,char**argv){
  long N=atol(argv[1]);
  spf=malloc(sizeof(int)*(VM+1)); for(long i=0;i<=VM;i++) spf[i]=0;
  for(long i=2;i<=VM;i++) if(!spf[i]) for(long j=i;j<=VM;j+=i) if(!spf[j]) spf[j]=i;
  cnt=calloc(VM+1,sizeof(long)); occ=calloc(VM+1,sizeof(long));
  int *a=malloc(sizeof(int)*(N+2)); a[0]=1; a[1]=2; occ[1]++; occ[2]++; cnt[1]++;   // cnt: indices <= n-1
  long mx=2; long prodP=0,prod4=0,prodC=0,prodC_small=0, tot=0; long *firstskip=calloc(64,sizeof(long)); long *lastout=calloc(64,sizeof(long)); long *visits=calloc(64,sizeof(long)); for(int i=0;i<64;i++) lastout[i]=-1;
  for(long n=1;n<N;n++){ long x=a[n]; if(x>VM){ fprintf(stderr,"value too large\n"); return 1;} long v=divsum(x); a[n+1]=v; occ[v]++; if(v>mx) mx=v; cnt[a[n]]++;
    if(v>2 && v<VM && spf[v]==v && v>=100000 && v<1000000){ tot++; if(x>2 && spf[x]==x) prodP++; else if(x==4) prod4++; else { prodC++; if(x<64) prodC_small++; } }
    if(x<64){ visits[x]++; if(lastout[x]>=0 && v>lastout[x]+1) firstskip[x]+= (v-lastout[x]-1); lastout[x]=v; }
    long m=n+1;
    if(m==1000000||m==10000000||m==100000000||m==N){
      printf("N=%ld max=%ld\n occ(3..30):",m,mx); for(int v=3;v<=30;v++) printf(" %ld",occ[v]); printf("\n");
      // odd primes in [A,B): histogram of occ
      long ranges[5][2]={{3,1000},{1000,10000},{10000,100000},{100000,1000000},{1000000,10000000}};
      for(int r=0;r<5;r++){ long A=ranges[r][0],B=ranges[r][1]; if(A>mx) break; long h[12]={0}; long np=0, mn=1L<<60;
        for(long p=A;p<B&&p<=mx;p++) if(p>2 && spf[p]==p){ np++; long o=occ[p]; if(o<mn) mn=o; h[o<11?o:11]++; }
        printf(" primes in [%ld,%ld): %ld, min occ %ld, hist(occ=0..10,>=11):",A,B,np,mn); for(int i=0;i<12;i++) printf(" %ld",h[i]); printf("\n"); }
      printf(" visits of primes in [1e5,1e6): from odd-prime producers %ld, from 4 %ld, from other values %ld (of which value<64: %ld), total %ld\n",prodP,prod4,prodC,prodC_small,tot);
      printf(" skipped integers in own outputs (v: visits/skips):"); for(int v=3;v<40;v++) printf(" %d:%ld/%ld",v,visits[v],firstskip[v]); printf("\n");
      fflush(stdout);
    }
  }
}
