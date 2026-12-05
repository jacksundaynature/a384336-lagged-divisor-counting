// Usage: cc -O2 -o a384336_flow a384336_flow.c && ./a384336_flow N VM
//   e.g. ./a384336_flow 1000000000 25000000 (notes/06 §6.9, flow table).
//
// A384336 flow diagnostics for notes/06 §6 (W_r world). At checkpoints T:
//  f_F   = fraction of n in (T/2, T] with a(n) coprime to 3,5,7 and 4 not dividing a(n)  (emitter-free proxy F_7)
//  f_FL  = fraction with a(n) in F_7 and Omega(a(n)) <= 2
//  f_P   = fraction with a(n) an odd prime
//  f_S20, f_S100 = fraction with a(n+1) <= 20, <= 100 (small successors)
//  f_FLs = among a(n) in F_7 with Omega <= 2: fraction with a(n+1) <= 100
//  f_hi  = fraction with a(n) > K(3) (the counter of the emitter 3)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint32_t *spf,*cnt;
static long divsum(long x){ long ps[32]; int es[32]; int k=0; long y=x;
  while(y>1){ long p=spf[y]; int e=0; while(y%p==0){ y/=p; e++; } ps[k]=p; es[k]=e; k++; }
  static long d[1<<14]; int nd=1; d[0]=1;
  for(int i=0;i<k;i++){ int c=nd; long pp=1; for(int e=1;e<=es[i];e++){ pp*=ps[i]; for(int j=0;j<c;j++) d[nd++]=d[j]*pp; } }
  long s=0; for(int i=0;i<nd;i++) s+=cnt[d[i]]; return s; }
static int Om(long x){ int o=0; while(x>1){ x/=spf[x]; o++; } return o; }
int main(int argc,char**argv){ long N=atol(argv[1]), VM=atol(argv[2]);
  spf=calloc(VM+1,4); for(long i=2;i<=VM;i++) if(!spf[i]){ spf[i]=i; if(i<=VM/i) for(long j=i*i;j<=VM;j+=i) if(!spf[j]) spf[j]=i; }
  cnt=calloc(VM+1,4); long cur=2; cnt[1]=1; long ck=1000000;
  long nF=0,nFL=0,nP=0,nS20=0,nS100=0,nFLs=0,nhi=0,tot=0;
  for(long n=1;n<N;n++){ long x=cur; long v=divsum(x); if(v>VM||x>VM){fprintf(stderr,"VM\n");return 1;}
    if(n>ck/2){ tot++; int F=(x%3)&&(x%5)&&(x%7)&&(x%4); int o=Om(x);
      if(F){ nF++; if(o<=2){ nFL++; if(v<=100) nFLs++; } }
      if(x>2&&spf[x]==x) nP++; if(v<=20) nS20++; if(v<=100) nS100++; if(x>(long)(cnt[1]+cnt[3])) nhi++; }
    cnt[x]++; cur=v;
    if(n+1==ck){ printf("T=%ld f_F=%.4f f_FL=%.4f f_P=%.4f f_S20=%.5f f_S100=%.5f f_FLs=%.4f f_hi=%.4f\n",ck,(double)nF/tot,(double)nFL/tot,(double)nP/tot,(double)nS20/tot,(double)nS100/tot,(double)nFLs/nFL,(double)nhi/tot); fflush(stdout);
      nF=nFL=nP=nS20=nS100=nFLs=nhi=tot=0; ck*=10; } }
}
