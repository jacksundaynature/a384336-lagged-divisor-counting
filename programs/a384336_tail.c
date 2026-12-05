// Usage: cc -O2 -o a384336_tail a384336_tail.c && ./a384336_tail N VM
//   e.g. ./a384336_tail 1000000000 25000000 (the run of notes/06 §6.9; memory grows with N and VM).
//
// A384336 (seed 1,2): a(n+1) = #{ j <= n-1 : a(j) | a(n) }.
// For notes/06 §6.9 (the W_r world): the lower tail of the visit counts of primes in dyadic windows
// [X, 2X), as the time T grows.
// Usage: a384336_tail N VM   (VM = max value supported; abort if exceeded)
// Per checkpoint T (1e6, 2e6, 5e6, 1e7, ...) and window [2^k, 2^{k+1}):
//   number of primes, number visited, min occ, 1%/10%/50% quantiles of occ (over all primes in the window),
//   min over primes of "emitter-proxy visits" (predecessor an odd prime or 4) and of "other visits".
// Also the emitter counters K(3), K(4), K(5), K(7) (number of j <= T-1 with a(j) | e).
// At the last checkpoint, for windows below K(3)/4: residue profile (mean occ by p mod 3, mod 4, mod 5) and
// 10 examples of minimal primes with first-visit time.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint32_t *spf, *cnt, *first; static uint8_t *emv; static uint32_t *occ;
static long VM;
static long divsum(long x){
  long ps[32]; int es[32]; int k=0; long y=x;
  while(y>1){ long p=spf[y]; int e=0; while(y%p==0){ y/=p; e++; } ps[k]=p; es[k]=e; k++; }
  static long divs[1<<14]; int nd=1; divs[0]=1;
  for(int i=0;i<k;i++){ int cur=nd; long pp=1; for(int e=1;e<=es[i];e++){ pp*=ps[i]; for(int j=0;j<cur;j++) divs[nd++]=divs[j]*pp; } }
  long s=0; for(int i=0;i<nd;i++) s+=cnt[divs[i]]; return s;
}
static int cmpu(const void*a,const void*b){ uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b; return x<y?-1:x>y; }
static long Kc(long e){ long s=0; for(long d=1; d<=e; d++) if(e%d==0) s+=cnt[d]; return s; }
int main(int argc,char**argv){
  long N=atol(argv[1]); VM=atol(argv[2]);
  spf=calloc(VM+1,4); for(long i=2;i<=VM;i++) if(!spf[i]){ spf[i]=i; if(i<=VM/i) for(long j=i*i;j<=VM;j+=i) if(!spf[j]) spf[j]=i; }
  cnt=calloc(VM+1,4); occ=calloc(VM+1,4); first=calloc(VM+1,4); emv=calloc(VM+1,1);
  uint32_t *buf=malloc(4*(VM/2+10)); uint32_t *bufo=malloc(4*(VM/2+10));
  long prev=1, cur=2; occ[1]=1; occ[2]=1; cnt[1]=1; // a(0)=1 counted; a(1)=2 current
  long mx=2; long cks[64]; int nck=0; for(long b=1000000;b<=4000000000L;b*=10){ cks[nck++]=b; cks[nck++]=2*b; cks[nck++]=5*b; } int ci=0; long ck=cks[0];
  for(long n=1;n<N;n++){
    long x=cur; if(x>VM){ fprintf(stderr,"value too large at n=%ld\n",n); return 1; }
    long v=divsum(x); if(v>VM){ fprintf(stderr,"value too large at n=%ld\n",n); return 1; }
    occ[v]++; if(occ[v]==1) first[v]=(uint32_t)(n+1);
    if(spf[v]==v && v>2){ if((x>2 && spf[x]==x) || x==4){ if(emv[v]<255) emv[v]++; } }
    if(v>mx) mx=v; cnt[x]++; prev=x; cur=v; if(n<25) fprintf(stderr,"%ld ",v);
    long m=n+1;
    if(m==ck || m==N){
      long K3=Kc(3),K4=Kc(4),K5=Kc(5),K7=Kc(7);
      printf("T=%ld max=%ld K3=%ld K4=%ld K5=%ld K7=%ld occ3=%u occ4=%u occ5=%u occ7=%u\n",m,mx,K3,K4,K5,K7,occ[3],occ[4],occ[5],occ[7]);
      for(int k=4;(1L<<k)<=mx;k++){ long A=1L<<k,B=2*A; long np=0,nv=0; uint32_t memin=1u<<31, mothmin=1u<<31; long nmin=0;
        for(long p=A;p<B && p<=VM;p++) if(spf[p]==p){ buf[np]=occ[p]; bufo[np]=occ[p]-emv[p]; np++; if(occ[p]) nv++; if(emv[p]<memin) memin=emv[p]; if(occ[p]-emv[p]<mothmin) mothmin=occ[p]-emv[p]; }
        if(!np) continue; qsort(buf,np,4,cmpu); for(long i=0;i<np;i++) if(buf[i]==buf[0]) nmin++;
        printf(" W[2^%d] np=%ld visited=%ld min=%u (#=%ld) q01=%u q10=%u q50=%u minEmitterProxy=%u minOther=%u relX/K3=%.3g\n",
          k,np,nv,buf[0],nmin,buf[np/100],buf[np/10],buf[np/2],memin,mothmin,(double)A/K3);
      }
      fflush(stdout);
      if(m==N){
        // residue profile for windows well below the 3-frontier
        for(int k=4;(1L<<(k+1))<=K3/4;k++){ long A=1L<<k,B=2*A; double s[3][5]={{0}}; long c[3][5]={{0}}; int mods[3]={3,4,5};
          for(long p=A;p<B;p++) if(spf[p]==p && p>5) for(int t=0;t<3;t++){ s[t][p%mods[t]]+=occ[p]; c[t][p%mods[t]]++; }
          printf(" profile W[2^%d]: mod3 r1 %.2f r2 %.2f | mod4 r1 %.2f r3 %.2f | mod5 r1 %.2f r2 %.2f r3 %.2f r4 %.2f\n",k,
            s[0][1]/c[0][1],s[0][2]/c[0][2],s[1][1]/c[1][1],s[1][3]/c[1][3],s[2][1]/c[2][1],s[2][2]/c[2][2],s[2][3]/c[2][3],s[2][4]/c[2][4]);
          int shown=0; uint32_t mn=1u<<31; for(long p=A;p<B;p++) if(spf[p]==p && occ[p]<mn) mn=occ[p];
          printf("   min-occ primes (p: occ emv first):");
          for(long p=A;p<B && shown<8;p++) if(spf[p]==p && occ[p]==mn){ printf(" %ld:%u,%u,%u",p,occ[p],emv[p],first[p]); shown++; }
          printf("\n");
        }
      }
      ck=cks[++ci];
    }
  }
  return 0;
}
