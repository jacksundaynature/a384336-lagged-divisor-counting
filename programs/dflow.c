// Usage: cc -O2 -o dflow dflow.c && ./dflow delta N VM
//   delta = 0 (A124056) or 1 (A384336); VM = largest value supported, e.g. ./dflow 1 1000000000 25000000
//   (the runs of notes/07 §1; memory grows with N and VM).
//
// Density of low-Omega terms in the lagged divisor-count sequences (notes/07_density.md §1).
//   delta = 0: A124056, a(0)=1, a(n+1) = #{ j <= n   : a(j) | a(n) }.
//   delta = 1: A384336, a(0)=1, a(1)=2, a(n+1) = #{ j <= n-1 : a(j) | a(n) }.
// Usage: dflow delta N VM
// Per checkpoint T (1e5,1e6,...), over the block n in (T/2, T]:
//  low_k  = fraction with Omega(a(n)) <= k (k=1,2,3; Omega(1)=0)
//  exp_k  = the same fraction for random integers of the same sizes (dyadic-bin densities of Omega<=k)
//  size   = fraction of a(n) <= T^0.5, T^0.7; fraction above the mex (smallest value not yet seen)
//  low2 by size bin: (<=T^.5, T^.5..T^.7, >T^.7)
//  mechanism of outputs y = a(n+1) with Omega(y) <= 2, by predecessor x = a(n):
//    P: x prime; N: first visit of x (x composite); F: x composite, repeat visit, no proper divisor of x visited
//    since its previous visit (output = previous output + 1); L: x composite, repeat visit with skips.
//    Reported: share of each class among all outputs, and Pr(Omega(y)<=2 | class), and Pr(y <= 100 | class).
// At the last checkpoint: per dyadic bin of y, mean occ_T(y) by Omega(y) = 1,2,3,>=4, relative to the bin mean.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint32_t *spf,*cnt,*lastout; static uint8_t *lastvis; static uint8_t *om;
static long VM; static int delta;
static long ndv; static long dv[1<<15];
static void divisors(long x){ long ps[32]; int es[32]; int k=0; long y=x;
  while(y>1){ long p=spf[y]; int e=0; while(y%p==0){ y/=p; e++; } ps[k]=p; es[k]=e; k++; }
  ndv=1; dv[0]=1;
  for(int i=0;i<k;i++){ long c=ndv; long pp=1; for(int e=1;e<=es[i];e++){ pp*=ps[i]; for(long j=0;j<c;j++) dv[ndv++]=dv[j]*pp; } } }
int main(int argc,char**argv){ delta=atoi(argv[1]); long N=atol(argv[2]); VM=atol(argv[3]);
  spf=calloc(VM+1,4); for(long i=2;i<=VM;i++) if(!spf[i]){ spf[i]=i; if(i<=VM/i) for(long j=i*i;j<=VM;j+=i) if(!spf[j]) spf[j]=i; }
  om=calloc(VM+1,1); for(long i=2;i<=VM;i++) om[i]=om[i/spf[i]]+1;
  // dyadic-bin densities of Omega<=k
  double bd[40][4]={{0}}; for(int b=0;b<40;b++){ long A=1L<<b,B=2*A; if(A>VM) break; long c[4]={0},t=0; for(long y=A;y<B&&y<=VM;y++){ t++; for(int k=1;k<=3;k++) if(om[y]<=k) c[k]++; } for(int k=1;k<=3;k++) bd[b][k]=(double)c[k]/t; }
  cnt=calloc(VM+1,4); lastout=calloc(VM+1,4); lastvis=calloc(VM+1,1);
  // history: we need, for "F" classification, whether any proper divisor of x was visited since x's last visit.
  // Equivalent test (E2): output == lastout[x] + 1.
  long prev, cur; long n0;
  if(delta==0){ cur=1; n0=0; } else { cnt[1]=1; cur=2; n0=1; }
  long mex=1; long ck=100000; long mx=0;
  double L[4]={0},Ex[4]={0}; long tot=0, s5=0,s7=0,above=0; long lb[3]={0},nb[3]={0};
  long cls[4]={0},clsl[4]={0},clss[4]={0};
  for(long n=n0;n<N;n++){ long x=cur; if(x>VM){fprintf(stderr,"VM at %ld\n",n);return 1;}
    if(delta==0) cnt[x]++;            // a(n) counted for its own successor
    divisors(x); long v=0; for(long i=0;i<ndv;i++) v+=cnt[dv[i]];
    if(delta==1) cnt[x]++;
    if(v>VM){fprintf(stderr,"VM at %ld\n",n);return 1;}
    if(n>ck/2){ tot++; int o=om[x]; int b=63-__builtin_clzl(x);
      for(int k=1;k<=3;k++){ if(o<=k) L[k]++; Ex[k]+=bd[b][k]; }
      double lx=log((double)x), lT=log((double)ck);
      int sb = lx<=0.5*lT?0:(lx<=0.7*lT?1:2); nb[sb]++; if(o<=2) lb[sb]++;
      if(sb==0) s5++; if(sb<=1) s7++; if(x>mex) above++;
      int c; if(x>2 && spf[x]==x) c=0; else if(lastvis[x]==0) c=1; else if(v==lastout[x]+1) c=2; else c=3;
      cls[c]++; if(om[v]<=2) clsl[c]++; if(v<=100) clss[c]++;
    }
    lastout[x]=v; lastvis[x]=1; if(v>mx) mx=v;
    if(delta==0){} cur=v;
    // mex: values seen so far are a(0..n+1); mark via cnt (counts a(0..n)) plus current v
    while(mex<=VM && (cnt[mex]>0 || mex==v)) mex++;
    if(n+1==ck){
      printf("T=%ld max=%ld mex=%ld | low1 %.4f (exp %.4f) low2 %.4f (exp %.4f) low3 %.4f (exp %.4f) | <=T^.5 %.3f <=T^.7 %.3f above-mex %.3f | low2 by size %.3f %.3f %.3f\n",
        ck,mx,mex,L[1]/tot,Ex[1]/tot,L[2]/tot,Ex[2]/tot,L[3]/tot,Ex[3]/tot,(double)s5/tot,(double)s7/tot,(double)above/tot,
        nb[0]?(double)lb[0]/nb[0]:0,nb[1]?(double)lb[1]/nb[1]:0,nb[2]?(double)lb[2]/nb[2]:0);
      const char*nm[4]={"P","N","F","L"};
      printf("   classes:"); for(int c=0;c<4;c++) printf(" %s share %.4f lowOut %.3f smallOut %.3f |",nm[c],(double)cls[c]/tot,cls[c]?(double)clsl[c]/cls[c]:0,cls[c]?(double)clss[c]/cls[c]:0); printf("\n");
      fflush(stdout);
      for(int k=0;k<4;k++){L[k]=Ex[k]=0; cls[k]=clsl[k]=clss[k]=0;} tot=s5=s7=above=0; for(int i=0;i<3;i++) lb[i]=nb[i]=0;
      if(ck*10>N){ // final per-y visit profile
        for(int b=4;(1L<<b)<=mx;b++){ long A=1L<<b,B=2*A; double s[5]={0}; long c[5]={0};
          uint32_t mxo=0; double sq=0; for(long y=A;y<B&&y<=VM;y++){ int o=om[y]>=4?4:om[y]; s[o]+=cnt[y]; c[o]++; s[0]+=cnt[y]; c[0]++; if(cnt[y]>mxo) mxo=cnt[y]; sq+=(double)cnt[y]*cnt[y]; }
          double m=s[0]/c[0]; double sd=sqrt(sq/c[0]-m*m); printf("  bin 2^%d mean occ %.2f sd/mean %.3f max/mean %.2f dens(Om<=2) %.4f ; rel by Omega 1:%.3f 2:%.3f 3:%.3f >=4:%.3f\n",b,m,m>0?sd/m:0,m>0?mxo/m:0,(double)(c[1]+c[2])/c[0],c[1]?s[1]/c[1]/m:0,c[2]?s[2]/c[2]/m:0,c[3]?s[3]/c[3]/m:0,c[4]?s[4]/c[4]/m:0); }
      }
      ck*=10;
    }
  }
  return 0;
}
