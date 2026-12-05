# Usage: python3 check_ans024.py [NMAX]   (default 200000; a few minutes). Prints ALL OK if every check passes.
# Independent checks for ANS-019A/021A/022A (referee report ANS-024), written from the definition of A384336 (1-based a(1)=1, a(2)=2,
# a(t+1) = #{1<=j<t : a(j) | a(t)}).
import math, sys
from collections import defaultdict
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 200000
def divs(n):
    r=[];d=1
    while d*d<=n:
        if n%d==0:
            r.append(d)
            if d*d!=n:r.append(n//d)
        d+=1
    return r
def Omega(n):
    c=0;p=2
    while p*p<=n:
        while n%p==0:n//=p;c+=1
        p+=1
    return c+(n>1)
a=[None,1,2]; cnt=defaultdict(int); cnt[1]=1   # cnt = counts over j < t (t = current index)
for t in range(2,NMAX+2):
    a.append(sum(cnt[d] for d in divs(a[t]))); cnt[a[t]]+=1
# a[1..NMAX+2]
bad=0
for N in (50,500,5000,50000,NMAX):
    C=defaultdict(int)
    for t in range(1,N+1): C[a[t]]+=1
    H=sum(c/x for x,c in C.items()); M=max(a[1:N+2]); T=max(len(divs(a[t])) for t in range(1,N+1)); Q=max(C.values())
    F=lambda x: sum(C[d] for d in divs(x))
    ok9 = (N-3)**2 <= 8*M*H**3
    # (8) for several R
    ok8 = all(N-3 <= 2*R*H + M*H*H/R for R in (1,2,5,10,30,100,300,1000,M))
    okM = M <= T*H*H
    okQ = Q <= M < T*Q
    oky = all(y*c <= M*H for y,c in C.items())
    # direct count behind (8): number of t in [2,N-2] with a(t+1)>R and a(t+2)>R vs sum over D_R
    print(N,"H=%.1f M=%d T=%d Q=%d"%(H,M,T,Q),"(9)",ok9,"(8)",ok8,"M<=TH^2",okM,"Q<=M<TQ",okQ,"yC<=MH",oky)
    if not (ok9 and ok8 and okM and okQ and oky): bad+=1
# pairs distinct
pairs=set()
for t in range(2,NMAX+1):
    p=(a[t],a[t+1]); 
    if p in pairs: print("REPEATED PAIR",t); bad+=1
    pairs.add(p)
# predecessors of 3: odd, first visit, no visited divisor 3<=d<x; composite => all prime factors > j+1 (j = rank of this 3) and x > j^2
seen=defaultdict(int); j=0; worst=None; ncomp=0; nprime=0
for t in range(1,NMAX+1):
    x=a[t]
    if a[t+1]==3:
        j+=1
        assert x%2==1 and seen[x]==0 and all(seen[d]==0 for d in divs(x) if 3<=d<x), t
        if Omega(x)>=2:
            ncomp+=1
            assert x>j*j, (t,x,j)
            r=x/(j*j); worst=r if worst is None or r<worst else worst
        else: nprime+=1
    seen[x]+=1
print("preds of 3: prime",nprime,"composite",ncomp,"min x/j^2 over composite preds",worst)
# w_R(x) <= (1+R)^Omega * Omega!
def wR(R,X):
    w=[0]*(X+1); w[1]=1
    for x in range(2,X+1): w[x]=1+R*sum(w[d] for d in divs(x) if d<x)
    return w
for R in (1,2,5,20):
    w=wR(R,3000)
    assert all(w[x] <= (1+R)**Omega(x)*math.factorial(Omega(x)) for x in range(1,3001)), R
print("w_R bound ok for R in 1,2,5,20, x<=3000")
# zeta(7/4) < 2
z=sum(n**-1.75 for n in range(1,10**6))+ (10**6)**-0.75/0.75
print("zeta(7/4)~%.6f"%z, "terms",[round(n**-1.75,4) for n in range(2,6)], "int_5 %.4f"%(5**-0.75/0.75))

# ANS-022A Theorem 1, both sequences.
# A384336 (1-based): N - 3 <= 8 L^2 H^2, H over a(1..N), L = 1 + floor(log2 max a(1..N+1)).
# A124056 (0-based F(0)=1, F(n+1) = #{j <= n : F(j) | F(n)}): N <= 8 L^2 H^2, H over F(0..N), M over F(0..N+1).
f=[1]; occ=defaultdict(int)
for n in range(NMAX+1):
    occ[f[n]]+=1; f.append(sum(occ[d] for d in divs(f[n])))
for N in (5,10,100,1000,10000,100000,NMAX):
    H=sum(1/a[t] for t in range(1,N+1)); M=max(a[1:N+2]); L=M.bit_length()
    if not N-3 <= 8*L*L*H*H: print("THM1 VIOLATION A384336",N); bad+=1
    H=sum(1/f[t] for t in range(0,N+1)); M=max(f[0:N+2]); L=M.bit_length()
    if not N <= 8*L*L*H*H: print("THM1 VIOLATION A124056",N); bad+=1
print("Theorem 1 checked for both sequences at N in 5,10,...,%d"%NMAX)
print("BAD" if bad else "ALL OK")
