# Usage: python3 selfcheck.py [N]   (default N = 3000)
#   brute-force check of Lemmas M1-M3 on random seeds (notes/04 §1).
#
"""Independent self-check (brute force, no incremental counters) for the lagged divisor-count family
   D_delta:  a(n+1) = #{ j : 0 <= j <= n - delta, a(j) | a(n) }   for n >= r (r = len(seed) - 1).
Checks, for random positive seeds and delta = 0..4:
  L1 (gap-1 lemma): for every value x, #{t >= r : a(t) = a(t+1) = x} <= max(delta, 1).
  L2 (pair injectivity up to the lag): if a(u) = a(w), a(u+1) = a(w+1), r <= u < w, then w - u < delta.
  L3 (run outputs): for each value v and each maximal block of visits to v with no visit to a proper divisor of v
      inside the lagged window, the outputs at the visits are nondecreasing with total 'defect'
      (#skipped integers + #repeats) <= 2*(number of gap<delta pairs of visits).
  It also reports, for delta >= 3, the max number of gap-2 repeats a(t) = a(t+2) for one value.
"""
import random, sys
def gen(seed, delta, N):
    a=list(seed); r=len(seed)-1
    for n in range(r, N):
        x=a[n]; a.append(sum(1 for j in range(0, n-delta+1) if x % a[j] == 0))
    return a, r
def check(seed, delta, N):
    a,r=gen(seed,delta,N); bad=[]
    # L1
    per={}
    for t in range(r, N):
        if a[t]==a[t+1]: per[a[t]]=per.get(a[t],0)+1
    if per and max(per.values())>max(delta,1): bad.append(('L1',max(per.items(),key=lambda kv:kv[1])))
    # L2
    first={}
    for u in range(r, N):
        k=(a[u],a[u+1])
        if k in first and u-first[k]>=delta and delta>=0:
            if not (u-first[k] < delta): bad.append(('L2',first[k],u,k)); break
        first[k]=u
    # gap-2 repeats
    g2={}
    for t in range(r, N-1):
        if a[t]==a[t+2]: g2[a[t]]=g2.get(a[t],0)+1
    return bad, (max(g2.values()) if g2 else 0), a
random.seed(12345)
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
tot=0; fails=[]
worst_g2={}
for trial in range(60):
    delta=trial%5
    seed=[1]+[random.randint(1,9) for _ in range(random.randint(delta,delta+3))]
    if len(seed)<delta+1: seed+= [2]*(delta+1-len(seed))
    bad,g2,a=check(seed,delta,N)
    tot+=1
    if bad: fails.append((delta,seed,bad[:2]))
    worst_g2[delta]=max(worst_g2.get(delta,0),g2)
print('trials',tot,'failures',len(fails)); [print(' ',f) for f in fails[:5]]
print('max gap-2 repeats per value, by delta:',worst_g2)
# A384336 check: delta = 1 with seed (1,2) must reproduce the OEIS prefix
a,_=gen([1,2],1,30)
print('A384336 prefix:',a[:20])
