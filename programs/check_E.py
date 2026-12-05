# Usage: python3 check_E.py [N]   (default N = 200000)
#   brute-force check of Lemmas E1, E2 and the emitter corollary for A384336 (notes/06 §4).
#
"""Independent brute-force check (N small) of Lemmas E1, E2 and Prop E5(d) for A384336 (D_1, seed 1, 2).
E1: two visits i < i' of the same value v (i >= 2) have a(i'+1) >= a(i+1) + 1.
E2: for v in {3,4,5,7,11,13} (values with no proper divisor >= 3 that keeps recurring in the data), after the last
    visit of a proper divisor d >= 3 of v (none for primes/4), consecutive visits output consecutive integers.
E5(d): for v in {6,9,12,15}, the number of skipped integers between consecutive outputs equals the number of visits
    of proper divisors d >= 3 of v strictly between the two visits (exact identity)."""
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 200000
from collections import defaultdict
a=[1,2]; cnt=defaultdict(int); cnt[1]+=1
divs_cache={}
def divisors(x):
    if x in divs_cache: return divs_cache[x]
    d=[t for t in range(1,int(x**0.5)+1) if x%t==0]; d=sorted(set(d+[x//t for t in d])); divs_cache[x]=d; return d
for n in range(1,N):
    x=a[n]; a.append(sum(cnt[d] for d in divisors(x))); cnt[a[n]]+=1
pos=defaultdict(list)
for i in range(2,N): pos[a[i]].append(i)
bad=0
for v,ts in pos.items():
    for i,j in zip(ts,ts[1:]):
        if a[j+1] < a[i+1]+1: bad+=1
print('E1 violations:',bad)
for v in (3,4,5,7,11,13):
    ts=pos[v]; prop=[d for d in divisors(v) if 3<=d<v]
    lastprop=max([i for d in prop for i in pos[d]],default=0)
    t2=[t for t in ts if t>lastprop]
    nonc=sum(1 for i,j in zip(t2,t2[1:]) if a[j+1]!=a[i+1]+1)
    print('E2 v=%d visits after last proper-divisor visit: %d, non-consecutive steps: %d'%(v,len(t2),nonc))
for v in (6,9,12,15):
    ts=pos[v]; prop=set(d for d in divisors(v) if 3<=d<v); mism=0
    allprop=sorted(i for d in prop for i in pos[d])
    import bisect
    for i,j in zip(ts,ts[1:]):
        k=bisect.bisect_left(allprop,j)-bisect.bisect_right(allprop,i)   # proper-divisor visits in (i, j)
        # visits in [i, j-1] counted: indices j' with i <= j' <= j-1 ; index i itself is v (not proper)
        if a[j+1]-a[i+1]-1 != k: mism+=1
    print('E5(d) v=%d: pairs %d, identity mismatches %d'%(v,len(ts)-1,mism))
