# Usage: python3 toy.py N
#   the toy family M_delta(B) (notes/02 §1, rejected models).
#
# Toy family M_delta(B): a(n+1) = #{ j <= n - delta : a(j) in D(a(n)) }, D(x) = {y : y | x, y <= B} U {x}  (B = 1: D(x) = {1, x}).
import sys
from collections import Counter
def run(delta,B,N):
    a=[1]+[2]*delta
    cnt=Counter(); 
    for j in range(0,1): cnt[a[j]]+=1   # indices <= n - delta for n = delta: index 0
    for n in range(delta,N):
        x=a[n]
        v=cnt[x]+sum(cnt[y] for y in range(1,min(B,x-1)+1) if x%y==0 and y!=x)
        a.append(v)
        idx=n+1-delta
        if idx>=1: cnt[a[idx]]+=1
    return a
for delta in (0,1,2,3):
  for B in (1,2,6):
    N=int(sys.argv[1]); a=run(delta,B,N); s=set(a); mx=max(a)
    miss=[y for y in range(1,mx//2) if y not in s]
    print('delta',delta,'B',B,'max',mx,'#missing below max/2',len(miss),'first',miss[:8],'last',miss[-5:] if miss else '')
