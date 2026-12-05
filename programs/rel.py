# Usage: python3 rel.py N
#   counting sequences for the relations <=, <, divisibility, proper divisibility (notes/02 §1, rejected models).
#
# Counting sequences a(n+1) = #{j <= n : a(j) R a(n)} for several relations R; a(0)=1 (or seed).
import sys
from collections import Counter
def run(rel,N,seed=(1,)):
    a=list(seed)
    for n in range(len(a)-1,N):
        x=a[n]; a.append(sum(1 for y in a if rel(y,x)))
    return a
rels={
 'le':lambda y,x: y<=x, 'lt':lambda y,x: y<x,
 'div':lambda y,x: x%y==0 if y else False, 'pdiv':lambda y,x: (x%y==0 and y!=x) if y else False,
}
N=int(sys.argv[1])
for name,r in rels.items():
    for seed in [(1,),(1,2)]:
        a=run(r,N,seed); s=set(a); mex=1
        while mex in s: mex+=1
        c=Counter(a)
        print(name,seed,'max',max(a),'mex',mex,'distinct',len(s),'top counts',c.most_common(4),'tail',a[-8:])
