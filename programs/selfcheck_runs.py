# Usage: python3 selfcheck_runs.py [N]   (default N = 1500; imports selfcheck.py from the same folder)
#   brute-force check of Lemma M3 (notes/04 §1).
#
"""Independent check of Lemma M3 (lagged freeze) in D_delta, brute force.
For each value v, split its visits t (t >= r) into maximal runs such that no index in the lag window
(t_first - delta, t_last - delta] carries a proper divisor of v; inside each run, the outputs y_i = a(t_i + 1)
must satisfy: delta <= 1 -> consecutive integers; delta = 2 -> nondecreasing, total number of skipped integers <= 2.
For delta >= 3 the number of skipped integers per run is reported (no claim)."""
import random, sys
from selfcheck import gen
def runs_check(a, r, delta):
    N=len(a)-1; pos={}
    for t in range(r, N): pos.setdefault(a[t],[]).append(t)
    worst=0; viol=[]
    for v,ts in pos.items():
        pdiv=[j for j in range(0,N) if a[j]!=v and v % a[j]==0]   # indices carrying proper divisors
        pd=set(pdiv)
        run=[ts[0]]
        def close(run):
            nonlocal worst
            ys=[a[t+1] for t in run]
            if any(ys[i]<ys[i-1] for i in range(1,len(ys))): viol.append(('decrease',v,run[:4])); return
            skipped=(ys[-1]-ys[0]+1)-len(set(ys))
            if delta<=1 and (ys!=list(range(ys[0],ys[0]+len(ys)))): viol.append(('nonconsec',v,ys[:6]))
            if delta==2 and skipped>2: viol.append(('skips>2',v,skipped))
            worst=max(worst,skipped)
        for t in ts[1:]:
            # does a proper-divisor index lie in (run[0]-delta, t-delta] ?
            if any(j in pd for j in range(run[0]-delta+1, t-delta+1)): close(run); run=[t]
            else: run.append(t)
        close(run)
    return viol, worst
random.seed(7)
N=int(sys.argv[1]) if len(sys.argv)>1 else 1500
summary={}
for trial in range(25):
    delta=trial%5
    seed=[1]+[random.randint(1,9) for _ in range(delta+random.randint(0,2))]
    a,r=gen(seed,delta,N)
    viol,worst=runs_check(a,r,delta)
    s=summary.setdefault(delta,[0,0]); s[0]+=len(viol); s[1]=max(s[1],worst)
    if viol: print('delta',delta,'seed',seed,'violations',viol[:3])
print('per delta: [violations, max skipped integers in one run]:',summary)
