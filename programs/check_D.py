# Usage: python3 check_D.py [N]   (default N = 200000; 100000 and 300000 were used)
#   independent brute-force checks of notes/07_density.md §5, for both sequences.
#
"""Independent checks for notes/07_density.md (trial-division divisors; no sieve; written separately from dflow.c).
For delta in {0 (A124056), 1 (A384336)}:
 (a) window pass identity: for every value v <= W visited in the window (T, N], T = N//2, the integers of the counter
     interval (c_T(v), c_N(v)] (shifted by -delta) are exactly the own outputs of v in the window plus one integer per
     proper-divisor (>1) visit in the window; hence #{low in J} <= P(v) + x(v) for Phi = {Omega <= 2}.
 (b) prime emitters: the outputs of every prime p are exactly the consecutive integers [c0, c0 + m(p) - 1],
     c0 = 3 in both (occ(1) = 2 for delta 0).
 (c) the low-output share of prime-predecessors versus the density of Omega<=2 integers in [c0, c0+m-1].
 (d) Omega-independence of visit counts (cross-check of dflow's profile on one bin)."""
import sys
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000

def divisors(x, cache={}):
    if x in cache: return cache[x]
    s = [t for t in range(1, int(x ** 0.5) + 1) if x % t == 0]
    d = sorted(set(s + [x // t for t in s])); cache[x] = d; return d

def Omega(x):
    o = 0; t = 2
    while t * t <= x:
        while x % t == 0: x //= t; o += 1
        t += 1
    return o + (1 if x > 1 else 0)

for delta in (0, 1):
    a = [1] if delta == 0 else [1, 2]
    cnt = defaultdict(int)
    if delta == 1: cnt[1] = 1
    start = 0 if delta == 0 else 1
    # cnt_at[t] not stored; we record counter snapshots for the window check by replay
    for n in range(start, N):
        x = a[n]
        if delta == 0: cnt[x] += 1
        a.append(sum(cnt[d] for d in divisors(x)))
        if delta == 1: cnt[x] += 1
    pos = defaultdict(list)
    for i in range(N): pos[a[i]].append(i)
    # (b)
    c0 = 3  # occ(1) = 2 (delta 0); 1 thrice minus lag (delta 1)
    bad_b = 0; nprimes = 0
    for v, ts in pos.items():
        if v >= 2 and Omega(v) == 1 and (delta == 0 or v > 2):
            nprimes += 1
            outs = [a[i + 1] for i in ts]
            if outs != list(range(c0, c0 + len(outs))): bad_b += 1
    print('delta=%d (b) primes tested %d, non-consecutive/initial-segment violations %d' % (delta, nprimes, bad_b))
    # (a) window identity; counters: c_t(v) = #{j <= t : a(j) | v} (delta 0) ; own output at t is c_t(v) - delta... use direct definitions
    T = N // 2; Nw = N - 1
    def c(t, v):  # number of j <= t with a(j) | v
        return sum(1 for d in divisors(v) for j in pos.get(d, []) if j <= t)
    bad_a = 0; tested = 0; lowJ = 0; Psum = 0; xsum = 0
    vals = [v for v, ts in pos.items() if v >= 2 and any(T < t <= Nw for t in ts)]
    for v in vals[:3000]:
        tested += 1
        J = set(range(c(T, v) + 1 - delta, c(Nw, v) + 1 - delta))
        own = [a[t + 1] for t in pos[v] if T < t <= Nw]
        props = [d for d in divisors(v) if 1 < d < v]
        P = sum(1 for d in props for t in pos.get(d, []) if T < t <= Nw)
        if len(J) != len(own) + P or not set(own) <= J: bad_a += 1; continue
        low = sum(1 for y in J if Omega(y) <= 2); x = sum(1 for y in own if Omega(y) <= 2)
        if low > P + x: bad_a += 1
        lowJ += low; Psum += P; xsum += x
    print('delta=%d (a) values tested %d, violations %d (sum low-in-J %d <= sum P + x = %d)' % (delta, tested, bad_a, lowJ, Psum + xsum))
    # (c)
    tot = 0; lowo = 0; dens = 0.0
    for v, ts in pos.items():
        if v >= 3 and Omega(v) == 1:
            outs = [a[i + 1] for i in ts]; tot += len(outs); lowo += sum(1 for y in outs if Omega(y) <= 2)
    print('delta=%d (c) outputs of primes: %d, share Omega<=2: %.3f' % (delta, tot, lowo / max(tot, 1)))
    # (d)
    A = 1 << 10; s = defaultdict(float); k = defaultdict(int)
    for y in range(A, 2 * A):
        o = min(Omega(y), 4); s[o] += len(pos.get(y, [])); k[o] += 1
    m = sum(s.values()) / sum(k.values())
    print('delta=%d (d) bin 2^10 mean occ %.1f, rel by Omega: %s' % (delta, m, ' '.join('%d:%.3f' % (o, s[o] / k[o] / m) for o in sorted(k))))
