# Usage: python3 check_W.py [N]   (default N = 200000; 100000 and 400000 were used)
#   brute-force checks S0-S2 of notes/06 §6.10.
#
"""Independent brute-force checks (no spf sieve; divisors by trial division) of the deterministic cores of the
lemmas of notes/06 §6 (the W_r world), for A384336 with a(0)=1, a(1)=2, a(i+1) = #{j < i : a(j) | a(i)}.

S0 (sweep identity, all values x >= 3 visited at least twice):
   y_1 = 3 + 2[2|x] + Q_first(x), where Q_first(x) = #{j < t_first : a(j) >= 3, a(j) | x};
   the outputs of x are strictly increasing and miss exactly g(x) integers of [y_1, y_last], where g(x) is the number
   of visits of proper divisors d >= 3 of x strictly between the first and the last visit of x.
S1 (finite-time slot lemma): for B = 0..12, with p_1 < ... < p_{B+1} the first B+1 primes > B+5,
   #{x >= 3 : Pi_N(x) <= B and y_last(x) >= p_{B+1}} <= sum_i occ_N(p_i), where Pi_N(x) = visits by time N of
   proper divisors d >= 3 of x. Moreover each such x outputs at least one p_i (checked directly).
S2 (small successors come from poor values): for V = 3..30,
   sum_{3<=y<=V} occ(y) <= 5 + (V-2) * #{x : Q_first(x) + 3 + 2[2|x] <= V}.
S3 (successor formula used in A_k): a(i+1) = 3 + 2[2|x] + sum_{d | x, d >= 3} c_i(d) for i >= 5.
"""
import sys
from collections import defaultdict
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000

def divisors(x, cache={}):
    if x in cache: return cache[x]
    small = [t for t in range(1, int(x ** 0.5) + 1) if x % t == 0]
    d = sorted(set(small + [x // t for t in small])); cache[x] = d; return d

def isprime(n):
    return n > 1 and all(n % t for t in range(2, int(n ** 0.5) + 1))

a = [1, 2]
seen = defaultdict(int)          # counts of a(0..i-1) when a(i+1) is computed
seen[1] = 1                      # a(0)
bad_S3 = 0
for i in range(1, N):
    x = a[i]
    v = sum(seen[d] for d in divisors(x))
    if i >= 5:
        alt = 3 + (2 if x % 2 == 0 else 0) + sum(seen[d] for d in divisors(x) if d >= 3)
        if alt != v: bad_S3 += 1
    a.append(v); seen[x] += 1
print('S3 successor-formula mismatches:', bad_S3)

pos = defaultdict(list)
for i in range(N): pos[a[i]].append(i)          # outputs a(i+1) exist for i <= N-1
occ = {v: len(t) for v, t in pos.items()}

# S0
bad_S0 = 0; tested = 0
for x, ts in pos.items():
    if x < 3 or len(ts) < 2: continue
    tested += 1
    outs = [a[i + 1] for i in ts]
    if any(o2 <= o1 for o1, o2 in zip(outs, outs[1:])): bad_S0 += 1; continue
    t0, t1 = ts[0], ts[-1]
    q_first = sum(1 for j in range(t0) if a[j] >= 3 and x % a[j] == 0)
    if outs[0] != 3 + (2 if x % 2 == 0 else 0) + q_first: bad_S0 += 1; continue
    props = [d for d in divisors(x) if 3 <= d < x]
    g = sum(1 for d in props for j in pos.get(d, []) if t0 < j < t1)
    missed = (outs[-1] - outs[0] + 1) - len(outs)
    if missed != g: bad_S0 += 1
print('S0 values tested:', tested, 'violations:', bad_S0)

# S1
for B in range(0, 13):
    ps = []; z = B + 6
    while len(ps) < B + 1:
        if isprime(z): ps.append(z)
        z += 1
    budget = sum(occ.get(p, 0) for p in ps)
    cnt = 0; fail_direct = 0
    for x, ts in pos.items():
        if x < 3: continue
        props = [d for d in divisors(x) if 3 <= d < x]
        Pi = sum(occ.get(d, 0) for d in props)
        if Pi > B: continue
        ylast = a[ts[-1] + 1]
        if ylast >= ps[-1]:
            cnt += 1
            outs = set(a[i + 1] for i in ts)
            if not any(p in outs for p in ps): fail_direct += 1
    print('S1 B=%d primes %s: #x = %d <= budget %d : %s; x not hitting any p_i: %d'
          % (B, ps[0:3] + (['...', ps[-1]] if len(ps) > 3 else []), cnt, budget, cnt <= budget, fail_direct))

# S2
first_counter = {}
for x, ts in pos.items():
    if x >= 3: first_counter[x] = a[ts[0] + 1]
for V in (3, 5, 10, 20, 30):
    lhs = sum(occ.get(y, 0) for y in range(3, V + 1))
    poor = sum(1 for x, c in first_counter.items() if c <= V)
    print('S2 V=%d: sum occ(3..V) = %d <= 5 + (V-2)*#poor = %d : %s' % (V, lhs, 5 + (V - 2) * poor, lhs <= 5 + (V - 2) * poor))
