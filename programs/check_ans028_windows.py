#!/usr/bin/env python3
"""Checks of ANS-025B on A384336 (written from the definitions, not from the author's code).

Usage: python3 check_ans028_windows.py [N]   (default 10^6)

- Proposition 1: at every source visit t >= 6 (x = a(t) >= 3, j = C_t(x), r = P_t(x)):
  a(t+1) = 5  <=>  (j, r) in {(1,2),(2,1),(3,0)} for odd x, (1,0) for even x; and the two-step table with
  c = C_t(z), r = P_t(z) for z = a(t+1).
- Pending windows (ANS-025B §5-§6): a window of a source y not in {3,4} (y >= 3) opened at a visit u >= 6 whose output
  l = a(u+1) satisfies l + 1 prime >= 5; it closes at the next visit v <= N of y; it is served if some s in (u, v) has
  3 <= a(s) < y, a(s) | y, and is assigned to the first such s. Checks (19): lambda_s <= min(floor(M/d) - 1, s - T),
  T = 6; (20); (21): sum lambda(lambda+1)/2 <= sum of ages <= N R; (15): closed pending <= served + prime outputs.
- (25), (26) for the windows first served by visits of 3.
"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
V = N + 10
spf = list(range(V + 1))
i = 2
while i * i <= V:
    if spf[i] == i:
        for k in range(i * i, V + 1, i):
            if spf[k] == k:
                spf[k] = i
    i += 1
def divisors(x):
    ds = [1]
    while x > 1:
        p = spf[x]; e = 0
        while x % p == 0:
            x //= p; e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds
def isprime(n):
    return n >= 2 and spf[n] == n
a = [0, 1, 2]
C = [0] * (V + 2); C[1] = 1; C[2] = 1
for t in range(2, N + 2):
    s = sum(C[d] for d in divisors(a[t])) - 1
    a.append(s); C[s] += 1
M = max(a[1:N + 2])
# Proposition 1 (one and two steps)
C = [0] * (V + 2)
bad1 = bad2 = n1 = 0
for t in range(1, N + 1):
    C[a[t]] += 1
    x = a[t]
    if t >= 6 and x >= 3:
        j = C[x]; r = sum(C[d] for d in divisors(x) if 3 <= d < x)
        pred = (j, r) in ({(1, 2), (2, 1), (3, 0)} if x % 2 else {(1, 0)})
        n1 += 1
        if pred != (a[t + 1] == 5):
            bad1 += 1
        z = a[t + 1]
        if z >= 3:
            c = C[z]; rz = sum(C[d] for d in divisors(z) if 3 <= d < z)
            pred2 = (c, rz) in ({(0, 2), (1, 1), (2, 0)} if z % 2 else {(0, 0)})
            if pred2 != (a[t + 2] == 5):
                bad2 += 1
print("Prop. 1: %d visits t>=6 checked, one-step mismatches %d, two-step mismatches %d" % (n1, bad1, bad2))
# pending windows
T = 6
open_w = {}          # y -> [creation time u, served time or None]
by_div = {}          # d -> set of y with an open unserved pending window and d | y, 3 <= d < y
lam = {}             # s -> number of windows first served at s
served = closed = created = unserved_prime = 0
ages = 0
sources = set()
for s in range(1, N + 1):
    d = a[s]
    # service: d is a proper divisor event for open unserved windows of multiples of d
    if d >= 3 and d in by_div:
        ys = by_div.pop(d)
        for y in ys:
            w = open_w[y]
            if w[1] is None:
                w[1] = s
                lam[s] = lam.get(s, 0) + 1
                for e in divisors(y):
                    if 3 <= e < y and e != d and e in by_div:
                        by_div[e].discard(y)
    y = d
    if y in open_w:            # closing visit
        u, sv = open_w.pop(y)
        closed += 1
        if sv is not None:
            served += 1; ages += sv - u
        else:
            if not isprime(a[s + 1]):
                print("UNSERVED window not ending in a prime: y=%d u=%d v=%d" % (y, u, s)); sys.exit(1)
            unserved_prime += 1
            for e in divisors(y):
                if 3 <= e < y and e in by_div:
                    by_div[e].discard(y)
    if s >= T and y >= 5 and isprime(a[s + 1] + 1) and a[s + 1] + 1 >= 5:
        open_w[y] = [s, None]; created += 1; sources.add(y)
        for e in divisors(y):
            if 3 <= e < y:
                by_div.setdefault(e, set()).add(y)
# (19)
viol19 = 0
for s, l in lam.items():
    if l > min(M // a[s] - 1, s - T):
        viol19 += 1
tri = sum(l * (l + 1) // 2 for l in lam.values())
J = sum(lam.values())
from collections import Counter
Cn = Counter(a[1:N + 1])
cap20 = sum(c * (M // d - 1) for d, c in Cn.items() if d >= 3)
H = sum(c / d for d, c in Cn.items())
R = len(sources)
print("pending: created %d, closed %d, served %d, unserved (next output prime) %d, open at N %d" %
      (created, closed, served, unserved_prime, len(open_w)))
print("(19) violations: %d; max lambda = %d; (20) J_serv = %d <= sum C(d)(floor(M/d)-1) = %d <= MH = %.0f: %s" %
      (viol19, max(lam.values()), J, cap20, M * H, J <= cap20 <= M * H))
print("(21) sum lambda(lambda+1)/2 = %d <= sum ages (served windows, first service) = %d <= N R = %d: %s" %
      (tri, ages, N * R, tri <= ages <= N * R))
# (25), (26): windows first served at visits of 3
t3 = [s for s in range(1, N + 1) if a[s] == 3]
J3 = 0; viol25 = 0; prev = 0
for s in t3:
    l = lam.get(s, 0); J3 += l
    if l > min(M // 3 - 1, s - max(T - 1, prev) - 1):
        viol25 += 1
    prev = s
print("(25) violations %d; J_3 = %d <= min(N, U(M/3-1)) = %d" % (viol25, J3, min(N, len(t3) * (M // 3 - 1))))
ok = bad1 == 0 and bad2 == 0 and viol19 == 0 and viol25 == 0 and tri <= ages <= N * R and J <= cap20
print("ALL OK" if ok else "FAILURES")
