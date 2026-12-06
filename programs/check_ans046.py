#!/usr/bin/env python3
"""Independent check for the referee report ANS-046 (of ANS-049): the unconditional clock inequalities
U_N >= pi(max) - 3, V_N >= pi(median) - 3, Z_N >= pi(min) - 3 (U, V, Z = counts of 3, 4, 5 up to N, 1-based),
and V_N >= pi(min(U_N, Z_N)) - 3, at every horizon 7 <= N <= NMAX. Usage: python3 check_ans046.py [NMAX]."""
import sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
L = NMAX + 5
spf = list(range(L + 1))
for p in range(2, int(L ** 0.5) + 1):
    if spf[p] == p:
        for k in range(p * p, L + 1, p):
            if spf[k] == k: spf[k] = p
pi = [0] * (L + 1)
for n in range(2, L + 1):
    pi[n] = pi[n - 1] + (1 if spf[n] == n else 0)
def divisors(x):
    ds = [1]
    while x > 1:
        p = spf[x]; e = 0
        while x % p == 0: x //= p; e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds
a = [0, 1, 2]; C = {1: 1, 2: 1}
while len(a) - 1 < NMAX:
    nxt = sum(C.get(d, 0) for d in divisors(a[-1])) - 1
    a.append(nxt); C[nxt] = C.get(nxt, 0) + 1
for n in range(3, 1002):
    assert a[n] == sum(1 for k in range(1, n - 1) if a[n - 1] % a[k] == 0)
U = V = Z = 0; checks = 0
for N in range(1, NMAX + 1):
    v = a[N]; U += v == 3; V += v == 4; Z += v == 5
    if N >= 7:
        s = sorted([U, V, Z])
        assert U >= pi[s[2]] - 3 and V >= pi[s[1]] - 3 and Z >= pi[s[0]] - 3, N
        assert V >= pi[min(U, Z)] - 3, N
        checks += 4
print("N=%d U=%d V=%d Z=%d; all %d inequality checks passed" % (NMAX, U, V, Z, checks))
