#!/usr/bin/env python3
"""Checks for ANS-040 (referee of ANS-039): constants rho, gamma, beta, eta_* (mpmath), the exact certificate
J(31/20) < 2, and an unconditional numerical analogue of Lemma 1 on the actual sequence (N = 10^6):
successors of sources y with 3 not dividing y and Omega(y) <= K, compared with V = C_N(4)."""
from mpmath import mp, zeta, findroot, mpf
import sys
mp.dps = 30
rho = findroot(lambda s: zeta(s) - 2, 1.7)
gam = findroot(lambda s: zeta(s) - 3, 1.4)
beta = findroot(lambda s: zeta(s) * (1 - mpf(3) ** (-s)) - 2, 1.5)
s = mpf(29) / 20
print("rho", rho, "gamma", gam, "(rho+gamma)/2", (rho + gam) / 2, "1/(rho+gamma)", 1 / (rho + gam))
print("beta", beta, "eta*", s * (mpf(31) / 20 - beta) / (2 * beta), "1+(rho-1.45)/2", 1 + (rho - s) / 2)
print("J(1.45) =", zeta(s) * (1 - 3 ** (-s)), "< 3;  J(31/20) =", zeta(mpf(31) / 20) * (1 - 3 ** (-mpf(31) / 20)), "< 2")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
V_ = N + 10
spf = list(range(V_ + 1))
i = 2
while i * i <= V_:
    if spf[i] == i:
        for k in range(i * i, V_ + 1, i):
            if spf[k] == k: spf[k] = i
    i += 1
def divs(x):
    ds = [1]
    while x > 1:
        p = spf[x]; e = 0
        while x % p == 0: x //= p; e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds
def Omega(x):
    c = 0
    while x > 1: x //= spf[x]; c += 1
    return c
a = [0, 1, 2]; C = [0] * (V_ + 2); C[1] = 1; C[2] = 1
for t in range(2, N + 1):
    v = sum(C[d] for d in divs(a[t])) - 1
    a.append(v); C[v] += 1
V = C[4]; U = C[3]
for K in (2, 3, 4, 6):
    m = max(a[t + 1] for t in range(10, N) if a[t] % 3 and Omega(a[t]) <= K)
    m3 = max(a[t + 1] for t in range(10, N) if a[t] % 3 == 0 and Omega(a[t]) <= K)
    print("N=%d U=%d V=%d  K=%d: max successor of 3-free sources %d (= %.2f V); of 3-divisible sources %d (= %.2f U)"
          % (N, U, V, K, m, m / V, m3, m3 / U))
