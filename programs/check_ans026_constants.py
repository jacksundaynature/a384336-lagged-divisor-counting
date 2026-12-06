#!/usr/bin/env python3
"""Constants of ANS-023A §6 and ANS-023B §2-§6, recomputed independently with mpmath (40 digits).

rho: zeta(rho) = 2.  sigma_0: P(s) = 1 (prime zeta).  sigma_4: P(s) - 3^-s = 1.
lambda: Z(s) = zeta(s)(1-2^-s)(1-3^-s) = 2.  beta = rho + 1 - rho/lambda.
Also: the LP and scalar optimizations of ANS-023A §5, §6.3 (exact checks), the table (10) of ANS-023B,
the abscissae (19), and the combinatorial inequality (22) q_kappa(n) <= m(n) kappa (1+kappa)^(k-1).
"""
from mpmath import mp, mpf, zeta, primezeta, findroot, log
from fractions import Fraction
from math import factorial

mp.dps = 40

rho = findroot(lambda s: zeta(s) - 2, 1.73)
s0 = findroot(lambda s: primezeta(s) - 1, 1.4)
s4 = findroot(lambda s: primezeta(s) - mpf(3) ** (-s) - 1, 1.28)
lam = findroot(lambda s: zeta(s) * (1 - mpf(2) ** (-s)) * (1 - mpf(3) ** (-s)) - 2, 1.25)
beta = rho + 1 - rho / lam
print("rho      =", rho)
print("sigma_0  =", s0, " (claimed 1.399433328726330)")
print("sigma_4  =", s4, " (claimed 1.284995673793783)")
print("lambda   =", lam, " (claimed 1.247807208487795)")
print("beta     =", beta, " (claimed 1.343299224305182)")
print("rho+beta =", rho + beta, " (claimed 3.071946463303365)")
print("2 rho    =", 2 * rho)
print("1/(1+rho)=", 1 / (1 + rho), " (claimed 0.366481964289)")
print("1/(2rho) =", 1 / (2 * rho), " (claimed 0.289243512916)")
print("1/rho-1/2=", 1 / rho - mpf(1) / 2, " (claimed 0.0784870258316)")
print("1-rho/2  =", 1 - rho / 2, " (claimed 0.135676380500908)")
print("1/(2 s0) =", 1 / (2 * s0), " (claimed 0.357287474677387)")
print("1-lam/2  =", 1 - lam / 2, " (claimed 0.376096395756102)")
th = 1 / (2 * rho)
print("H_out exponent at theta=1/(2rho): min(beta*th, th/lam+1-1/lam) =", min(beta * th, th / lam + 1 - 1 / lam),
      " (claimed 0.388540586535074)")
print("1/(2beta) =", 1 / (2 * beta))
print("P(rho) =", primezeta(rho), "< 1 :", primezeta(rho) < 1)
# monotonicity of P on (1, 6] (sampled), for uniqueness of the roots
prev = None
for i in range(1, 600):
    s = 1 + mpf(i) / 100
    v = primezeta(s)
    assert prev is None or v < prev
    prev = v
print("P strictly decreasing on the grid 1.01..6.99: OK")
# table (10)
print("table (10): theta, rho*theta, (theta+rho-1)/rho, min")
for t in (1 / (2 * rho), mpf("0.35"), 1 / (1 + rho), mpf("0.4"), mpf("0.5")):
    a1 = rho * t; a2 = (t + rho - 1) / rho
    print("  %.6f %.6f %.6f %.6f" % (t, a1, a2, min(a1, a2)))
# table in §6.2 of ANS-023B
print("ANS-023B §6.2: 1/4, 1/(2+rho)=%.9f, 2/(2+3rho)=%.9f, 1/(2rho)=%.9f" % (1 / (2 + rho), 2 / (2 + 3 * rho), 1 / (2 * rho)))
# (19): abscissa of 1/(1 - l P(s))
for l in (1, 2, 4, 10, 100):
    r = findroot(lambda s: l * primezeta(s) - 1, 1.5 if l < 3 else (2.5 if l < 20 else 6.5))
    print("  (19) l=%3d abscissa %.9f" % (l, r))

# ANS-023A §5: LP (21) -- weak duality certificate (exact) and the feasible point (22)
half = Fraction(1, 2)
for r in range(1, 9):
    s = [half] * r; d = [half] * r; c = [half] * r; h = half
    for i in range(r):
        j = (i + 1) % r
        assert 0 <= d[i] <= s[i] <= 1 and c[i] >= 0 and d[i] + c[i] == 1
        assert 1 - s[i] <= h and d[i] <= s[i] + h - s[j] and c[i] <= d[j]
print("ANS-023A (22) feasible for r = 1..8 (exact); lower bound h >= 1/2 is the 3-line sum argument")
# ANS-023A §6.3: feasible point (36) of (34), exact in the sense of floating check with mp
h, th, mu = mpf(1) / 2, 1 / (2 * rho), 1 / rho
assert h >= mpf(1) / 2 and th <= h <= rho * th + mpf(10) ** -30 and 0 <= th <= mpf(1) / 2
assert 2 * th <= mu + mpf(10) ** -30 and mu <= 1 and mu <= 2 * h and mu + h >= 1
print("ANS-023A (36) feasible for (34): OK")

# ANS-023B (22): q_kappa(n) <= m(n) kappa (1+kappa)^(k-1), exact rationals, n <= 3000, kappa in {1, 3/2, 2, 1/2}
NM = 3000
spf = list(range(NM + 1))
for p in range(2, int(NM ** 0.5) + 1):
    if spf[p] == p:
        for k in range(p * p, NM + 1, p):
            if spf[k] == k:
                spf[k] = p
def fac(n):
    f = {}
    while n > 1:
        p = spf[n]; f[p] = f.get(p, 0) + 1; n //= p
    return f
divs = [[] for _ in range(NM + 1)]
for d in range(1, NM + 1):
    for m in range(2 * d, NM + 1, d):
        divs[m].append(d)
for kap in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(1, 2)):
    q = [Fraction(0)] * (NM + 1); q[1] = Fraction(1)
    for n in range(2, NM + 1):
        q[n] = kap * sum(q[d] for d in divs[n])
        f = fac(n); k = sum(f.values())
        mn = factorial(k)
        for e in f.values():
            mn //= factorial(e)
        assert q[n] <= mn * kap * (1 + kap) ** (k - 1), (kap, n)
        if kap == 1:
            assert q[n] <= 2 ** (k - 1) * mn
print("ANS-023B (22) holds for 2 <= n <= %d, kappa in {1, 3/2, 2, 1/2} (exact)" % NM)
print("ALL OK")
