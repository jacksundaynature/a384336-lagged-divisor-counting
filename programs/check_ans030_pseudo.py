#!/usr/bin/env python3
"""Light check of the two constructions of ANS-027B (Proposition 1 and Proposition 3), built from their description.
Checks: outputs <= F_t(source) - 1 and <= t - 1; exact output F_t - 1 at sources that are primes or 4 (level E_0);
strictly increasing outputs per source; distinct ordered pairs (t >= 2); no 5 after the cutoff; the stated N, U, V, M, H.
"""
from fractions import Fraction
def divisors(x): return [d for d in range(1, x + 1) if x % d == 0]
def isprime(n): return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def check(w, T):
    b = [0] + w; N = len(b) - 2
    C = {}; outs = {}; pairs = set(); exact_ok = True; env_ok = True; inc_ok = True; pair_ok = True
    for t in range(1, N + 1):
        C[b[t]] = C.get(b[t], 0) + 1
        if t >= 2:
            x, y = b[t], b[t + 1]; F = sum(C.get(d, 0) for d in divisors(x))
            if y > F - 1 or y > t - 1: env_ok = False
            if (isprime(x) or x == 4) and y != F - 1: exact_ok = False
            if x in outs and y <= outs[x]: inc_ok = False
            outs[x] = y
            if (x, y) in pairs: pair_ok = False
            pairs.add((x, y))
    no5 = all(b[t] != 5 for t in range(T + 1, N + 2))
    H = sum(Fraction(c, x) for x, c in C.items())
    return dict(N=N, U=C.get(3, 0), V=C.get(4, 0), M=max(b[1:N + 2]), H=round(float(H), 6),
                envelope=env_ok, exactE0=exact_ok, increasing=inc_ok, pairs=pair_ok, no5=no5)
for q in (16, 64, 256):
    w = [1, 2, 1, 1, 2, 4, 5, 3, 3, 4, 6, 1, 3, 6, 7, 4]
    for m in range(8, q + 1): w += [m, 4]
    print("Prop1 q=%d" % q, check(w, 16))
for q in (23, 47, 95, 191):
    B = list(range(12, q - 10, 12))
    w = [1, 2, 1, 1, 2, 4, 5, 3, 3, 4, 6, 3, 5, 4]
    for m in range(7, q + 1): w += [m, 3, m - 1, 4]
    w += [q + 1, max(B)]
    used = {v: 0 for v in B}; cur = max(B)
    while used[cur] < len(B):
        nx = B[used[cur]]; used[cur] += 1; w.append(nx); cur = nx
    print("Prop3 q=%d" % q, check(w, 14))
