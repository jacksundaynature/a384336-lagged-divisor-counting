#!/usr/bin/env python3
"""Independent numerical checks for the referee report ANS-026 (of ANS-023A/B).

Written from the definitions only (not from the author's code).

Part A: OEIS A384336, a(1)=1, a(2)=2, a(t+1) = sum_{d | a(t)} C_t(d) - 1, C_t(x) = #{j <= t : a(j) = x}.
  For every 5 <= N <= NMAX: N - 3 <= e*H*G and G <= h_M*H (ANS-023A (4)), with
  H = sum C_N(x)/x, M = max_{t<=N+1} a(t), G = sum_{x<=M} F_N(x)/x, F_N(x) = sum_{d|x} C_N(d).
  G is maintained by the identity G = sum_d C_N(d)/d * h_{floor(M/d)}; at sample N it is recomputed from its
  definition and compared. At sample N also: (6) u*A(u) <= H*G at every u = r_t, the per-source form of (6),
  the layer-cake identity (8) and the telescoping (7); the four-constant discrete version 4HG proved in Lean.
Part B: ANS-023A Proposition 2 words for q = 11, 23, 47 (and 191): (12), (13), (14), (15)/(16), properties 1-5,
  the claimed output lists, the Euler-type traversal, exhaustion times of the k smallest vertices, (18), (19).
"""
import math, sys, bisect
from fractions import Fraction

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
E = math.e

def spf_sieve(n):
    s = list(range(n + 1))
    for p in range(2, int(n ** 0.5) + 1):
        if s[p] == p:
            for k in range(p * p, n + 1, p):
                if s[k] == k:
                    s[k] = p
    return s

SP = spf_sieve(NMAX + 10)

def divisors(x):
    ds = [1]
    while x > 1:
        p = SP[x]; e = 0
        while x % p == 0:
            x //= p; e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds

def gen(n_terms):
    a = [0, 1, 2]  # 1-based
    C = {1: 1, 2: 1}
    while len(a) - 1 < n_terms:
        t = len(a) - 1
        x = a[t]
        nxt = sum(C.get(d, 0) for d in divisors(x)) - 1
        a.append(nxt)
        C[nxt] = C.get(nxt, 0) + 1
    return a

def partA():
    a = gen(NMAX + 1)
    # direct eligible-history check, first 1001 terms
    for n in range(3, 1002):
        assert a[n] == sum(1 for k in range(1, n - 1) if a[n - 1] % a[k] == 0), n
    print("A: recurrence agrees with direct eligible-history counting for n <= 1001")
    assert a[1:7] == [1, 2, 1, 1, 2, 4]
    assert all(a[t] >= 3 for t in range(6, NMAX + 2)), "1 or 2 returns"
    print("A: 1 and 2 do not occur after position 5 (positions <= %d)" % (NMAX + 1))
    # harmonic numbers
    hmax = NMAX + 5
    hn = [0.0] * (hmax + 1)
    for k in range(1, hmax + 1):
        hn[k] = hn[k - 1] + 1.0 / k
    C = {}
    H = 0.0
    M = 0
    G = 0.0
    worst4 = 0.0; worstG = 0.0; worst_e = 0.0; worst4n = 0
    samples = {5, 6, 7, 10, 100, 1000, 10000, 50000, 100000, 150000, NMAX}
    for N in range(1, NMAX + 1):
        v = a[N]
        C[v] = C.get(v, 0) + 1
        H += 1.0 / v
        newM = max(M, a[N + 1], v)
        if newM != M:
            M = newM
            G = sum(c / d * hn[M // d] for d, c in C.items())
        else:
            G += hn[M // v] / v
        if N < 5:
            continue
        lhs = N - 3
        assert lhs <= E * H * G * (1 + 1e-12), N
        assert G <= hn[M] * H * (1 + 1e-12), N
        assert M <= N - 1, N
        worst_e = max(worst_e, lhs / (E * H * G))
        if N in samples:
            # G from its definition
            F = [0] * (M + 1)
            for d, c in C.items():
                for x in range(d, M + 1, d):
                    F[x] += c
            Gdef = sum(F[x] / x for x in range(1, M + 1))
            assert abs(Gdef - G) <= 1e-9 * G, (N, Gdef, G)
            # (2): sum_{x<=Z} F(x) <= Z H for all Z <= M
            s = 0
            for Z in range(1, M + 1):
                s += F[Z]
                assert s <= Z * H * (1 + 1e-12)
            # (6): A(u) <= HG/u, checked at every u = r_t (A is a step function, worst case at these u)
            rs = sorted(a[t + 2] / a[t] for t in range(2, N - 1))
            m = len(rs)
            worst6 = max(rs[i] * (m - i) for i in range(m)) / (H * G)
            assert worst6 <= 1 + 1e-12, N
            # per-source form: for each source x, #{t : a(t)=x, r_t>=u} <= #{y < F(x) : F(y) > u x} for u = r values
            # (checked through its consequence: events with first value x have distinct y, each y < F(x), F(y) > z)
            for t in range(2, N - 1):
                x, y, z = a[t], a[t + 1], a[t + 2]
                assert y < F[x] and (y > M or F[y] > z), (N, t)
            # (7) telescoping and (8) layer cake: sum (1+log r)_+ >= N-3, and equals int_{1/e} A(u) du/u
            w = sum(max(0.0, 1 + math.log(r)) for r in rs)
            logsum = sum(math.log(r) for r in rs)
            assert abs(logsum - math.log(a[N - 1] * a[N] / 2)) < 1e-6 * max(1, N), N
            assert w >= N - 3 - 1e-9, N
            # layer cake as exact integral of the step function A(u)/u from 1/e
            pts = sorted(set([1 / E] + [r for r in rs if r > 1 / E]))
            integ = 0.0
            for i in range(len(pts)):
                lo = pts[i]; hi = pts[i + 1] if i + 1 < len(pts) else None
                if hi is None:
                    break
                cnt = m - bisect.bisect_left(rs, hi)  # A(u) on (lo, hi]
                integ += cnt * math.log(hi / lo)
            assert abs(integ - w) < 1e-6 * max(1.0, w), (N, integ, w)
            print("A: N=%6d M=%6d H=%.6f G=%.4f  (N-3)/(eHG)=%.5f  (N-3)/(e h_M H^2)=%.5f  max u*A(u)/(HG)=%.4f"
                  % (N, M, H, G, lhs / (E * H * G), lhs / (E * hn[M] * H * H), worst6))
    print("A: all 5 <= N <= %d: N-3 <= e*H*G, G <= h_M*H, M <= N-1 hold; max (N-3)/(eHG) = %.5f" % (NMAX, worst_e))

def word(q):
    assert q >= 11 and q % 12 == 11
    r = q + 1
    B = list(range(5, q + 1))
    w = [1, 2, 1, 1, 2, 4, 3, 3, 4, 4]
    for m in B:
        w += [m, 3, m, 4]
    w += [r, q]
    used = {v: 0 for v in B}  # pointer into sorted out-list B
    cur = q
    while used[cur] < len(B):
        nxt = B[used[cur]]
        used[cur] += 1
        w.append(nxt)
        cur = nxt
    return [0] + w  # 1-based

def partB(q, full=True):
    b = word(q)
    n = q - 4
    N = len(b) - 2
    assert N == q * q - 4 * q + 11, (q, N)
    assert b[N + 1] == q
    # Euler: all n^2 edges used
    assert len(b) - 1 == 4 * q - 4 + n * n
    # terminal counts
    C = {}
    for t in range(1, N + 1):
        C[b[t]] = C.get(b[t], 0) + 1
    exp = {1: 3, 2: 2, 4: q - 1, q + 1: 1}
    for x in range(3, q + 1):
        if x != 4:
            exp[x] = q - 2
    assert C == exp, q
    H = sum(Fraction(c, x) for x, c in C.items())
    hq = sum(Fraction(1, j) for j in range(1, q + 1))
    assert H == Fraction(17, 4) + (q - 2) * (hq - Fraction(3, 2)) + Fraction(1, q + 1)
    M = max(b[1:N + 2]); assert M == q + 1
    # (15) and (16)
    def Fterm(x):
        return sum(C.get(d, 0) for d in divisors(x))
    for x in range(1, 4 * (q + 1) + 1):
        f15 = 3 + 2 * (x % 2 == 0) + (q - 2) * sum(1 for d in range(3, q + 1) if x % d == 0) + (x % 4 == 0) + (x % (q + 1) == 0)
        assert Fterm(x) == f15, (q, x)
    for R in range(5, q + 1):
        assert {x for x in range(1, q + 2) if Fterm(x) > R} == set(range(3, q + 2)), (q, R)
    # chronological checks
    Ct = {}
    outs = {}
    pairs = set()
    Hs = [Fraction(0)] * (N + 1)
    Hc = Fraction(0)
    first_bad = None
    for t in range(1, N + 1):
        Ct[b[t]] = Ct.get(b[t], 0) + 1
        Hc += Fraction(1, b[t]); Hs[t] = Hc
        if t >= 2:
            x, y = b[t], b[t + 1]
            Ft = sum(Ct.get(d, 0) for d in divisors(x))
            assert y <= Ft - 1, (q, t)                     # property 2a
            assert y <= t - 1, (q, t)                       # property 2b
            if first_bad is None and y != Ft - 1:
                first_bad = (t, x, y, Ft - 1)
            if outs.get(x) is not None:
                assert y > outs[x][-1], (q, t)              # property 1
            outs.setdefault(x, []).append(y)
            assert (x, y) not in pairs, (q, t)              # property 3 (pair injectivity), hence 4
            pairs.add((x, y))
            if x >= 3 and x != q + 1:
                assert y == Ct[x] + 2, (q, t)               # "b(t+1) = C_t(x) + 2" except the jump from r
    # property 5 at the terminal horizon: sum_{x<=Z} F(x) = sum_d C(d) floor(Z/d) <= Z H
    for Z in range(1, 2 * (q + 1)):
        s1 = sum(Fterm(x) for x in range(1, Z + 1))
        s2 = sum(c * (Z // d) for d, c in C.items())
        assert s1 == s2 and s1 <= Z * H
    assert outs[3] == list(range(3, q + 1)), q
    assert outs[4][:q - 1] == list(range(3, q + 2))[:q - 1] and outs[4][-1] == q + 1, (q, outs[4])
    for m in range(5, q + 1):
        assert outs[m] == [3, 4] + list(range(5, q + 1)), (q, m)
    # exhaustion time of the k smallest vertices (all their in- and out-edges used) vs 2nk - k^2
    start = 10 + 4 * n + 2  # position of the q that starts the traversal
    used_out = {v: 0 for v in range(5, q + 1)}
    used_in = {v: 0 for v in range(5, q + 1)}
    exh = {}
    for t in range(start, N + 1):
        x, y = b[t], b[t + 1]
        used_out[x] += 1; used_in[y] += 1
        e = t - start + 1
        k = 0
        while k < n and used_out[5 + k] == n and used_in[5 + k] == n:
            k += 1
        for kk in range(1, k + 1):
            exh.setdefault(kk, e)
    ok = all(exh[k] == 2 * n * k - k * k for k in range(1, n))
    ratios = {al: float(Hs[int(al * N)] / H) for al in (0.1, 0.25, 0.5)}
    print("B: q=%4d N=%6d (=q^2-4q+11) H=%.6f M=%d, counts (13), H (14), (15), (16), properties 1-5, "
          "output lists: OK; first recurrence mismatch t=%s x=%s out=%s recurrence=%s; exhaustion of k smallest "
          "vertices after exactly 2nk-k^2 traversal edges for all k<n: %s; H_{aN}/H_N: %s"
          % (q, N, float(H), M, first_bad[0], first_bad[1], first_bad[2], first_bad[3], ok,
             {k: round(v, 6) for k, v in ratios.items()}))
    return ok

if __name__ == "__main__":
    for q in (11, 23, 47, 191):
        partB(q)
    partA()
    print("ALL OK")
