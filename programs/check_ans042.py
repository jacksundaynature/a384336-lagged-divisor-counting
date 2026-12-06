#!/usr/bin/env python3
"""Independent numerical checks for the referee report ANS-042 (of ANS-043A).

Written from the definitions only (not from the author's code).
A384336: a(1)=1, a(2)=2, a(t+1) = sum_{d | a(t)} C_t(d) - 1, C_t(x) = #{j <= t : a(j) = x}  (1-based).

At each horizon N in HORIZONS, with C = C_N, F(y) = sum_{d|y} C(d), H = sum C(n)/n, A(Q) = sum_{n<=Q} C(n),
J = max C, M = max_{j<=N+1} a(j), T = max_{n<=N} tau(n), G_K = {n : Omega(n) <= K}, H_K = sum_{n in G_K} C(n)/n:

 L1   (2) for B = [1,Q] and B = 3N (exact identity); (3) for the same B; (4) for every n >= 3;
      strict increase of the outputs at successive visits to each source.
 L2   (6) sum_{y<=X, y in G_K} F(y) <= sum_d C(d) floor(X/d) <= X H_K for X on a grid and every K in KS.
 L3   for every visited x, every K in KS and every Q on a grid: the three groups of first successors are formed
      explicitly; checks: y_t distinct, y_t <= X_x = F(x)-1, t+2 <= N, a(t+2) = F_{t+1}(y_t)-1 <= F(y_t)-1,
      #group1 <= b_K(X_x), Q*#group2 < sum F(y) over group 2 <= X_x H_K, #group3 <= A(Q), and (7) itself.
 C4   K* = least K with T * max_{1<=X<=N} b_K(X)/X <= 1/4; then F(x*) <= tau(x*) J, J <= 2A(Q)+6 with
      Q = ceil(4 T H_{K*}), every a(j), 3 <= j <= N+1, is <= tau(a(j-1)) J - 1 <= T J - 1, and (9).
Integer comparisons are exact; comparisons involving H use Fractions.
"""
import sys, math
from fractions import Fraction
import numpy as np

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
HORIZONS = [h for h in (1000, 10000, 100000, 1000000) if h <= NMAX]
if NMAX not in HORIZONS:
    HORIZONS.append(NMAX)
KS = [1, 2, 3, 4, 6]

L = NMAX + 5
spf = np.zeros(L + 1, dtype=np.int64)
for p in range(2, L + 1):
    if spf[p] == 0:
        spf[p::p][spf[p::p] == 0] = p
SP = spf.tolist()

def divisors(x):
    ds = [1]
    while x > 1:
        p = SP[x]; e = 0
        while x % p == 0:
            x //= p; e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds

# generate a(1..NMAX+2) and record, for each t, F_t(a(t)) (inclusive counter)
a = [0, 1, 2]
Cd = {1: 1, 2: 1}
while len(a) - 1 < NMAX + 2:
    x = a[-1]
    nxt = sum(Cd.get(d, 0) for d in divisors(x)) - 1
    a.append(nxt)
    Cd[nxt] = Cd.get(nxt, 0) + 1
for n in range(3, 1002):  # literal definition: number of earlier eligible terms dividing a(n-1)
    assert a[n] == sum(1 for k in range(1, n - 1) if a[n - 1] % a[k] == 0), n
assert a[1:7] == [1, 2, 1, 1, 2, 4]
print("generated a(1..%d); literal definition agrees for n <= 1001" % (NMAX + 2))

# Omega and tau up to L
Om = np.zeros(L + 1, dtype=np.int64)
tau = np.ones(L + 1, dtype=np.int64)
for n in range(2, L + 1):
    p = SP[n]; m = n // p; e = 1
    while m % p == 0:
        m //= p; e += 1
    Om[n] = Om[m] + e
    tau[n] = tau[m] * (e + 1)

A_ = np.array(a, dtype=np.int64)
checks = 0

for N in HORIZONS:
    C = np.bincount(A_[1:N + 1], minlength=N + 2)[:N + 2].astype(np.int64)
    assert A_[1:N + 2].max() <= N + 1
    vis = np.nonzero(C)[0]
    F = np.zeros(N + 2, dtype=np.int64)
    for d in vis.tolist():
        F[d::d] += C[d]
    Hf = sum(Fraction(int(C[d]), int(d)) for d in vis.tolist())
    H = float(Hf)
    M = int(A_[1:N + 2].max())
    J = int(C.max()); xs = int(np.argmax(C))
    T = int(tau[1:N + 1].max())
    U = int(C[3]); V = int(C[4])
    Acum = np.cumsum(C)                       # Acum[Q] = A_N(Q) for Q <= N+1
    def AQ(Q):
        return int(Acum[min(Q, N + 1)])
    # ---- Lemma 1
    pos = np.arange(2, N)                     # 2 <= t <= N-1
    outs = A_[pos + 1]                        # = F_t(a(t)) - 1
    for Q in [2 ** k for k in range(0, 21) if 2 ** k <= N]:
        lhs = AQ(Q) - (1 if 1 <= Q else 0) - (1 if 2 <= Q else 0)
        assert lhs == int((outs <= Q).sum()); checks += 1
    lhs3 = int(C[3::3].sum())
    assert lhs3 == int((outs % 3 == 0).sum()); checks += 1
    # strict increase at repeated visits
    order = np.lexsort((pos, A_[pos]))
    src = A_[pos][order]; o = outs[order]
    same = src[1:] == src[:-1]
    assert np.all(o[1:][same] > o[:-1][same]); checks += int(same.sum())
    # (3) with B = [1,Q]: sum over sources y with c_y > 0 of min(c_y, #(B cap [1, F_N(y)-1]))
    cy = np.bincount(A_[pos], minlength=N + 2)
    ys = np.nonzero(cy)[0]
    for Q in [2 ** k for k in range(0, 21) if 2 ** k <= N]:
        lhs = AQ(Q) - (1 if 1 <= Q else 0) - (1 if 2 <= Q else 0)
        rhs = int(np.minimum(cy[ys], np.minimum(Q, F[ys] - 1)).sum())
        assert lhs <= rhs; checks += 1
    # (4): C(n) <= #{y : c_y > 0, F(y) > n} for n >= 3
    Fs = np.sort(F[ys])
    nn = vis[vis >= 3]
    cnt = len(Fs) - np.searchsorted(Fs, nn, side='right')
    assert np.all(C[nn] <= cnt); checks += len(nn)
    # ---- Lemma 2 and Lemma 3
    t_all = np.arange(2, N - 1)               # 2 <= t <= N-2
    xsrc = A_[t_all]; y = A_[t_all + 1]; z = A_[t_all + 2]
    assert np.all(t_all + 2 <= N)
    Xx = F - 1
    assert np.all(y <= Xx[xsrc]); checks += len(t_all)
    # distinct first successors per source (outputs strictly increase, checked above) -> recheck pairwise
    key = xsrc.astype(np.int64) * (N + 3) + y
    assert len(np.unique(key)) == len(key); checks += 1
    # second successor identity a(t+2) = F_{t+1}(y_t) - 1 <= F_N(y_t) - 1
    assert np.all(z <= F[y] - 1); checks += len(t_all)
    first_order = np.argsort(xsrc, kind='stable')
    xs_sorted = xsrc[first_order]
    bounds = np.searchsorted(xs_sorted, vis, side='left'), np.searchsorted(xs_sorted, vis, side='right')
    Qgrid = sorted(set([2 ** k for k in range(1, 21) if 2 ** k <= 4 * N] + [3, 10, 100, 1000]))
    res_k = {}
    for K in KS:
        inG = Om[:N + 2] <= K
        HK = sum(Fraction(int(C[d]), int(d)) for d in vis.tolist() if Om[d] <= K)
        bK = np.cumsum(~inG[:N + 2])         # b_K(X) = #{1<=n<=X : n not in G} (Omega(0) = 0, so n=0 is in G)
        # Lemma 2 on a grid of X
        FG = np.where(inG, F, 0)
        FGc = np.cumsum(FG)
        for X in sorted(set([1, 2, 3, 7, 10, 50, 100, 999] + [N // k for k in (1, 2, 3, 7, 10, 100)])):
            if X < 1 or X > N + 1:
                continue
            mid = sum(int(C[d]) * (X // int(d)) for d in vis.tolist() if Om[d] <= K)
            assert int(FGc[X]) <= mid and Fraction(mid) <= X * HK; checks += 1
        # Lemma 3: per source x, every Q in grid
        yin = inG[y]
        Fy = F[y]
        g1 = ~yin
        for Q in Qgrid:
            g2 = yin & (Fy > Q)
            g3 = yin & (Fy <= Q)
            assert np.all(z[g3] <= Q - 1) if g3.any() else True
            c1 = np.bincount(xsrc[g1], minlength=N + 2)
            c2 = np.bincount(xsrc[g2], minlength=N + 2)
            s2 = np.bincount(xsrc[g2], weights=Fy[g2], minlength=N + 2)
            c3 = np.bincount(xsrc[g3], minlength=N + 2)
            AQv = AQ(Q)
            X_v = Xx[vis]
            assert np.all(c1[vis] <= bK[np.minimum(X_v, N + 1)]); checks += len(vis)
            assert np.all(c3[vis] <= AQv); checks += len(vis)
            # group 2: Q * c2 < s2 (strict, when c2 > 0) and s2 <= X_x * H_K (exact)
            nz = vis[c2[vis] > 0]
            assert np.all(Q * c2[nz] < s2[nz] + 0.5); checks += len(nz)
            HKf = float(HK)
            tight = nz[s2[nz] > Xx[nz] * HKf * (1 - 1e-9)]
            for v in tight.tolist():
                assert Fraction(int(round(s2[v]))) <= int(Xx[v]) * HK
            assert np.all(s2[nz] <= Xx[nz] * HKf * (1 + 1e-12)); checks += len(nz)
            # (7) in exact arithmetic: C(x) <= 3 + b(X_x) + X_x H_K / Q + A(Q)
            rhs_f = 3 + bK[np.minimum(X_v, N + 1)] + X_v * HKf / Q + AQv
            tight = vis[C[vis] > rhs_f - 1e-6]
            for v in tight.tolist():
                Xv = int(Xx[v])
                assert int(C[v]) <= 3 + int(bK[min(Xv, N + 1)]) + Fraction(Xv) * HK / Q + AQv
            assert np.all(C[vis] <= rhs_f + 1e-6); checks += len(vis)
        res_k[K] = HK
    # ---- Corollary 4 with explicit G
    Kstar = None
    for K in range(1, 64):
        inG = Om[1:N + 1] <= K
        b = np.cumsum(~inG)
        eps = Fraction(0) if b[-1] == 0 else max(Fraction(int(b[i]), i + 1) for i in np.nonzero(b)[0].tolist()
                                                  if i == 0 or b[i] != b[i - 1])
        if T * eps <= Fraction(1, 4):
            Kstar = K; break
    HKs = sum(Fraction(int(C[d]), int(d)) for d in vis.tolist() if Om[d] <= Kstar)
    Q = math.ceil(4 * T * HKs)
    assert int(F[xs]) <= int(tau[xs]) * J; checks += 1
    assert J <= 2 * AQ(Q) + 6; checks += 1
    j = np.arange(3, N + 2)
    assert np.all(A_[j] <= tau[A_[j - 1]] * J - 1); checks += len(j)
    assert M <= T * J; checks += 1
    rhs9 = 8 * T * T * HKs * Hf + 2 * T * Hf + 6 * T
    assert M <= rhs9 <= 16 * T * T * HKs * Hf; checks += 1
    print("N=%d U=%d V=%d M=%d J=%d x*=%d T=%d H=%.4f K*=%d H_K*=%.4f Q=%d A(Q)=%d TJ=%d "
          "16T^2H_K*H=%.4g  M/U^3=%.4g  log M/log U=%.4f  H_K/U: %s" %
          (N, U, V, M, J, xs, T, H, Kstar, float(HKs), Q, AQ(Q), T * J, float(16 * T * T * HKs * Hf),
           M / U ** 3, math.log(M) / math.log(U),
           " ".join("K%d=%.3f" % (K, float(res_k[K]) / U) for K in KS)))
print("all assertions passed; %d individual checks" % checks)
