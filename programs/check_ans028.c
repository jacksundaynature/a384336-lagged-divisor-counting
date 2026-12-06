/* Independent checks for the referee report ANS-028 (of ANS-025A/B). Written from the definitions only.
 *
 * Usage: cc -O2 -o check_ans028 check_ans028.c && ./check_ans028 [N]     (default N = 1000000)
 *
 * A384336 (1-based): a(1)=1, a(2)=2, a(t+1) = sum_{d|a(t)} C_t(d) - 1 = #{j <= t-1 : a(j) | a(t)}.
 * A124056 (1-based): b(1)=1, b(t+1) = #{j <= t : b(j) | b(t)}.
 *  (1) ANS-025A Theorem 1: 2a(t+1) <= t + tau(a(t))^2 for 2 <= t <= N (slack statistics, equality cases).
 *  (2) The parent analogue 2b(t+1) <= t + 1 + tau(b(t))^2 for 1 <= t <= N; also reports whether the sharper
 *      2b(t+1) <= t + tau(b(t))^2 fails.
 *  (3) ANS-025A (20) at every pair of consecutive visits (u, v) of a value y (u >= 2):
 *      2(a(v+1) - a(u+1)) <= v - u + tau(y)^2 + 1, and on random intervals (a, b] and values y.
 *  (4) ANS-025B (10): for consecutive visits u < v of y >= 3 with u >= 6:
 *      a(v+1) - a(u+1) = 1 + #{u < s < v : 3 <= a(s) < y, a(s) | y}, counted directly (each event at s
 *      increments a window counter at every proper multiple of a(s) up to M).
 *  (5) ANS-025A (17)/(5): the predecessor x of every occurrence of 3 at positions >= 8 has C(x) = 1 and no
 *      visited proper nontrivial divisor; count of composite ones.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int *spf;
static int tau(int x) {
  int r = 1;
  while (x > 1) { int p = spf[x], e = 0; while (x % p == 0) { x /= p; e++; } r *= e + 1; }
  return r;
}
static int divs(int x, int *out) {
  int n = 1; out[0] = 1;
  while (x > 1) {
    int p = spf[x], e = 0; while (x % p == 0) { x /= p; e++; }
    int m = n, pk = 1;
    for (int k = 1; k <= e; k++) { pk *= p; for (int i = 0; i < m; i++) out[n++] = out[i] * pk; }
  }
  return n;
}
static unsigned long long rng = 88172645463325252ULL;
static unsigned long long xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 1000000;
  long V = N + 10;
  spf = malloc(sizeof(int) * (V + 1));
  for (long i = 0; i <= V; i++) spf[i] = (int)i;
  for (long p = 2; p * p <= V; p++) if (spf[p] == p) for (long k = p * p; k <= V; k += p) if (spf[k] == k) spf[k] = (int)p;
  int dv[20000];
  long fails = 0;
  /* ---------- A384336 ---------- */
  int *a = calloc(N + 3, sizeof(int)); int *C = calloc(V + 1, sizeof(int));
  a[1] = 1; a[2] = 2; C[1] = 1; C[2] = 1;
  for (long t = 2; t <= N + 1; t++) {
    int n = divs(a[t], dv); long s = 0; for (int i = 0; i < n; i++) s += C[dv[i]];
    a[t + 1] = (int)(s - 1); C[a[t + 1]]++;
  }
  /* direct check of the definition for t+1 <= 3000 */
  for (long n = 3; n <= 3000; n++) { long c = 0; for (long k = 1; k <= n - 2; k++) if (a[n - 1] % a[k] == 0) c++; if (c != a[n]) { printf("definition mismatch at %ld\n", n); fails++; } }
  long M = 0; for (long t = 1; t <= N + 1; t++) if (a[t] > M) M = a[t];
  /* (1) Theorem 1 */
  long minslack = 1L << 60, eq = 0, maxT = 0; long argmin = 0;
  for (long t = 2; t <= N; t++) {
    long k = tau(a[t]); if (k > maxT) maxT = k;
    long slack = t + k * k - 2L * a[t + 1];
    if (slack < 0) { if (fails < 20) printf("Thm1 FAIL t=%ld\n", t); fails++; }
    if (slack < minslack) { minslack = slack; argmin = t; }
    if (slack == 0) eq++;
  }
  printf("A384336 N=%ld M=%ld T=%ld: Theorem 1 holds for 2<=t<=N; min slack %ld at t=%ld (a(t)=%d, a(t+1)=%d), equality cases %ld; 2M=%ld <= N+T^2=%ld: %s\n",
         N, M, maxT, minslack, argmin, a[argmin], a[argmin + 1], eq, 2 * M, N + maxT * maxT, 2 * M <= N + maxT * maxT ? "yes" : "NO");
  /* min slack restricted to late t, relative */
  { double best = 1e9; long bt = 0; for (long t = 1000; t <= N; t++) { double r = (double)(2L * a[t + 1]) / (double)(t + (long)tau(a[t]) * tau(a[t])); if (1 - r < best) { best = 1 - r; bt = t; } }
    printf("  max over t>=1000 of 2a(t+1)/(t+tau^2) = %.6f at t=%ld\n", 1 - best, bt); }
  /* (3) consecutive visits, (4) window identity */
  int *last = calloc(V + 1, sizeof(int)); int *win = calloc(M + 1, sizeof(int));
  long nwin = 0, n20 = 0; double worst20 = -1e18;
  for (long s = 1; s <= N; s++) {
    int d = a[s];
    if (last[d]) {
      long u = last[d];
      if (u >= 2) { long k = tau(d); long lhs = 2L * (a[s + 1] - a[u + 1]), rhs = (s - u) + k * k + 1; n20++;
        if (lhs > rhs) { if (fails < 20) printf("(20) FAIL u=%ld v=%ld\n", u, s); fails++; }
        if ((double)(lhs - rhs) > worst20) worst20 = (double)(lhs - rhs); }
      if (u >= 6 && d >= 3) { nwin++; if (a[s + 1] - a[u + 1] != 1 + win[d]) { if (fails < 20) printf("(10) FAIL y=%d u=%ld v=%ld\n", d, u, s); fails++; } }
    }
    win[d] = 0; last[d] = (int)s;
    if (d >= 3) for (long y = 2L * d; y <= M; y += d) win[y]++;
  }
  printf("  (20) at %ld consecutive-visit pairs: OK (max lhs-rhs = %.0f); (10) at %ld windows with u>=6, y>=3: exact\n", n20, worst20, nwin);
  /* random intervals for (20) */
  long nr = 0;
  for (int it = 0; it < 20000; it++) {
    long A0 = 1 + xr() % (N - 1); long len = 1 + xr() % 20000; if (A0 + len > N) len = N - A0; if (len < 1) continue;
    int y = (it % 2) ? a[1 + xr() % N] : (int)(1 + xr() % 200);
    long k = tau(y), cnt = 0; for (long j = A0 + 1; j <= A0 + len; j++) if (y % a[j] == 0) cnt++;
    nr++; if (2 * cnt > len + k * k + 1) { if (fails < 20) printf("(20) random FAIL a=%ld b=%ld y=%d\n", A0, A0 + len, y); fails++; }
  }
  printf("  (20) on %ld random intervals (a,b], a>=1, y random value or random <=200: OK\n", nr);
  /* (5) predecessors of 3 */
  memset(C, 0, sizeof(int) * (V + 1));
  long n3 = 0, comp = 0, badpred = 0;
  for (long t = 1; t <= N; t++) {
    C[a[t]]++;
    if (t >= 7 && a[t + 1] == 3) { /* source x = a(t), output 3 */
      int x = a[t]; n3++;
      int n = divs(x, dv); long p = 0; for (int i = 0; i < n; i++) if (dv[i] > 1 && dv[i] < x) p += C[dv[i]];
      if (C[x] != 1 || p != 0 || x % 2 == 0) badpred++;
      if (spf[x] != x) comp++;
    }
  }
  printf("  predecessors of 3 (sources at t>=7, t<=N): %ld, all with C_t(x)=1, x odd, no visited proper divisor >1: %s; composite: %ld\n",
         n3, badpred ? "NO" : "yes", comp);
  if (badpred) fails++;
  /* ---------- A124056 ---------- */
  int *b = calloc(N + 3, sizeof(int)); memset(C, 0, sizeof(int) * (V + 1));
  b[1] = 1; C[1] = 1;
  for (long t = 1; t <= N + 1; t++) {
    int n = divs(b[t], dv); long s = 0; for (int i = 0; i < n; i++) s += C[dv[i]];
    b[t + 1] = (int)s; C[b[t + 1]]++;
  }
  for (long n = 2; n <= 3000; n++) { long c = 0; for (long k = 1; k <= n - 1; k++) if (b[n - 1] % b[k] == 0) c++; if (c != b[n]) { printf("parent definition mismatch at %ld\n", n); fails++; } }
  long pminslack = 1L << 60, pmint = 0, sharpfail = 0, firstsharp = 0, pM = 0, pT = 0;
  for (long t = 1; t <= N; t++) {
    long k = tau(b[t]); if (k > pT) pT = k; if (b[t + 1] > pM) pM = b[t + 1];
    long slack = t + 1 + k * k - 2L * b[t + 1];
    if (slack < 0) { if (fails < 20) printf("parent FAIL t=%ld\n", t); fails++; }
    if (slack < pminslack) { pminslack = slack; pmint = t; }
    if (slack == 0) { sharpfail++; if (!firstsharp) firstsharp = t; }
  }
  printf("A124056 N=%ld M=%ld T=%ld: 2b(t+1) <= t+1+tau(b(t))^2 holds for 1<=t<=N; min slack %ld at t=%ld (b(t)=%d, b(t+1)=%d); the sharper form without +1 fails at %ld t (first t=%ld)\n",
         N, pM, pT, pminslack, pmint, b[pmint], b[pmint + 1], sharpfail, firstsharp);
  if (firstsharp) printf("  first equality case: t=%ld, b(t)=%d, b(t+1)=%d, tau=%d, b(1..%ld)=", firstsharp, b[firstsharp], b[firstsharp + 1], tau(b[firstsharp]), firstsharp + 1);
  if (firstsharp) { for (long j = 1; j <= firstsharp + 1 && j <= 12; j++) printf("%d ", b[j]); printf("\n"); }
  printf(fails ? "FAILURES: %ld\n" : "ALL OK\n", fails);
  return fails != 0;
}
