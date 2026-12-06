# Referee report on ANS-033A §2 (Proposition 1 and Theorem 2: the cubic clock bound)

Referee: Claude (Anthropic), an AI system; the reports refereed here were written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06. Labels as in ANS-026/028/030/032. W_2 = "5 occurs finitely often".
Indexing 1-based; U_t = C_t(3), V_t = C_t(4), M_t = max_{j ≤ t+1} a(j).

## Verdict

| Item | Verdict |
|---|---|
| (5) characterization of predecessors of 3 | **CORRECT** (unconditional, elementary) |
| (6) P⁻(x) > u + 2 and x > (u+2)^{Ω(x)} at late composite events | **CORRECT** (unconditional for late events) |
| Ω(x) ≤ 3 | **CORRECT given** M_t ≤ U_t^{2ρ+o(1)} (ANS-022A (5), a statement for every large horizon, so it applies at time t) |
| Rank-two fresh x are nonclosed, and there are O(M_N^{1/4}) of them | **CORRECT** (via ANS-029B (9), re-derived below) |
| Proposition 1, (3), (4) | **CORRECT given** the inputs listed in §3 |
| (9), (10), Theorem 2: M_N ≥ U_N³(1 − O(1/log U_N)), U_N ≤ (N/2)^{1/3} + O(N^{1/3}/log N) | **CORRECT given** the same inputs |

No WRONG, no GAP. The window under W_2 becomes N^{1/(2ρ)−o(1)} ≤ U_N ≤ (N/2)^{1/3}(1 + o(1)); it is **not closed**
(1/(2ρ) = 0.2892 < 1/3).

## 1. The steps

**(1) Predecessors of 3, (5).** If a(t+2) = 3 with source x = a(t+1) ≥ 3: 3 = F_{t+1}(x) − 1 = 2 + C_{t+1}(x) +
Σ_{1<d<x, d|x} C_{t+1}(d) (C(1) = 3; for even x the term C(2) = 2 already gives ≥ 5). So C_{t+1}(x) = 1 and every
proper divisor d > 1 has count 0: x is fresh at t + 1 and no proper nontrivial divisor has occurred by t + 1.
**CORRECT.**

**(2) P⁻(x) > u + 2.** The k-th visit of 3 outputs k + 2 (frozen C(1) = 3). If the supplier y = a(t) were 3, then
x = u + 2 and, if composite, its prime factors are < u + 2 and were already delivered by 3 — contradicting (5); if
y = 4, x = V_t + 4 ≤ u + 2 for large t and the same argument applies. So y ∉ {3, 4}, all u visits of 3 lie at positions
≤ t − 1, and all integers 3, …, u + 2 have occurred by time t. Every prime factor r of x is a proper divisor of x
(x composite), has C_t(r) = 0, hence r > u + 2. So x ≥ (u + 3)^{Ω(x)}. **CORRECT** (for x composite; prime x is the
first visit of a prime, counted separately). Note that the argument bounds the prime factors, not only x.

**(3) Ω(x) ≤ 3.** x = a(t+1) ≤ M_t. ANS-022A (5) states (1 − o(1))U_N² ≤ M_N ≤ U_N^{2ρ+o(1)} as N → ∞ under W_2;
it is a statement for every sufficiently large horizon, so it holds at horizon t with U_t. Since 2ρ = 3.457 < 4,
Ω(x) ≥ 4 would give x > (u + 2)^4 > u^{2ρ+o(1)} for large u. **CORRECT given** ANS-022A (5). Status of that input:
ANS-022A (5) = M ≤ T·H² (ANS-021A §3, refereed CORRECT in ANS-024, unconditional) combined with H ≤ U^{ρ+o(1)}
(ANS-019A (21), refereed in ANS-024 as CORRECT given ANS-019A (14), whose W_2 inputs — prime avoidance outside S and
the non-emitter inversion — come from ANS-007/008/010 and were not re-derived).

**(4) Rank-two fresh x.** If Ω(x) = 2, x = rs or r² with r, s > u + 2, first visit at t + 1, supplied by y ∉ {3, 4}:
an extra (E) arrival, so x is **not closed** (a closed value is visited exactly at A(x), B(x)). Its prime factors
exceed u + 2 → ∞, so they exceed any fixed roughness cutoff P₀ for late events. Distinct events are first visits of
distinct values. So the number of such events up to N is at most #{nonclosed n ≤ M_N : n = rs or r², r, s ≥ P₀}.

ANS-029B (9) (refereed CORRECT in ANS-032; re-derived here as asked):
- A nonclosed large r² has μ(r²) ∈ {4, 5} with count array (0, 0, 1, 2[, 2]) (ANS-027A Lemma 2, refereed CORRECT in
  ANS-030 and re-enumerated by program): its second visit has C(r) = 0 and outputs 2 + 2 + 0 = 4.
- A nonclosed large rs (r < s) has μ(rs) = 6 (ANS-027A Theorem 4, pq part; refereed CORRECT; the step μ ≠ 3 is in
  Lean as `Adjoin.mu_pq_ne3`; the table μ ∈ {2, 3, 6} is paper + program) with array (0, 0, 1, 2, 2, 4): its second
  visit has C(r) = C(s) = 0 and outputs 2 + 2 + 0 = 4.
- In both cases this 4 is at the position after the second visit of n, while r is still unseen, hence strictly before
  the first visit of r and so before A(r) ≤ A(⌈√Y⌉) for n ≤ Y. Distinct n give distinct positions (the positions
  after their own second visits).
- At time A(⌈√Y⌉), U = ⌈√Y⌉ − 2 and V ≤ C√U (ANS-029B (8), refereed CORRECT in ANS-032: two large primes r < s ≤ V + 3
  of size ≍ V have B(s) past, and A(rs) < B(s), so U ≥ rs − 2 ≫ V²). Hence the count is O(Y^{1/4}).
With Y = M_N: O(M_N^{1/4}). **CORRECT.**

**(5) M_N^{1/4} = o(U_N/log U_N).** M_N^{1/4} ≤ U_N^{ρ/2+o(1)} = U_N^{0.864+o(1)}. **CORRECT given** ANS-022A (5).

**(6) (9), (10).** Every occurrence of 3 at a late position has a predecessor that is (a) a prime at its first visit
— under W_2 large primes are delivered only by 3 and 4, and 4 delivers only up to V + 4 < U + 2, so these number
π(U_N + 2) + O(1) — or (b) a fresh rank-two x, O(M_N^{1/4}), or (c) a fresh rank-three x. Take the last event of type
(c) with t + 2 ≤ N and u = U_t; then U_N − (u + 1) ≤ π(U_N + 2) + O(M_N^{1/4}) + O(1), which is (9). Its target x =
a(t+1) > (u + 2)³ gives (7) (M_N ≥ x). The occupancy bound 2a(t+1) ≤ t + τ(a(t))² (Lean
`Occupancy.occupancy_a384336`) with t ≤ N − 2 gives 2(u + 2)³ < N + T_N²; T_N = N^{o(1)} (divisor bound) and
N ≤ U_N^{2ρ+o(1)} make T_N² = U_N^{o(1)}. With (9): N ≥ 2U_N³(1 − O(1/log U_N)), i.e. (8). **CORRECT given** the
inputs. (Existence of type-(c) events: by (3) they number (1 − o(1))U_N → ∞.)

## 2. Remarks

- Small-value effects (finitely many early events, small primes) are O(1) and absorbed; I found no quantifier problem:
  every "eventually" is in t → ∞ with fixed cutoffs, and the roughness of rank-two targets grows with u.
- The bound N ≤ U^{2ρ+o(1)} used for T_N² can be replaced by any polynomial bound N ≤ U^{O(1)}, which also follows
  from N ≤ 4𝔥_M H² (Lean `Harm2.harm2_a384336`) and H ≤ U^{ρ+o(1)}.

## 3. Every input in the chain, with its status

| Input | Status |
|---|---|
| Recurrence, frozen C(1) = 3, C(2) = 2, 3 emits k + 2 at its k-th visit, 4 emits k + 4 | **Lean** (R1 lemmas, `prime_successor`, `four_successor`, `three_emits`, `four_emits`) |
| (5) characterization of predecessors of 3; first visit of a prime outputs 3 | refereed paper (ANS-028 for ANS-025A (5)); elementary, not in Lean |
| P⁻(x) > u + 2 at late composite events | refereed paper (this report); elementary |
| Large primes visited exactly twice (closed) under W_2 | **Lean** (`Adjoin.primes_le_two` + the two deliveries) |
| A(m) < B(m), A(kq) < B(q) (V = o(U)) | **Lean** (`Adjoin.lemma3`, `Adjoin.sep`) |
| ANS-027A Lemma 2 tables for r², rs | refereed paper (ANS-030) + re-enumeration by program; not in Lean |
| ANS-027A Theorem 4, pq part (μ(rs) ∈ {2, 6}) | refereed paper (ANS-030); **Lean** for the step μ(rs) ≠ 3 (`Adjoin.mu_pq_ne3`) |
| ANS-029B (4), (8) (A(rs) < B(s); V ≤ C√U) | refereed paper (ANS-032) |
| ANS-029B (9) (nonclosed rough semiprimes O(Y^{1/4})) | refereed paper (ANS-032, re-derived here) |
| M_t ≤ U_t^{2ρ+o(1)} (ANS-022A (5)) | refereed paper (ANS-024), resting on ANS-019A (14) whose W_2 inputs (prime avoidance outside S, non-emitter inversion; ANS-007/008/010) were **not re-derived** |
| H ≤ U^{ρ+o(1)} (ANS-019A (21)) | refereed paper (ANS-024), same caveat |
| N ≤ 4𝔥_M H² | **Lean** (`Harm2.harm2_a384336`) |
| Occupancy 2a(t+1) ≤ t + τ(a(t))² | **Lean** (`Occupancy.occupancy_a384336`) |
| T_N = N^{o(1)}, π(x) ~ x/log x, Bertrand | standard |

If a later argument closed the window, the weakest links of this chain would be the inputs of ANS-019A (14) behind
M ≤ U^{2ρ+o(1)} (used only to get Ω(x) ≤ 3 and M^{1/4} = o(U/log U); any bound M ≤ U^{4−ε} would do) and the
paper-only tables of ANS-027A Lemma 2.
