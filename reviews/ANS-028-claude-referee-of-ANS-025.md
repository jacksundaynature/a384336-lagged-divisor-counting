# Referee report on ANS-025A and ANS-025B (attack from above; exact windows and the isolated-class transfer)

Referee: Claude (Anthropic), an AI system; the reports refereed here were written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06.

Labels:
- **CORRECT**: every step re-derived before reading the author's justification of it.
- **CORRECT given X**: correct; uses an earlier W_2 input X that I did not re-derive in this round.
- **GAP** / **WRONG**: as in ANS-024, ANS-026.
- **Lean**: machine-checked; axioms only propext, Classical.choice, Quot.sound.
- **Numerical**: by programs written from the definitions, not from the author's code:
  `programs/check_ans028.c` (C; A384336 and A124056 to N = 10⁶) and
  `check_ans028_windows.py` (A384336 to N = 10⁶). Both end with "ALL OK".

Indexing: 1-based as in the reports. A384336: `a(1)=1, a(2)=2, a(t+1) = F_t(a(t)) − 1`, `F_t(x) = Σ_{d|x} C_t(d)`.
A124056: `b(1)=1, b(t+1) = #{j ≤ t : b(j) | b(t)}`. `U = C(3)`, `V = C(4)`, `S = 3ℕ ∪ 4ℕ`, ζ(ρ) = 2.

## Summary

| Item | Verdict |
|---|---|
| **ANS-025A** §2.1 (5), (6) | **CORRECT** (unconditional, for late events) |
| ANS-025A (7) | **CORRECT given** M ≤ U^{2ρ+o(1)} (W_2) |
| ANS-025A §2.2 (8), (11), (12) | **CORRECT given** the crossing estimate (1) (ANS-019A (11)) and U ≥ N^{c} |
| ANS-025A (9), (10) | **CORRECT** (unconditional) |
| ANS-025A §2.3 (13), (14), (15), (16) | **CORRECT given** V ∼ √U, the prime pattern of W_2, and (12) |
| ANS-025A §2.4 (17) | **CORRECT given** "large primes occur only after 3 and 4" (W_2) |
| **ANS-025A Theorem 1: 2a(t+1) ≤ t + τ(a(t))²**, (18), and (19) M_N ≤ (N + T²)/2 | **CORRECT**; **Lean** (`FactorCounting.Occupancy.occupancy_a384336`, `max_a384336`); numerical for all 2 ≤ t ≤ 10⁶ |
| ANS-025A (20) (interval form) | **CORRECT**; numerical at all 967,852 consecutive-visit pairs and 20,000 random intervals |
| Parent analogue: 2b(t+1) ≤ t + 1 + τ(b(t))² for A124056 (t ≥ 1) | **proved here** (same argument); **Lean** (`occupancy_parent`, `max_parent`); numerical to 10⁶. The "+1" is necessary (equality at t = 2) |
| ANS-025A Theorem 2: U_N ≤ √(N/2) + O(√N/log N) under W_2, (21)–(23) | **CORRECT given** (6), (17) (W_2) |
| ANS-025A §4 (24)–(30), (32), (34) | **CORRECT** ((24), (30) given (17)) |
| ANS-025A §5 (35)–(39) | **CORRECT**; (38), (39) region checked |
| ANS-025A §6 relaxation (40)–(46), the gadget (47) and its failure (48) | **CORRECT** as a counter-array relaxation (not a trajectory, as the author says); σ, h and the slacks numerical |
| **ANS-025B** Prop. 1 (both tables), (3)–(5) | **CORRECT**; numerical: no mismatch at 999,995 visits (one- and two-step) |
| ANS-025B Prop. 3 | **CORRECT given** "5 occurs finitely often" (W_2) |
| ANS-025B Prop. 4, (6) and the p³ example | **CORRECT** (unconditional) |
| ANS-025B Prop. 5 table, (7), (8), (9) | **CORRECT given** M ≤ U^{2ρ+o(1)} and the finiteness of 5, 7, 10 (W_2) |
| ANS-025B Theorem 6, (10)–(12) | **CORRECT**; (10) **Lean** (`window_a384336`) and numerical (exact at all 967,850 windows with u ≥ 6) |
| ANS-025B Prop. 7 (14)–(17), the CRT schedule remark | **CORRECT** |
| ANS-025B Prop. 8 (19)–(23) | **CORRECT**; (19), (20), (21) numerical |
| ANS-025B §7 (24)–(26), (32) | **CORRECT**; (25), (26) numerical |
| ANS-025B (27)–(29) (isolated class, under W_2), (30) | **CORRECT given** the W_2 prime prohibition (Prop. 2); (30) unconditional |

No WRONG items and no GAP in the refereed parts. The author's own GAP/WRONG verdicts on the requests are not
re-examined (see "Not refereed").

## 1. ANS-025A §2 (lines 97–282)

- **(5).** a(t+2) = 3 = F_{t+1}(x) − 1 = 2 + C_{t+1}(x) + Σ_{1<d<x, d|x} C_{t+1}(d) (C(1) = 3 frozen; for even x the
  term C(2) = 2 already makes it ≥ 5). So C_{t+1}(x) = 1, the sum is 0, x is odd and has its first visit at t + 1, and
  F_t(y) = a(t+1) + 1 = x + 1. **CORRECT.**
- **(6).** The k-th visit of 3 outputs k + 2, so after u = U_t visits every integer ≤ u + 2 has occurred (1, 2 at the
  start). Hence P⁻(x) > u + 2 and x > (u + 2)² for composite x. **CORRECT** (unconditional).
- **(7).** x ≤ M ≤ U^{2ρ+o(1)}, 2ρ < 4. **CORRECT given** that W_2 bound. y ∉ {3, 4}: their outputs are u + 2 and
  V + 4. **CORRECT.**
- **(8).** x + 1 = C_t(y) + P_t(y) ≤ B_t + (1+κ)P_t(y), and the largest of the τ(y) − 1 proper-divisor counts is at
  least the average. B_t = o(u²) because B_t ≤ u·t^{o(1)} and t^{o(1)} = u^{o(1)}. **CORRECT given** (1).
- **(9), (10).** As ANS-023B (31) (refereed CORRECT in ANS-026); c/d ≤ H gives the lower end. **CORRECT.**
- **(11).** C(d)d^{−s} ≤ D_s(t) ≪ u t^{o(1)}, so d^s ≥ u^{1−o(1)}. **CORRECT given** (1).
- **(12).** C(d) ≤ B·Σ_{e|d} q_κ(e) ≤ u t^{o(1)}(1+κ)^k k! (ANS-023B (22), (34), refereed in ANS-026). **CORRECT given** (1).
- **(13)–(15).** A late prime z outputs C(z) + 2 ∈ {3, 4} under W_2 (exactly two visits), which would make y ∈ {3, 4};
  z = 4 gives y = V + 4 = u^{1/2+o(1)} < u^{1/ρ−o(1)} because 1/ρ = 0.5785 > 1/2; z = 3 gives y = u + 2.
  **CORRECT given** V ∼ √U (ANS-010 (11)) and the prime pattern.
- **(16).** Events with u ≥ U_N/log N and z = 3 have distinct u + 2 with Ω(u + 2) ≥ c log N/log log N; by
  Σ_{m≤X} Ω(m) ≪ X log log X there are O(U_N (log log N)²/log N) such m. **CORRECT given** (12).
- **(17).** Every predecessor of 3 satisfies (5); a prime predecessor is the first visit of that prime (and every first
  visit of a prime p ≥ 5 outputs 3 + 1 − 1 = 3); under W_2 the primes visited by N are those ≤ U_N + 2 up to O(1).
  **CORRECT given** that W_2 input.

## 2. ANS-025A §3 (lines 284–360)

**Theorem 1.** I derived it independently from the statement. Positions 2..t (L = t − 1 of them); those whose value
divides y = a(t) number #{2 ≤ j ≤ t : a(j) | y} = F_t(y) − 1 = a(t+1) (position 1 holds 1, which divides y).
In a 0/1 word with B ones the number of runs of ones is B − I (I = adjacent 11 pairs) and at most L − B + 1, so
I ≥ 2B − L − 1. Each adjacent pair (a(j), a(j+1)), j ≥ 2, inside the set is an ordered pair of divisors of y, and
these pairs are distinct, so I ≤ τ(y)². Hence 2a(t+1) ≤ t + τ(y)². **CORRECT.** (19) follows (a(1), a(2) are
small). **CORRECT.**

- **Lean** (`lean/Landing/LOccupancy.lean`): `run_count` (the run lemma), `pairs_le`,
  `occupancy_abstract`; `occupancy_a384336 : 1 ≤ i → 2·A(i+1) ≤ i + 1 + τ(A i)²` (0-based, A i = a(i+1); with
  t = i + 1 this is exactly (18)); `max_a384336`: if τ(A i) ≤ T for 1 ≤ i ≤ N then 2·A t ≤ N + 1 + T² for t ≤ N + 1
  (1-based: M_{N'} ≤ (N' + T²)/2, (19)).
- **Numerical** (all 2 ≤ t ≤ 10⁶): no violation; the minimum slack t + τ² − 2a(t+1) is 1 (at t = 4); for t ≥ 1000
  the ratio 2a(t+1)/(t + τ²) is at most 0.386. At N = 10⁶: M = 63231, T = 96, 2M = 126462 ≤ N + T² = 1009216.
- **(20)** (any y, positions a+1..b with a ≥ 1): the same run argument. **CORRECT.** Numerical: at all 967,852
  consecutive-visit pairs (u, v) of a value (u ≥ 2), 2(a(v+1) − a(u+1)) ≤ v − u + τ² + 1 holds, with maximum
  left−right = −1 (so (20) is tight to within one there); also on 20,000 random intervals.

**The parent analogue.** For A124056 every position (including the first) starts a distinct pair, and
b(t+1) = #{1 ≤ j ≤ t : b(j) | b(t)}; the run argument on positions 1..t gives
**2b(t+1) ≤ t + 1 + τ(b(t))²** (t ≥ 1). Lean: `occupancy_parent : 2·F(n+1) ≤ n + 2 + τ(F n)²` (Lean's F n = b(n+1))
and `max_parent`. Numerical: holds for 1 ≤ t ≤ 10⁶ (M = 63255, T = 96); the form without "+1" fails exactly once, at
t = 2 (b = 1, 1, 2: 2·2 = 4 = 2 + 1 + 1). So the parent bound is M_N ≤ (N + 1 + T²)/2.

**Theorem 2.** (22): x > (U_t + 2)² and 2x ≤ t + τ(y)². For the last composite event before N, the later 3s have
prime predecessors, so U_t ≥ U_N − π(U_N + 2) − O(1); (23) follows, first giving U_N = O(√N), then (21).
**CORRECT given** (6) and (17) (W_2). The leading constant improves from 1 to 1/√2; the exponent is unchanged.

## 3. ANS-025A §4 (lines 362–512)

- (24) from (17). **CORRECT given** (17). (25) = ANS-023A (3). (26), (27) (outputs of y in the block are distinct
  composites with P⁻ > u + 2, below F_n(y)), (28) (each x is a first visit). **CORRECT.**
- **(29).** For an event with z = a(t−1), y = a(t): y < F_n(z) and F_n(y) > x > R; distinct occurrences of z have
  distinct y, so at most F_n(z)H/R events per z; sum over z ≤ M. **CORRECT.** (30) with K_u ≍ u for the last
  dyadic block. **CORRECT given** (17).
- (31) trivial; the remark that heavy divisors can be reused is correct.
- **(32).** x_j − x_i = ΔC + ΔP with m = ΔC ≥ 1. **CORRECT.** **(34)** from (20) on (t_i, t_j]. **CORRECT.** The
  warning that intervals of different sources overlap is correct.
- §4.5: the p³ profile (C(p) = 0, C(p²) = C(p³) = 1) outputs 3 + 0 + 1 + 1 − 1 = 4. **CORRECT.**

## 4. ANS-025A §5 (lines 514–588)

- **(35).** F_t(y)² ≤ (Σ_{d|y} C/d)(Σ_{d|y} dC) ≤ H·τ(y)MH, and F_t(y) = x + 1 > (U_t + 2)². **CORRECT.** (36)
  likewise with divisor closure of the complement of S. **CORRECT.**
- **(37)–(39).** 3θ, 4θ ≤ μ + 2h follow from μ ≥ 2θ and h ≥ θ (H ≥ U/3). The region (39) is nonempty: at θ = 1/(2ρ)
  the point (h, μ) = (1/2, 1/ρ) is feasible, and at θ = 1/2, h = 1/2, μ = 1 is feasible. **CORRECT.**

## 5. ANS-025A §6 (lines 590–789)

- **(40), (41).** On ⟨2, 3⟩ the ordered-factorization series is 1/(1 − A(s)), A(s) = 1/((1−2^{−s})(1−3^{−s})) − 1;
  divergence for s < σ forces f(n) ≥ n^{σ−ε} infinitely often. **CORRECT.** σ = 1.43527908366941762… (mpmath).
  (Numerically max log f(n)/log n over n < 10¹² is 1.341, approaching σ slowly.)
- **(42).** N = qL(1 + o(1)) = q^{5/2+o(1)}; H is dominated by C(3n)/(3n) = q^{2−1/σ+o(1)} and the core sum
  q Σ f(m)/(3m) ≪_s q·τ(n)n^{s−1}. **CORRECT.**
- **(43), (44).** For 3m (m | n) the proper divisors 3m′ give q Σ_{m′|m, m′<m} f(m′) = q f(m), so κ = 1, B = q + O(1)
  suffices; the moment sum is ≪_s q for s > σ (the top term is q^{2−s/σ+o(1)} < q). **CORRECT.**
- **(45).** Every proper divisor of n divides n/2 or n/3 and Σ_{d|m} f(d) = 2f(m) for m > 1. **CORRECT**; also
  checked for all 533 values n = 2^a3^b < 10¹².
- F(3n) = q² (proper core divisors) + q²/2 + o(q²); the e = q − π(q + 2) products of two primes from (1.20q, 1.21q)
  exist by the PNT, lie in (1.44q², 1.4641q²) below F(y) − 1, and have unvisited prime factors (none is ≤ q + 2, a
  multiple of 3, or a 2^a3^b number). **CORRECT.**
- **(46).** θ = 0.4, h = 0.5213085562583657, μ = 0.8; 2h − 1 = 0.0426171, μ + 2h − 3θ = 0.6426171,
  μ + 2h − 4θ = 0.2426171 (numerical). Satisfies (39): h ≤ min(ρθ, (θ+ρ−1)/ρ) = min(0.6915, 0.6529). vC(v) ≤ MH
  (2 + 1/σ ≤ 4 − 1/σ), N ≪ H² ≤ HG, H^out = O(log q). **CORRECT.**
- **(47), (48).** Between two visits of y the inserted visits of 3, of d (r times) and of y give ΔF(y) = r + 2; the
  bridges b are multiples of 3 above DL > 3n, so they do not divide y; all pairs are distinct; the connector 3 → b₀
  needs an output > DL ≫ q + 2 ≥ F(3) − 1. **CORRECT**, and the author correctly says the construction is not a
  trajectory.

## 6. ANS-025B §1–§3 (lines 18–266)

- **Prop. 1.** a(t+1) = b_x + j + r with b_x = 2 + 2·1_{2|x}; = 5 gives the table. Two steps: P_{t+1}(z) = P_t(z)
  (the new occurrence is z itself), so a(t+2) = b_z + 1 + c + r; = 5 gives the second table. **CORRECT.**
  Numerical: both equivalences at all 999,995 visits t ≥ 6 up to 10⁶, no mismatch.
- (3)–(5): (5) counts positions T+1..N+1 holding m. **CORRECT.**
- **Prop. 3.** A first occurrence of 2p while p is unvisited outputs 4 + 1 + 0 = 5; repeated occurrences are reduced
  to the first. **CORRECT given** that 5 occurs finitely often (W_2).
- **Prop. 4.** b_x + j + r = 3 forces x odd, j = 1, r = 0; second visit with r = 0 outputs 4; distinct successor
  positions. "All proper nontrivial divisors unvisited" forces x odd (2 is visited). **CORRECT** (unconditional).
  The p³ profile outputs 4. **CORRECT.**
- **Prop. 5.** Prime factors > U_t − O(1) and x ≤ U^{2ρ+o(1)} give Ω ≤ 3; a proper composite divisor is a semiprime
  s with P(s) = 0, whose third visit would output 5, so C(s) ≤ 2; the numbers of proper composite divisors are
  0, 1, 2, 3, so P ≤ 0, 2, 4, 6; removing the late outputs 5, 7, 10 gives exactly the table (I recomputed every
  entry). **CORRECT given** W_2. (8) from distinct successor positions; (9): the outputs of 6 are 4 + C(3) + C(6),
  consecutive between 3-visits, and late outputs of 6 are not prime, so π(4 + U + C(6)) ≤ U + O(1); same for 9
  (divisor 3) and 8 (divisor 4). **CORRECT given** the W_2 prime prohibition.

## 7. ANS-025B §4–§6 (lines 268–501)

- **Theorem 6, (10).** Subtract (1) at consecutive visits u < v: ΔC(y) = 1 and ΔP(y) = #{u < s < v : a(s) | y,
  3 ≤ a(s) < y}. **CORRECT.** Lean: `window_a384336` proves A(v+1) = A(u+1) + 1 + #{u < s < v : A s ∣ A v} for
  1 ≤ u < v, A u = A v (0-based; for consecutive visits after position 5 these are exactly the proper divisors ≥ 3).
  Numerical: (10) exact at all 967,850 windows with u ≥ 6 up to 10⁶ (counted directly, not via (1)).
- (11), (12). **CORRECT.** (13) is a correct qualitative remark.
- **Prop. 7.** I_y contains exactly B_y non-outputs by (11), so (14); every closed pending window is served or ends in
  a prime output, and served windows use distinct proper events, so (15); (16), (17). **CORRECT.** Numerical: every
  unserved closed pending window ends in a prime output.
- **CRT remark.** A₀ ≡ 0 (mod 3^k), A₀ ≡ −j (mod q_j); then ℓ_i + j is divisible by q_j (j ≥ 1) or by 3^k (j = 0),
  Ω(ℓ_i) ≥ k, Q = 3^k∏q_j = N^{o(1)} for fixed r and k = O(log log N). **CORRECT** (local schedules only, as stated).
- **Prop. 8.** An event at s with value d serves at most one window per source, the sources are proper multiples of
  d up to M, and creation times are distinct and in [T, s): (19). (20), (21) (ages of the windows assigned to one
  event are distinct positive integers; windows of one source are disjoint), (22), (23). **CORRECT.**
  Numerical (T = 6, N = 10⁶): 142,841 pending windows created, 138,370 closed, 96,069 served, 42,301 unserved (all
  ending in a prime), 4,471 open — identical to the author's counts. (19) holds at every event; max λ = 28,
  Σλ(λ+1)/2 = 238,048 ≤ Σ ages = 63,477,759 ≤ NR. (I count windows first served by N, including those still open
  at N; the author counts closed windows only, hence the author's 25 and 225,588; the ages sum agrees exactly.)

## 8. ANS-025B §7 (lines 503–614)

- (24): 3 | y splits the proper events. **CORRECT.**
- **(25), (26).** A window open at the previous visit of 3 would have been served there (3 | y, 3 < y); so windows
  first served at τ_k were created in (τ_{k−1}, τ_k), at most one per position. **CORRECT.** Numerical: no violation
  of (25); J₃ = 16,142 ≤ min(N, U(⌊M/3⌋ − 1)).
- **(27)–(29).** For y in the isolated class, after T the counter L(y) moves by +1 at own visits and at visits of 3;
  every level it passes is an own output or skipped at a visit of 3; large prime levels cannot be own outputs; so
  π(L_N(y)) ≤ U_N + O_T(1), and C_N(y) ≤ L_N(y). **CORRECT given** the W_2 prime prohibition. (30) unconditional.
  **CORRECT.**
- **(32).** Split the own outputs at windows with proper events (≤ B_y + 1 runs of consecutive integers) and at prime
  outputs; each prime-free run has length ≤ g(M). **CORRECT.**

## Not refereed

- ANS-025A §7 (numerical tables, except the counts reproduced above: 3,455 predecessors of 3, all prime), §8 (its
  verdicts on the request), §9.
- ANS-025B Prop. 2 (a restatement of W_2 inputs), §8 tables beyond the window and pending counts reproduced above
  (relaxation evaluation for q up to 1019; I only re-checked the concrete failure y = 6, u = 15, v = 17), §9, §10, §11.
- The W_2 inputs used as "given": (1) of ANS-025A/ANS-023B, M ≤ U^{2ρ+o(1)}, V ∼ √U, the prime pattern
  (large primes exactly twice, after 3 and after 4), finiteness of 5, 7, 10 under W_2.
