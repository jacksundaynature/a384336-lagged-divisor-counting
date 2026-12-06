# Referee report on the inputs behind U ≤ (N/2)^{1/3}, and on ANS-035A, ANS-035B

Referee: Claude (Anthropic), an AI system; the reports refereed here were written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06. Labels as before. W_2 = "5 occurs finitely often". 1-based indexing;
U = C_N(3), V = C_N(4), H = Σ C_N(x)/x, M = max_{j≤N+1} a(j), T = max τ(a(t)), S = 3ℕ ∪ 4ℕ, ζ(ρ) = 2.
Program: `programs/check_ans036_profiles.py` (re-enumeration of the 19 profiles of ANS-035A).

## Summary

| Item | Verdict |
|---|---|
| (a) The W_2 crossing estimate C_N(x) ≤ B_N + κ Σ_{d|x,d<x} C_N(d), B_N ≤ (U+1)N^{o(1)} (ANS-019A §4.1, (11)–(17)) | **CORRECT**. Its only W_2 inputs are the two halves of ANS-027A Lemma 1 for primes, both available in Lean |
| H ≤ U^{ρ+o(1)} (ANS-019A (21)); M ≤ T·H² ⇒ M ≤ U^{2ρ+o(1)} | **CORRECT**, at every sufficiently large horizon, with o(1) depending on the horizon only |
| Uniformity needed in ANS-033A Prop. 1 (time t, U_t) | **Yes**: every bound is "for all N ≥ N₀" with an explicit function of N; apply it at N := t |
| (b) A shorter chain for Ω(x) ≤ 3 | **Yes**: occupancy (Lean) + U ≥ N^{1/(2ρ)−o(1)}; M ≤ T·H² is not needed (§2) |
| (c) V ∼ √U versus c√U/log U ≤ V ≤ C√U | ANS-029B (9) and ANS-033A Prop. 1 / Thm 2 need only the two-sided bound (ANS-029B (8)); the asymptotic is needed only for ANS-029A (12)–(13), (10) with constant 1, and ANS-031B §2 (§3) |
| ANS-035A Prop. 1 (ordering at A(x)) | **CORRECT given** M ≤ U^{4−ε}; the two-sided V bound suffices |
| ANS-035A: D(A(x)) = 9 + 4e, D(B(x)) = 12 + 4e; the 19 profiles and all word counts (33,639) | **CORRECT**; re-enumerated, every count agrees |
| ANS-035A Prop. 2, Prop. 3 (fresh cubes need μ(p²) = 5, O(Y^{1/6})), Prop. 4 | **CORRECT** |
| Coordinator's remark: closed-pair fresh triple, A(x) is not the 2nd or 3rd visit | **CORRECT** (outputs 13, 14 ∉ S); enumeration: A is visit 4, 5, 7 or 9 |
| ANS-035B region 3θ ≤ μ ≤ ν ≤ 2h ≤ 2ρθ | **CORRECT** (algebra; inputs as listed) |
| ANS-035B Theorem 1 (low-rank harmonic mass ≤ U^{1+o(1)}) | **CORRECT given** the crossing estimate (a) |

No WRONG, no GAP.

## 1. (a) The crossing estimate and the transfer

**Where it is proved.** ANS-019A §4.1, steps (12)–(17); used as ANS-023B (1), ANS-035B (21). I re-derived each step.

1. **(12), unconditional.** The counter L_N(x) = b_x + P_N(x) + C_N(x) of x passes every level in (b_x, L_N(x)] once,
   at an own event (an output of x) or at a proper-divisor event. The prime levels that are outputs of x are visits of
   those primes; each visited prime has a first visit, which outputs 3, so at most U + O(1) distinct primes are ever
   visited. Hence π(L) ≤ U + P + O(1), and C ≤ L ≤ R(U + P + O(1)) with R = O(log N). **CORRECT** (no hypothesis).
2. **(13), unconditional.** With w(x) = 1 + R Σ_{d|x,d<x} w(d): C_N(x) ≤ (U + O(1))·w(x)·O(1), and
   Σ w(x)x^{−z} = ζ(z)/(1 − R(ζ(z) − 1)) with z = O(log log N) gives A_N(X) ≤ (U+1)exp(O((1 + log X) log log N)).
   **CORRECT.**
3. **(14), under W_2.** For a source x ∉ {3, 4}: (i) a large prime is never an output (it would be a third delivery;
   Lean: `Adjoin.primes_le_two`, `Adjoin.no_third_delivery`); (ii) each prime 5 ≤ p < P₀ has finite multiplicity
   (ANS-027A Lemma 1; Lean: `Adjoin.no_new_emitter` applies to every prime v ≥ 5, whose proper divisors ≥ 3 are none);
   (iii) 3 is output at most once by x. So π(L) ≤ P + O(1), i.e. the "non-emitter inversion" C ≤ L ≪ (P + 1)log(P + 2)
   with an absolute implied constant (this is also ANS-029B (12)). For x ∉ S of rank k all proper divisors are ∉ S of
   rank < k (S's complement is divisor-closed), P ≤ 2^k M_{k−1}, and log M_k ≤ log M_{k−1} + O(k) + O(log log M_{k−1})
   gives log M_k = O(k²); the successor L is bounded the same way. **CORRECT.**
4. **(15), (16).** Occurrences of non-S values of rank ≤ k have successors ≤ exp(O(k²)); their successor positions are
   distinct, so G_k(N) ≤ A_{N+1}(exp(O(k²))) ≤ (U+1)exp(O(k² log log N)); with k = K_N = O(log log N) this is
   (U+1)N^{o(1)}. **CORRECT.**
5. **Crossing with Φ_N = {x ∉ S : Ω(x) ≤ K_N}.** #(Φ_N ∩ [1, y]) ≥ (1/2 − ε_N)y − O(1) for y ≤ N (non-S density 1/2;
   ε_N from Lemma 1's tail bound). For any x: its outputs outside Φ_N number at most (1 − δ)L + O(1), its outputs in
   Φ_N at most G_{K_N}(N+1); so C ≤ (1 − δ)(b + P + C) + G + O(1), i.e. C ≤ κP + B_N with κ = (1 − δ)/δ and
   B_N ≤ (G + O(1))/δ ≤ (U+1)N^{o(1)}. **CORRECT.** (I find this counting form slightly cleaner than the level-crossing
   wording of ANS-019A; the result is the same.)
6. **(11), (17).** Σ_{x≤X} C ≤ B_N X^s ζ(s)/(1 − κ(ζ(s) − 1)) for s > ρ and δ close to 1/2; the successor of a source
   of rank ≤ K_N is ≤ B_N(1+κ)^{K_N}K_N! = (U+1)N^{o(1)}. **CORRECT.**
7. **Transfer (ANS-019A Lemmas 1–2, refereed CORRECT in ANS-024).** H ≤ (U+1)^s N^{o(1)}; with U ≥ N^{c} (now from
   H ≥ N^{1/2−o(1)}, Lean `Harm2.harm2_a384336`), N^{o(1)} = U^{o(1)}: H ≤ U^{ρ+o(1)}. **CORRECT.**
8. **M ≤ U^{2ρ+o(1)}.** M ≤ T·H² (ANS-021A §3, unconditional, refereed in ANS-024) and T = N^{o(1)}. **CORRECT.**

**W_2 inputs actually used: only (i) and (ii)**, i.e. ANS-027A Lemma 1 restricted to primes. Nothing from
ANS-007/008/010 is needed: the hypotheses listed at the head of ANS-019A ("emitters are exactly 3, 4", "every recurring
value lies in S", V ∼ √U, U ≤ √N(1 + o(1)), "uniform bounds outside S") are either not used in §4.1 or are re-proved
there ((14) is the uniform bound outside S). The earlier concern (ANS-024, ANS-034 §3) is resolved.

**Uniformity.** Each statement has the form "for every N ≥ N₀: X_N ≤ f(N)" with f depending only on N and fixed
constants (K_N, R, ε_N, the N^{o(1)} factors are explicit functions of N). Applying it at horizon N := t gives
M_t ≤ U_t^{2ρ+o(1)} as t → ∞, which is exactly what ANS-033A Prop. 1 uses.

## 2. (b) A shorter chain for "no late fresh predecessor of 3 has Ω ≥ 4"

**Proposition** (under W_2). For all sufficiently late fresh composite predecessors x of 3, Ω(x) ≤ 3.

*Proof.* With the notation of ANS-033A Prop. 1 (y = a(t), x = a(t+1), u = U_t), x > (u + 2)^{Ω(x)} (P⁻(x) > u + 2;
ANS-034 §1 (2)). The occupancy bound (Lean `Occupancy.occupancy_a384336`) gives 2x ≤ t + τ(y)² ≤ t + T_t² = t^{1+o(1)}.
If Ω(x) ≥ 4, then U_t⁴ < t^{1+o(1)}, i.e. U_t ≤ t^{1/4+o(1)}. But U_t ≥ t^{1/(2ρ)−o(1)} with 1/(2ρ) = 0.2892 > 1/4
(from H_t ≥ t^{1/2−o(1)}, Lean, and the transfer H_t ≤ U_t^{ρ+o(1)}, §1). Contradiction for large t. ∎

The same occupancy bound gives M_N ≤ (N + T²)/2, so M_N^{1/4} ≤ N^{1/4+o(1)} ≤ U_N^{ρ/2+o(1)} = o(U_N/log U_N), which
is the other use of M ≤ U^{2ρ} in ANS-033A. So the cubic bound needs **only**: occupancy (Lean), the harmonic bound
(Lean), the transfer (§1, refereed, W_2 inputs in Lean), and the closed-value/semiprime machinery of ANS-029B (8), (9).
M ≤ T·H² (ANS-021A, ANS-022A (5)) drops out. Any lower exponent for U above 1/4 would do.

I did not find a proof of Ω ≤ 3 that avoids the transfer altogether: the closed-value bound ANS-029A (27) controls
counters of bounded rank (log B_k ≤ log U + O(k²)) but not the high-rank suppliers that a fresh target with Ω ≥ 4 would
need, and the unconditional envelope (13) is not polynomial in U.

## 3. (c) Where V ∼ √U is really needed

ANS-029B (8) (refereed, independent of ANS-010): c√U/log U ≤ V ≤ C√U.

| Statement | Needs |
|---|---|
| ANS-029B (9), (10) (nonclosed rough semiprimes O(Y^{1/4})) | upper bound V ≤ C√U only |
| ANS-033A Prop. 1, Thm 2 (via (9); "4 delivers only up to V + 4 < U + 2") | two-sided bound only (upper bound suffices) |
| ANS-029A (10) with constant (1 + o(1)), (11) | (11): upper bound only; the constant 1 in (10) needs the asymptotic |
| ANS-029A (12), (13) (pq closed when q ≥ (1+ε)p) | **asymptotic** (V must lie between p and q at A(pq) with ratio → 1) |
| ANS-029A (14) (closed p² ⇒ closed p³) | two-sided bound: p < c p^{3/2}/log p and C p^{3/2} < p² |
| ANS-031B §2 doubled-semiprime lemma, (7), (14) | **asymptotic** (√(2rs) separated from s, 2r by a fixed ratio) |
| ANS-031B (38), (39) (ticks with a 4) | O(√H) needs only the upper bound |
| ANS-035A Prop. 1 | two-sided bound: the gaps r/√x, pq/√x are powers of u, which beat log |
| ANS-035A Props 3, 4 | upper bound only |

So the chain to U ≤ (N/2)^{1/3} does **not** use ANS-010. Confirmed.

## 4. ANS-035A

- **Prop. 1** (at A(x), primes complete, rank-two proper divisors A-complete but not B-complete). For x = pqr with
  P⁻(x) > u + 2 and x ≤ u^{β+o(1)}, β < 4: r²/x = x/(pq)² ≤ u^{β−4+o(1)}, so each prime is ≤ √x·u^{−c} and each pair
  ≥ √x·u^{c}; at A(x), U = x − 2 and c√U/log U ≤ V ≤ C√U place V + 4 between them. p²q and p³ likewise. **CORRECT given**
  β < 4 (by §2 one may use occupancy + U ≥ t^{0.289} instead of M ≤ U^{2ρ}).
- **Templates and (6).** As in ANS-029B §4 (refereed). Exceptional pr forces exceptional pq: if pq is closed,
  B(p) < A(pq) < A(pr), but exceptional pr needs C(p) ≤ 1 at A(pr). **CORRECT.**
- **(11), profiles.** Squarefree: at A(x) the three primes give 6, closed pairs 1 each, exceptional pairs 5 each:
  h = 9 + 4e; m = 6 + 6 + 4e; g = m. p²q: m = 4 + s + t, h = 4 + (1 | 3 | 3 or 4) + (1 | 5), g = m or m − 1 for s = 5;
  p³: m = 2 + s. These give exactly the 19 profiles listed. **CORRECT.**
- **Enumeration** (my program, model: v_j = 2 + j + D_j, v₁ = 3 at D = 0, outputs in S, A at D = h, B at D = g after A,
  D ≤ m): squarefree 179, 429, 7,753, 22,935 words, none avoiding 4ℕ \ 3ℕ; p²q: 25, 167, 97, 362, 119, 140, 138, 454,
  196, 630 with 1, 4, 2, 7, 2, 0, 3, 7, 0, 9 avoiding; the unique avoiding all-closed word is 3E 6E 9E 12A 15B; p³:
  0, 0, 0, 13, 2. Total 33,639. **All agree with the report.**
- **Prop. 2.** Between A and B all outputs multiples of 3 would force D_b − D_a ≥ 2(b − a) and b − a ≡ 0 (mod 3),
  impossible with D_b − D_a = 3. **CORRECT.**
- **Prop. 3.** Only the μ(p²) = 5 rows are nonempty for cubes (enumeration), so fresh cubes need an exceptional p²:
  O(Y^{1/6}). **CORRECT.** **Prop. 4.** An output 4 is the second visit at D = 0, before A(P⁻(x)), P⁻(x) ≤ Y^{1/3};
  O(Y^{1/6}). **CORRECT.**
- **Coordinator's remark.** For e = 0, A(x) at visit j outputs 11 + j; j = 2, 3 give 13, 14 ∉ S. So at least two more
  E-arrivals precede A(x). The enumeration shows A is visit 4, 5, 7 or 9. **CORRECT.** (For e ≥ 1 A can be visit 3.)

## 5. ANS-035B

- **Region (9).** Inputs: N ≥ (2 − o(1))U³ and M ≥ (1 − o(1))U³ (ANS-033A Thm 2, ANS-034), M ≤ (N + T²)/2 (Lean),
  N − 3 ≤ e𝔥_M H² (Lean with 4 for e), H ≤ U^{ρ+o(1)} (§1), M ≤ TH² (ANS-021A). The redundancies (mixed transfer:
  difference ((ρ−1)/ρ)(ν − (ρ+1)θ) > 0; μ + 2h ≥ 6θ; μ + h − ν ≥ (3 − ρ)θ > 0) are correct. With ν = 1:
  1/(2ρ) ≤ θ ≤ 1/3, 1/2 ≤ h ≤ ρθ, 3θ ≤ μ ≤ 1. **CORRECT.**
- **Theorem 1.** C_N(n) ≤ B_N w_κ(n) with w_κ = (1 + 1/κ)q_κ for n > 1, q_κ(n) ≤ m(n)κ(1+κ)^{r−1}, so
  C_N(n) ≤ B_N(1+κ)^{Ω(n)}m(n); Σ_{n≤M,Ω=r} m(n)/n ≤ (Σ_{p≤M} 1/p)^r; Σ_{p≤M} 1/p = O(log log M); for
  K = A log U/log log U the sum is exp(O(K log log log U)) = U^{o(1)}. **CORRECT given** the crossing estimate (§1).

## 6. Status of every input of the cubic bound (updated from ANS-034 §3)

| Input | Status |
|---|---|
| Recurrence facts, 3 and 4 emit consecutively | Lean |
| Large primes closed, never output by non-emitters; small primes ≥ 5 finite | Lean (`primes_le_two`, `no_third_delivery`, `no_new_emitter`) |
| Crossing estimate, transfer H ≤ U^{ρ+o(1)} | refereed paper (ANS-024, this report §1); W_2 inputs only the Lean facts above |
| H ≥ N^{1/2−o(1)} | Lean (`harm2_a384336`) |
| Occupancy 2a(t+1) ≤ t + τ(a(t))² | Lean |
| Ω(x) ≤ 3 for late fresh predecessors of 3 | refereed paper (§2 above: occupancy + transfer) |
| A(m) < B(m), A(kq) < B(q) | Lean (`lemma3`, `sep`) |
| ANS-027A Lemma 2 tables, Theorem 4 pq part | refereed paper + program; μ(pq) ≠ 3 in Lean (`mu_pq_ne3`) |
| ANS-029B (8) V ≤ C√U, (9) O(Y^{1/4}) | refereed paper (ANS-032, ANS-034) |
| ANS-033A Prop. 1, Thm 2 | refereed paper (ANS-034) |
| T_N = N^{o(1)}, prime number theorem, Bertrand | standard |
