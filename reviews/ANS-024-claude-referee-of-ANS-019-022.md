# Referee report on ANS-022A, ANS-021A §2–§3 and ANS-019A §2–§4 (harmonic weight and rates)

Referee: Claude (Anthropic). Date: 2026-12-06.

Labels:
- **CORRECT**: every step re-derived before reading the author's justification of it.
- **GAP**: a step not justified as written.
- **WRONG**: false as written.
- **Lean**: machine-checked; axioms only propext, Classical.choice, Quot.sound.
- **Numerical**: checked by a program written from the definition (`a(1)=1, a(2)=2, a(t+1)=#{1 ≤ j < t : a(j) | a(t)}`),
  not from the author's code, for N ≤ 200,000.

Indexing: as in the reports, A384336 is 1-based here (`a(1)=1, a(2)=2`), `C_N(x) = #{t ≤ N : a(t) = x}`,
`H = Σ C_N(x)/x`, `F(x) = Σ_{d|x} C_N(d)`, `M = max_{t ≤ N+1} a(t)`, `T = max_{t ≤ N} τ(a(t))`.

## Summary

| Item | Verdict |
|---|---|
| ANS-022A §2, Theorem 1: N − 3 ≤ 8L²H², L = 1 + ⌊log₂ M⌋ (unconditional) | **CORRECT; Lean** for both sequences (`FactorCounting.Dyadic.dyadic_a384336` is exactly (10); `dyadic_parent` gives N ≤ 8L²H² for A124056); numerical |
| ANS-022A (1), (2): H_N ≥ √(N−3)/(√8 L), hence H_N ≥ N^{1/2−o(1)} (unconditional) | **CORRECT** |
| ANS-022A §1, (6)–(9) and C_N(1)=3, C_N(2)=2 | **CORRECT** |
| ANS-022A (3): W_2 ⇒ U_N ≥ N^{1/(2ρ)−o(1)} | **CORRECT given** ANS-019A (21) (H_N ≤ U_N^{ρ+o(1)} under W_2), refereed below |
| ANS-022A §4.1 (19): Q ≤ M < TQ (unconditional) | **CORRECT**; numerical |
| ANS-022A §4.2 (20)–(21) = ANS-021A (11)–(13): yC_N(y) ≤ MH and M ≤ TH² (unconditional) | **CORRECT**; numerical |
| ANS-022A §4.4 Theorem 3, (4): W_2 ⇒ M_N ≥ (1 − o(1))U_N² | **CORRECT** (uses only: large primes appear only as outputs of 3 and 4) |
| ANS-022A (5): (1−o(1))U² ≤ M ≤ min{N−1, U^{2ρ+o(1)}} under W_2 | **CORRECT given** ANS-019A (21) |
| ANS-021A §2, (4)–(10): N − 3 ≤ 2RH + MH²/R and (N−3)² ≤ 8MH³ (unconditional) | **CORRECT**; numerical |
| ANS-021A §2, "(8) with only M ≤ N gives H ≫ N^{1/3}, not N^{1/2}" | **CORRECT** |
| ANS-021A §3, (14) and the 2/5 exponent | **CORRECT** (now superseded by ANS-022A) |
| ANS-019A §2, Lemma 1 (weighted extraction, unconditional) | **CORRECT** |
| ANS-019A §3, Lemma 2 (transfer) and the general exponent formula (9), (10) | **CORRECT** |
| ANS-019A §4.1 (11)–(17) | **CORRECT** in the arithmetic; (14) rests on earlier established W_2 inputs that I did not re-derive (see §4) |
| ANS-019A §4.2 (18), (19): H ≥ N^{1/4−o(1)} | **CORRECT** (= ANS-018 Lemma 1; Lean `harmonic_pairs`) |
| ANS-019A §4.3 (20)–(22): W_2 ⇒ U_N ≥ N^{1/(4ρ)−o(1)}, H_N ≤ U_N^{ρ+o(1)} | **CORRECT given** §4.1 |
| ANS-019A §4.4 (23), (24): late predecessors of 3 have 2 ≤ Ω ≤ 6, of 4 have Ω ≤ 13 (under W_2) | **CORRECT**; one cosmetic point in the ζ(7/4) estimate |
| ANS-019A §5–§9; ANS-019B; ANS-021A §1, §4–§8; ANS-021B; ANS-022A §3, §4.3, §5–§9; ANS-022B; ANS-023A/B | **not refereed** in this round |

No WRONG items. The exponent history for A384336 under W_2 is now
1/18 → a_* = 0.0916 (ANS-018) → 1/(4ρ) = 0.1446 (ANS-019A) → 2/(5ρ) = 0.2314 (ANS-021A) → 1/(2ρ) = 0.2892 (ANS-022A),
with ζ(ρ) = 2, ρ = 1.7286472390. Each step from 0.1446 on is a better unconditional lower bound for H fed into
the same transfer H_N ≤ U_N^{ρ+o(1)}: H ≥ N^{1/4}, N^{2/5}, N^{1/2} (all up to o(1)).

## 1. ANS-022A Theorem 1 (lines 128–229)

I re-derived the proof before reading it in detail.

- (7), (8): Σ_{x ≤ Z} F(x) = Σ_d C_N(d)⌊Z/d⌋ ≤ ZH for every Z (also Z > M), so #{x ≤ Z : F(x) > R} ≤ ZH/R. **CORRECT.**
- (6): a(t+1) = F_t(a(t)) − 1 < F(a(t)) for 2 ≤ t ≤ N. **CORRECT.**
- Ordered pairs (a(t), a(t+1)), t ≥ 2, are distinct: a source's own outputs strictly increase. **CORRECT** (this is
  `term_pair_injOn` in Lean).
- (11): if a(t) ∈ [2^i, 2^{i+1}), a(t+1) ∈ [2^j, 2^{j+1}) and b_{t+2} ≥ i + r, then F(a(t)) > a(t+1) ≥ 2^j and
  F(a(t+1)) > a(t+2) ≥ 2^{i+r}. Hence the first entry lies in a set of size ≤ 2^{i+1}H/2^j, the second in a set
  of size ≤ 2^{j+1}H/2^{i+r}, and by pair injectivity the number of such t is ≤ 4H²2^{−r}. **CORRECT.** The
  scales cancel, which is the point of the argument.
- (12): at most L² choices of (i, j). **CORRECT.**
- (13): Σ_{t=2}^{N−2} Δ_t = b_{N−1} + b_N − b_2 − b_3 and b_2 + b_3 = ⌊log₂ 2⌋ + ⌊log₂ 1⌋ = 1;
  b_{N−1} + b_N ≥ 1 for N ≥ 5 because a(t) ≥ 3 for t ≥ 7 and a(4)=1, a(5)=2, a(6)=4. **CORRECT.**
- Final count: N − 3 ≤ A_0 + D ≤ A_0 + P = Σ_{r ≥ 0} A_r ≤ 8L²H². **CORRECT.** (In Lean I used the equivalent
  pointwise form 1 + Δ_t ≤ #{0 ≤ r ≤ L : r ≤ Δ_t} and summed; the negative Δ_t contribute ≤ 0 on the left.)
- (1), (2): M ≤ N − 1 by (9), so L = O(log N). **CORRECT.**

**Lean.** `lean/Landing/LDyadic.lean`:
- `FactorCounting.Dyadic.dyadic_abstract`: for any z with positive values ≤ M on [0, N], a horizon N₀ ≤ N,
  z(t+1) ≤ #{j ≤ N₀ : z(j) | z(t)} and distinct consecutive pairs from an index s on, one has
  (N − 1 − s) − (⌊log₂ z(s+1)⌋ + ⌊log₂ z(s)⌋) ≤ 8L²H², H over positions 0..N₀.
- `dyadic_a384336` (0-based formal statement, s = 1): N − 2 ≤ 8L²H² with H over positions 0..N and M bounding
  positions 0..N+1. With N' = N + 1 this is exactly (10).
- `dyadic_parent` (A124056, s = 0): N ≤ 8L²H² with H over positions 0..N and M bounding positions 0..N+1.

**Numerical.** (10) holds for N ∈ {5, 10, 10², …, 10⁵} in both sequences; at N = 10⁵ (A384336) the right side
is 3.4·10⁹ against N − 3 ≈ 10⁵, and H = 1481 ≈ 4.7√N, so the true harmonic mass is close to the proved order.

## 2. ANS-022A §4 and the window (5)

- (19) Q ≤ M < TQ. Each of the C_N(x) own outputs (x ≥ 3) is a distinct value ≤ M; the maximum M is an output of a
  source x_* with M < F(x_*) ≤ τ(x_*)Q. **CORRECT.** Numerical: e.g. N = 2·10⁵: Q = C_N(3) = 1100, M = 17,872, T = 64.
- (20), (21): the C_N(y) occurrences of y ≥ 3 have pairwise distinct predecessor values x with F(x) > y, so
  yC_N(y) < Σ_{x ≤ M} F(x) ≤ MH; then Cauchy–Schwarz on F(x_*) = Σ_{d|x_*} √(C/d)·√(dC). **CORRECT.**
- **Theorem 3** (lines 521–567). Own outputs of 3 are j + 2 at its j-th visit, of 4 are j + 4 (b_3 = 2, b_4 = 4, no
  proper divisor ≥ 3). Under W_2 (all large primes appear only as outputs of 3 and 4), the primes observed by time N
  are ≤ U_N + O(1), so o(U_N) occurrences of 3 have a prime predecessor. A predecessor x of 3 is odd with
  C_t(x) = 1 and P_t(x) = 0 (the output is 2 + P + C). For the j-th occurrence of 3, the outputs 3, …, j + 1 of the
  earlier visits of 3 have already occurred, so a composite x has all prime factors > j + 1 and x > j².
  Taking j = U_N − o(U_N) gives (31). **CORRECT.**
- Numerical remark (not a check of W_2): up to N = 2·10⁵ all 1100 predecessors of 3 are primes, no fresh composite
  occurs, and M ≈ 16 U_N, far below U_N². This is consistent with W_2 failing in the actual sequence; Theorem 3 says
  that W_2 would force a very different shape.
- (5): lower half is (31); upper half is (21) with H ≤ U^{ρ+o(1)} (ANS-019A (21)) and T = N^{o(1)} = U^{o(1)}.
  **CORRECT given** ANS-019A (21).

## 3. ANS-021A §2–§3

- (4), (5), (6): as in §1; (5) is Σ_d (C(d)/d) h_{⌊M/d⌋} ≤ H h_M. **CORRECT.**
- (8): among the N − 3 pairs t ∈ [2, N−2], those with a(t+1) ≤ R or a(t+2) ≤ R are at most 2RH (each position
  with value ≤ R kills at most two t, and there are ≤ RH such positions). For the rest both entries lie in
  D_R; for a fixed source x the distinct second entries lie in D_R ∩ [1, F(x) − 1], of size ≤ F(x)H/R; summing over
  x ≤ M gives ≤ MH²/R. **CORRECT.** (The min with C_N(x) in (7) is not needed.)
- (9): R = √(MH/2) balances 2RH = MH²/R = √(2M)H^{3/2}. **CORRECT.**
- (10): same with the 1/x weight and (5). **CORRECT.**
- "Only H ≫ N^{1/3} with M ≤ N": **CORRECT**; and with M ≤ TH² one gets (N − 3)² ≤ 8TH⁵, the 2/5 exponent. **CORRECT.**
- The heavy-divisor comparison N − 3 ≤ 2RH + MTH²/R. **CORRECT.**

## 4. ANS-019A §2–§4

**Lemma 1** (lines 87–198). **CORRECT.**
- Tail (2): with z = 3/2, Rankin's trick and Σ_{p ≤ N} 1/p ≤ e log(1 + log N) give a uniform bound
  ≪ y(3/2)^{−K}(log N)^5, so K_N = O(log log N) achieves ε_N = 1/(4h_N). Checked.
- From time 5 on, the counter of x ≥ 3 is b_x + P_t(x) + C_t(x) and rises by exactly one at each visit of a divisor
  d ≥ 3 of x; an own visit outputs the level it reaches. So each level in (b_x, L_N(x)] is reached once, by a
  proper-divisor event or by an own event whose output is that level. Since L_N(x) ≤ N − 1, (2) applies and
  (3) follows. Checked.
- Summation: Σ P_N(x)/x ≤ (h_N − 1)H*, Σ b_x/x ≤ 4h_N, coefficient 1 − ε_N h_N = 3/4, constant 4ε_N h_N = 1,
  so H ≤ (4/3)W + 16/3. Checked.

**Lemma 2** (lines 204–267). Events counted by r_N(x) map injectively (t ↦ t + 2) to positions with value ≤ Q_N, so
Σ r ≤ A_{N+2}(Q); splitting W at Q and partial summation give W ≪_s (U+1)F_N Q^{s−1}. **CORRECT.** Formula (9)
(b > 1) and the comparison (10) are **CORRECT**.

**§4.1.** Checked:
- the Dirichlet identity Σ w_κ(x)x^{−s} = ζ(s)/(1 − κ(ζ(s) − 1)) (from w = 1 + κ(w ∗ 1 − w));
- the pointwise bound w_R(x) ≤ (1+R)^{Ω(x)}Ω(x)! (also numerically for R ∈ {1, 2, 5, 20}, x ≤ 3000);
- the crossing inequality C_N(x) ≤ κP_N(x) + B_N (levels in Φ_N are reached by proper-divisor events or by own
  outputs in Φ_N, and the latter number ≤ G_{K_N}(N + 1));
- Φ_N has density → 1/2 (the complement of 3ℕ ∪ 4ℕ has density 1/2; the high-Ω part has density ≤ ε_N).

I did **not** re-derive (14) beyond its recursion arithmetic (log M_k ≤ log M_{k−1} + O(k) gives O(k²)); it rests on
the supplied W_2 inputs "prime avoidance outside S" and the nonemitter inversion C ≪ (P+1)log(P+2), which come
from earlier reports. Only the form N^{o(1)} at k = K_N is used.

**§4.2.** (18) with R = (MT)^{2/3}H^{1/3}: 2RH + (MTH/R)² = 3(MT)^{2/3}H^{4/3}. **CORRECT.** Same as the Lean
`harmonic_pairs`.

**§4.3.** H ≤ (U+1)^sN^{o(1)} with H ≥ N^{1/4−o(1)} gives U ≥ N^{1/(4s)−o(1)}, s ↓ ρ. (21) and (22)
(A_N(X) ≤ XH_N) **CORRECT**.

**§4.4.** (23), (24) **CORRECT** (exponent 7a > 1 because 1/(4ρ) > 1/7; for 4, an odd predecessor has P ≤ 1, and the
primes ≤ V_t − O(1) have two visits each). Cosmetic: in the display bounding ζ(7/4), the six rounded terms sum to
exactly 2 (1 + 0.3 + 0.15 + 0.09 + 0.06 + 0.4); the strict inequality comes from 2^{−7/4} = 0.2973 < 0.3 etc.
Numerically ζ(7/4) = 1.9623.

The improvement in ANS-022A makes ANS-019A §4.2 obsolete; with H ≥ N^{1/2−o(1)}, §4.4 improves
(1/(2ρ) > 1/4, so Ω ≤ 3 for late fresh-composite predecessors of 3 by the same argument; I did not check
whether ANS-022A states this).

## 5. Programs

- `programs/check_ans024.py`: (8), (9), (19)–(21), Theorem 1 for both sequences, distinctness of pairs, the
  structure of predecessors of 3, w_R bound, ζ(7/4). Output ends "ALL OK" for N ≤ 200,000.
