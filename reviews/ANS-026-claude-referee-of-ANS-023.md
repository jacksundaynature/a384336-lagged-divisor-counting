# Referee report on ANS-023A and ANS-023B (single-logarithm harmonic bound, the 1/2 barrier, outside-S transfer)

Referee: Claude (Anthropic), an AI system; the reports refereed here were written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06.

Labels:
- **CORRECT**: every step re-derived before reading the author's justification of it.
- **CORRECT given X**: the step is correct; it uses an earlier W_2 input X that I did not re-derive in this round.
- **GAP**: a step not justified as written (with a repair when I have one).
- **WRONG**: false as written (with a counterexample).
- **Lean**: machine-checked; axioms only propext, Classical.choice, Quot.sound.
- **Numerical**: checked by a program written from the definitions (`a(1)=1, a(2)=2, a(t+1)=Σ_{d|a(t)} C_t(d) − 1`),
  not from the author's code: `programs/check_ans026.py` (N ≤ 200,000) and
  `check_ans026_constants.py` (mpmath, 40 digits). Both end with "ALL OK".

Indexing: 1-based as in the reports. `C_N(x) = #{t ≤ N : a(t) = x}`, `H = Σ C_N(x)/x`, `F(x) = Σ_{d|x} C_N(d)`,
`M = max_{t ≤ N+1} a(t)`, `G = Σ_{x ≤ M} F(x)/x`, `𝔥_m = Σ_{j ≤ m} 1/j`, `T = max_{t ≤ N} τ(a(t))`, ζ(ρ) = 2.

## Summary

| Item | Verdict |
|---|---|
| **ANS-023A** Theorem 1: N − 3 ≤ eHG ≤ e𝔥_M H² (unconditional), and (5) | **CORRECT**; **Lean** with constant 4 for e (`FactorCounting.Harm2.harm_a384336`, `harm2_a384336`, `harm2_a384336_log`; also A124056: `harm2_parent`); numerical for all 5 ≤ N ≤ 200,000 |
| ANS-023A (2), (3), (6) per-source count, (7) telescoping incl. N = 5, (8) layer cake, (9) | **CORRECT** (each step separately; (6) and (9) are Lean lemmas `Yz_card`, `Gz_le`) |
| ANS-023A §3 (10): no constant-factor saturation at many thresholds | **CORRECT** |
| ANS-023A Prop. 2: construction, (12), (13), (14), (15), (16), properties 1–5, Euler-type traversal | **CORRECT**; numerical for q = 11, 23, 47, 191 |
| ANS-023A (18): H^b_{⌊αN⌋}/H^b_N → 1 | **GAP (repaired below)**: the order in which the greedy traversal exhausts the vertices is asserted, not proved. Repaired by a short induction; the repaired statement is checked numerically for q ≤ 191 |
| ANS-023A (19): first mismatch with the recurrence at t = 6 | **CORRECT**; numerical |
| ANS-023A §5 (20), LP (21)–(23), (24) | **CORRECT** (the LP algebra; the LP as a model of the sequence is heuristic, as the author says) |
| ANS-023A §6.1 (25)–(28) | **CORRECT given** low→low = o(N) for θ < 1/2 (ANS-019B), Q ≤ UN^{o(1)}, H ≤ U^{ρ+o(1)} |
| ANS-023A §6.2 (29)–(33) | **CORRECT given** the density cutoff (29) and M ≤ TH² (ANS-021A, refereed in ANS-024) |
| ANS-023A §6.3 (34)–(37) and the remark that G ≥ P_H/M cannot be inserted into N ≤ eHG | **CORRECT**; numerical constants |
| **ANS-023B** §2: (4)–(6) Hölder, (7) H ≤ (4/3)W + 16/3, (8), (9) mixed bound | **CORRECT given** (1)–(3) of ANS-023B (W_2 crossing estimate, low-Ω successor bound); I re-derived (7) and get the slightly better constant 5 |
| ANS-023B §2.3 (10) and its table | **CORRECT**; numerical |
| ANS-023B §3.2 (13)–(16), σ₀, σ₄, σ₀ < ρ | **CORRECT**; σ₀, σ₄ numerical (mpmath, 40 digits, agree to all 15 printed digits) |
| ANS-023B §3.3 (18), (19) and the critique of the "bare coefficient abscissa" | **CORRECT**; (19) table numerical |
| ANS-023B §3.4 (21), (22), (23) | **CORRECT**; (22) also checked exactly for n ≤ 3000, κ ∈ {1/2, 1, 3/2, 2} |
| ANS-023B §4 (24)–(26), (27), (28), (29), (30); λ, β | **CORRECT given** (1) and (3); λ, β numerical (agree to 15 digits) |
| ANS-023B §5 (31), (32) | **CORRECT** (unconditional) |
| ANS-023B (33), (34), (35) | **CORRECT given** H ≤ U^{ρ+o(1)} and (1) |
| ANS-023B (36), (37) | **CORRECT given** (2) |
| ANS-023B (38) (unconditional), (39) | **CORRECT**; (39) **given** (29); ρ + β = 3.0719464633 numerical |
| ANS-023B §5.5 (40), (41) | **CORRECT given** W_2 inputs (M_t ≤ U_t^{2ρ+o(1)}, V ∼ √U from ANS-010 (11)); **GAP in labelling**: §5.5 does not say it is conditional on W_2 |
| ANS-023B §6.1 (42), §6.2 table | **CORRECT**; numerical |

No WRONG items. One GAP with a repair (ANS-023A (18)) and one labelling GAP (ANS-023B §5.5).

## 1. ANS-023A §2, Theorem 1 (lines 89–185)

I derived the argument myself from the statement before reading the proof.

- **(2), (3).** Σ_{x≤Z} F(x) = Σ_d C_N(d)⌊Z/d⌋ ≤ ZH for every Z ≥ 1. **CORRECT.** (Lean: `sum_Dz_le` in LDyadic.)
- **(6).** For an event at t (2 ≤ t ≤ N−2) with x = a(t), y = a(t+1), z = a(t+2): y = F_t(x) − 1 ≤ F(x) − 1 since t ≤ N,
  and z = F_{t+1}(y) − 1 < F(y) since t+1 ≤ N. With z ≥ ux, F(y) > ux. Pairs (a(t), a(t+1)), t ≥ 2, are distinct,
  so the events with first value x inject into {y ≤ F(x) − 1 : F(y) > ux}, of size ≤ (F(x)−1)H/(ux) by (3)
  (zero if F(x) = 1). Summing over the distinct first values x ≤ M gives A(u) ≤ HG/u. **CORRECT.**
  Numerical: max_u uA(u)/(HG) ≤ 0.16 at all sample N (it is attained at some u = r_t; all r_t were tested).
- **(7).** Σ_{t=2}^{N−2} log r_t = log(a(N−1)a(N)) − log(a(2)a(3)) = log(a(N−1)a(N)/2), N − 3 terms. At N = 5:
  a(4)a(5) = 1·2 = 2; at N = 6: a(5)a(6) = 8; for N ≥ 7 both factors are ≥ 3, because 1 and 2 never occur after
  position 5 (for t ≥ 5, F_t(x) ≥ C_t(1) + C_t(x) ≥ 4 when x ≠ 1, and by induction the source is never 1). Then
  w_t = (1 + log r_t)_+ ≥ 1 + log r_t. **CORRECT.** Numerical: a(t) ≥ 3 for 6 ≤ t ≤ 200,001.
- **(8).** ∫_{1/e}^∞ 1[r ≥ u] du/u = (log r + 1)_+, so Σ w_t = ∫_{1/e}^∞ A(u) du/u ≤ HG ∫_{1/e}^∞ u^{−2} du = eHG.
  **CORRECT.** (The choice 1/e maximizes c·log(1/c).) Numerical: the step-function integral equals Σ w_t at every
  sample N.
- **(9).** G = Σ_d C_N(d)/d · 𝔥_{⌊M/d⌋} ≤ 𝔥_M H. **CORRECT.** Numerical: G from its definition equals the right-hand
  identity at all sample N (relative error < 1e−9).
- **(5).** 𝔥_M ≤ 1 + log M and M ≤ N − 1 (a(t+1) ≤ t − 1). **CORRECT.**

Numerical (all 5 ≤ N ≤ 200,000): N − 3 ≤ eHG and G ≤ 𝔥_M H hold; max (N−3)/(eHG) = 0.0666 (at small N);
at N = 200,000: H = 2408.382441, M = 17872, G = 18493.4336, (N−3)/(eHG) = 0.00165, (N−3)/(e𝔥_M H²) = 0.00122.
My values at N = 10⁴, 10⁵ agree with the author's table §7.1 (H, M, and the ratio 1/210.587).

**Lean.** `lean/Landing/LHarm2.lean` proves a discrete form with 4 in place of e:
thresholds 2^r (r ≥ 0) applied to the floor-logarithm increments ⌊log₂ a(t+2)⌋ − ⌊log₂ a(t)⌋ (the telescoping of
LDyadic), and the per-source count "#{y ≤ F(x) : F(y) ≥ 2^{⌊log₂ x⌋+r}} ≤ 2F(x)H/(x2^r)", which gives
#{t : increment ≥ r} ≤ 2HG/2^r and Σ_r ≤ 4HG. The floor-log telescoping needs only ⌊log₂ a(N−1)⌋ + ⌊log₂ a(N)⌋ ≥ 0,
so the fact that 1, 2 do not return is not needed in Lean. Statements (0-based in Lean, N' = N + 1):
`harm_a384336 : N − 2 ≤ 4·H·G`, `harm2_a384336 : N − 2 ≤ 4·𝔥_M·H²`, `harm2_a384336_log : N − 2 ≤ 4(1 + log M)H²`,
i.e. N' − 3 ≤ 4𝔥_M H_{N'}². `harm2_parent : N ≤ 4𝔥_M H²` for A124056.

## 2. ANS-023A §3 (lines 187–211)

(10): Σ_{2^j < F} 2^j < 2F, hence Σ_j 2^j D_j(Z) < 2Σ_{x≤Z} F(x) ≤ 2ZH, and k thresholds with D_j ≥ cZH/2^j force
kc < 2. **CORRECT.** The comment that exponent saturation needs only one bulk scale is consistent with Prop. 2.

## 3. ANS-023A §4, Proposition 2 (lines 213–390)

I rebuilt the words from the description (not from the author's code) for q = 11, 23, 47, 191 and checked:

- (12) N = q² − 4q + 11, and the last term b(N+1) = q. **CORRECT.**
- (13) exact terminal counts, and (14) H^b_N exactly (rational arithmetic). **CORRECT.** H^b_N = 18.012229 (q = 11),
  51.211788 (23), 136.479206 (47), 823.022980 (191), as in the author's table for 11, 47, 191.
- (15) for every x ≤ 4(q+1), and (16) for every 5 ≤ R ≤ q. **CORRECT.**
- Properties 1–3 at every source position t ≥ 2: strictly increasing outputs per source, b(t+1) ≤ F^b_t(b(t)) − 1,
  b(t+1) ≤ t − 1, ordered pairs distinct. Property 4 follows from 3 (two equal longer words have equal first pairs).
  Property 5 (the counter-sum identity and ≤ ZH) at the terminal horizon for Z < 2(q+1); it holds for any word.
  **CORRECT.**
- The claimed output lists (source 3: 3,…,q; source 4: 3,…,q+1; m ∈ B: 3, 4, 5, …, q) and "b(t+1) = C_t(x) + 2
  except at the jump from r". **CORRECT.** Hand check of the traversal part: the k-th exit of m ≠ q follows its
  k-th traversal arrival, when C_t(m) = 2 + k, and goes to 4 + k.
- Euler-type traversal: the complete digraph with loops on B is balanced (in = out = n); a greedy walk can only
  get stuck at its start q; at that moment every edge v → q is used; the walk uses each vertex's out-edges in
  increasing order and v → q is the last one; so all n² edges are used. **CORRECT.**
- (17) and the row budgets. **CORRECT** (trivial).
- (19): the first mismatch is at t = 6, source 4, output 3, recurrence value 5, for every q tested. **CORRECT.**

**(18): GAP, repaired.** The text (lines 362–366) says "After the first k smallest graph vertices have been exhausted, the
traversal has used 2nk − k² edges" and then "These vertices are exhausted before αN". The first sentence only counts
the edges incident to the k smallest vertices; what is needed is that the walk exhausts them *first*, i.e. after
exactly 2nk − k² traversal edges. This is true, by induction on k (write V_k = {5, …, k+4}, n = q − 4):

> Claim. For 0 ≤ k < n, after exactly 2nk − k² traversal edges the walk is at q and the used edges are exactly the
> edges incident to V_k. Step: let v = k + 5. At q the smallest unused target is v, so q → v. At v the smallest unused
> target is v (loop). Then for w = v+1, …, q−1: v → w, and at w the smallest unused target is v (all w → V_k are
> used), so w → v. Finally v → q. This uses 1 + 1 + 2(q − v − 1) + 1 = 2(n − k) − 1 edges, all incident to v, and
> after it every edge incident to v is used (in-edges from q, v, w ∈ (v, q), and from V_k earlier). Since
> 2n(k+1) − (k+1)² − (2nk − k²) = 2(n − k) − 1, the claim follows. (For v = q the round is the single loop q → q.)

Numerically, for q = 11, 23, 47, 191 the k smallest vertices are exhausted after exactly 2nk − k² traversal edges for
every k < n. With k = ⌊cn⌋ and 2c − c² < α, the time 4q − 4 + 2nk − k² is < αN for large q, and the contribution
(q − 2)Σ_{x=5}^{k+4} 1/x = q log q + O_α(q) gives (18). With this repair (18) is **CORRECT**. Numerically the
convergence is slow: H^b_{⌊N/2⌋}/H^b_N = 0.684, 0.703, 0.741, 0.806 for q = 11, 23, 47, 191.

The conclusion of Prop. 2 — pair injectivity, increasing outputs, the upper envelope F_t − 1, source budgets,
longer-word distinctness and the time-dependent counter identities do not imply H ≥ N^{1/2+δ} — is **CORRECT**:
H^b ∼ q log q = N^{1/2+o(1)}. These words are not trajectories (19) and not W_2 configurations (U ≍ M ≍ q).

## 4. ANS-023A §5 (lines 392–480)

- (20): a triple with bins (i, j, k) is determined by its first pair; the first value lies in S_ij (F(x) > y ≥ 2^j)
  and the second in S_jk; the start position has value in S_ij and the middle one in S_jk. **CORRECT.**
- (21)–(23): c_i ≤ d_{i+1} and d_i + c_i = 1 give d_i + d_{i+1} ≥ 1, so Σd ≥ r/2; the superlevel constraints
  telescope cyclically to Σd ≤ rh; hence h ≥ 1/2, and (22) is feasible (checked exactly for r ≤ 8; it is feasible for
  every r by inspection). **CORRECT.** (24) at (22): (k+1)/2 ≥ 1. **CORRECT.**
- The LP is a heuristic model of the sequence; the author says so. The rigorous counterpart is Prop. 2.

## 5. ANS-023A §6 (lines 482–669)

- **§6.1 (25), (26).** If LL = o(N) and HH = o(N), the transitions alternate, there are N/2 − o(N) low-source
  positions, each successor is ≤ Q, so H_{N+1} ≥ (N/2 − o(N))/Q. With Q ≤ UN^{o(1)}: h ≥ 1 − θ; with h ≤ ρθ:
  θ ≥ 1/(1+ρ) = 0.3664819643 (numerical). Since ρ > 1, 1/(1+ρ) > 1/(2ρ). **CORRECT given** "LL = o(N) for θ < 1/2"
  (ANS-019B), the uniform low-source bound Q ≤ UN^{o(1)} and the transfer H ≤ U^{ρ+o(1)}.
- **(27), (28).** Low-source positions inject (t ↦ t+1) into positions ≤ N+1 with value ≤ Q, and
  A_{N+1}(Q) ≤ QH_{N+1}. If θ(1+ρ) < 1 then L_N = o(N); the number of HL transitions is at most the number of low
  positions, also o(N); so D_HH = N − o(N). **CORRECT given** the same inputs.
- **§6.2 (29)–(33).** For x ≥ 3, F(x) − 1 = C_N(x) + P(x) + 2 + 2·1_{2|x} (C(1) = 3, C(2) = 2). The high outputs of a
  source are distinct integers < F(x) ≤ N with Ω > K, at most ε(F(x) − 1) of them. Summing over V_H and R_H ≤ N gives
  (30). (31): Σ_{d≥3} C(d)·#{x ∈ V_H : d | x, d < x} ≤ Σ C(d)⌊M/d⌋ ≤ MH. (32), (33) follow; with ε⁻¹ subpower the
  exponent is 1/3. **CORRECT given** (29) (the uniform density cutoff of ANS-019A Lemma 1) and M ≤ TH².
- **§6.3 (34)–(37).** θ ≥ 1/(2ρ) from h ≥ 1/2 and h ≤ ρθ; (36) satisfies every line of (34) (checked; μ + h ≥ 1
  ⇔ ρ ≤ 2). 1/ρ − 1/2 = 0.0784870258 (numerical). G ≥ Σ_{x∈V_H} P(x)/x ≥ P_H/M, and a lower bound on G cannot be
  used in the upper bound N ≤ eHG. **CORRECT.**

## 6. ANS-023B §1–§2 (lines 68–290)

- **(2)**: Σ_x x^{−s} Σ_{d|x, d<x} C(d) = (ζ(s) − 1)D_s. **CORRECT given** (1) (ANS-019A (11)).
- **(4)–(6)**: Σ_{x≤X} C/x ≤ X^{s−1}D_s; tail ≤ N/X; Hölder with exponents s, s/(s−1) on
  (C/x^s)^{1/s}·C^{1−1/s} = C/x gives H ≤ D_s^{1/s}N^{1−1/s}; then U ≥ N^{1−s/2}, 1 − ρ/2 = 0.1356763805. **CORRECT.**
- **(7)**: For x ≥ 3 the visits of x are at positions ≥ 6 (a(6) = 4 is the first value ≥ 3), so
  C(x) = r(x) + (#high-successor visits) ≤ r(x) + ε(C(x) + P(x) + b_x). Weighted sum over x ≥ 3 with
  Σ_{x≥3} P(x)/x ≤ (𝔥_N − 1)(H − 4) (multiples dk ≤ M ≤ N) and ε = 1/(4𝔥_N): (1 − ε) − ε(𝔥_N − 1) = 1 − ε𝔥_N = 3/4,
  so (3/4)(H − 4) ≤ W + εΣ_{3≤x≤M} b_x/x ≤ W + ε(2𝔥_M + 𝔥_{⌊M/2⌋}) ≤ W + 3/4. Hence H ≤ (4/3)W + 5 ≤ (4/3)W + 16/3.
  **CORRECT given** the uniform cutoff (ANS-019A Lemma 1). The author does not write this computation out; it is
  short and I record it here.
- **(8)**: each counted event has a low successor a(t+1), so a(t+2) ≤ Q; t ↦ t + 2 is injective; A_{N+2}(Q) ≤ Q^sD_s.
  **CORRECT given** (3).
- **(9)**: W ≤ (Σ r x^{−s})^{1/s}R^{1−1/s} ≤ D_s^{1/s}R^{1−1/s}, and with R ≤ Q^sD_s this is D_sQ^{s−1} ≤ U^sN^{o(1)}.
  **CORRECT given** (2), (3).
- **(10)** and table: crossover θ = 1/(ρ+1); all table entries reproduced (numerical). At θ = 1/(2ρ) the mixed bound
  gives exponent 1/2, so no improvement of 1/(2ρ). **CORRECT.** D_s ≥ N/M^s: **CORRECT.**

## 7. ANS-023B §3 (lines 292–483)

- **(13)**: m(n) counts ordered prime words with product n, so Σ m(n)n^{−s} = Σ_k P(s)^k. **CORRECT.**
- **(14)**: 3-branch 3^{−s}/(1 − P(s)); 4-only branch: n coprime to 3 gives words over primes ≠ 3, so
  4^{−s}/(1 − P(s) + 3^{−s}). **CORRECT.**
- **(15), (16)**: P is strictly decreasing on (1, ∞), → ∞ at 1⁺, → 0 at ∞; for real s with P(s) ≥ 1 the series
  diverges. **CORRECT.** σ₀ = 1.3994333287263303182…, σ₄ = 1.2849956737937831096… (mpmath, 40 digits; agree with the
  report). P(ρ) = 0.62037… < ζ(ρ) − 1 = 1, so σ₀ < ρ. **CORRECT.**
- **(17)**: as (4). **CORRECT.**
- **(18), (19)** and table: reproduced (1.399433329, 1.909726742, 2.597385127, 3.671543935, 6.737959609). P(s) ≥ 2^{−s}
  forces s > log₂ ℓ. **CORRECT.** The critique "fixed-x bounds with (log U)^{Ω−1} factors do not give a uniform
  moment estimate" is **CORRECT**; (20) is correctly labelled as not established.
- **(21)**: q_κ(n) = Σ over ordered factorizations into r factors > 1 of κ^r; generating function as stated.
  **CORRECT.**
- **(22)**: sorting primes inside each factor and marking the r − 1 cuts among the k − 1 gaps is injective; total
  weight Σ_r C(k−1, r−1)κ^r = κ(1+κ)^{k−1}. **CORRECT.** Checked exactly for 2 ≤ n ≤ 3000, κ ∈ {1/2, 1, 3/2, 2}.
  (23) from κ(1+κ)^{k−1} ≤ (1+κ)^k ≤ ℓ^k. **CORRECT.**

## 8. ANS-023B §4 (lines 485–606)

- **(24)**: for (m, 6) = 1 all divisors are coprime to 6; Σ_m m^{−s}Σ_{d|m, d<m} C(d) = (Z(s) − 1)D₀. **CORRECT given** (1).
- **(25)**: proper divisors of 2m are 2d (d | m, d < m) and d (d | m, including d = m); they give (Z − 1)D₁ and
  2^{−s}Z·D₀. **CORRECT given** (1).
- **(26)**: for s > λ, Z(s) < 2, choose κ with κ(Z(s) − 1) < 1 and solve the triangular system. **CORRECT given** (1)
  (for fixed κ > 1 close to 1).
- **(27)**: the complement of S is divisor-closed, so the computation of (7) restricted to x ∉ S goes through with
  H^out − 4 = Σ_{x∉S, x≥3} C(x)/x. **CORRECT given** the cutoff.
- **(28), (29)**: Hölder on r_out ≤ C restricted to x ∉ S; exponents 1/s + (t+1)(1 − 1/s) → ρ + 1 − ρ/λ = β, and
  1/λ, 1 − 1/λ. **CORRECT given** (1), (3).
- λ = 1.2478072084877950845…, β = 1.3432992243051817275… (mpmath; agree with the report).
- At θ = 1/(2ρ): min(βθ, θ/λ + 1 − 1/λ) = 0.3885405865 (numerical). **(30)**: H^out ≥ N^{1/2} needs both branches
  ≥ 1/2: θ ≥ max(1/(2β), 1 − λ/2) = max(0.37222, 0.37610) = 1 − λ/2 = 0.3760963958. **CORRECT.**

## 9. ANS-023B §5 (lines 608–773)

- **(31)** (unconditional): the occurrences of x ≥ 3 have distinct predecessor values y (pair injectivity at
  positions ≥ 2) with F(y) > x, so C(x) ≤ #{y ≤ M : F(y) > x} ≤ MH/x; x = 1, 2 directly. **CORRECT.**
- **(32)** (unconditional): M = a(t*+1) with t* ≤ N, so M < F(x*); some divisor d has C(d) > M/τ(x*) ≥ M/T;
  C(d) ≤ dH and dC(d) ≤ MH give M/(TH) < d < TH. **CORRECT.**
- **(33)**: **CORRECT given** H ≤ U^{ρ+o(1)} and T = N^{o(1)} = U^{o(1)} (U ≥ N^c under W_2).
- **(34)**: iterating (1) gives C(d) ≤ B·Σ_{e|d} q_κ(e) ≤ B·τ(d)·max_e q_κ(e) and (22) gives q_κ(e) ≤ k!(1+κ)^k.
  **CORRECT given** (1). **(35)**: k ≤ log₂ N gives log k ≤ log log N + O(1), and o(log N) = o(log U). **CORRECT given**
  the same.
- **(36), (37)**: Σ_{d|x*, d≤X} C(d) ≤ X·h(X) ≤ X^sD_s; the tail has ≤ T terms each < MH/X; optimizing X gives
  M ≤ UH^sN^{o(1)}. **CORRECT given** (2). (Weaker than M ≤ TH² under the transfer, as stated.)
- **(38)** (unconditional): Cauchy–Schwarz F(x*)² ≤ (Σ_{d|x*} C(d)/d)(Σ_{d|x*} dC(d)) ≤ H^out·T·MH, as every divisor
  of x* ∉ S is outside S. **CORRECT.** **(39)**: **CORRECT given** (29) and the transfer; ρ + β = 3.0719464633 < 2ρ =
  3.4572944780 (numerical).
- **(40)**: a late composite predecessor x of 3 has F_t(x) = 4 ≥ C_t(1) + C_t(x) + P_t(x) + 2·1_{2|x}, so x is odd,
  C_t(x) = 1, P_t(x) = 0; the visits of 3 output 3, 4, 5, … consecutively, so every prime ≤ U_t + 2 has occurred and
  cannot divide x; with x ≤ M_t ≤ U_t^{2ρ+o(1)}, 2ρ < 4, Ω(x) ≤ 3. **CORRECT given** M_t ≤ U_t^{2ρ+o(1)} (a W_2
  consequence, ANS-022A (5)).
- **(41)**: F_t(x) = 5 forces x odd and P_t(x) ≤ 1; the k-th visits of 3 and 4 output k + 2 and k + 4, so every prime
  ≤ V_t + 4 has occurred twice and cannot divide x; V_t ∼ √U_t (ANS-010 (11), under W_2) and 7/2 > 2ρ give Ω ≤ 6.
  **CORRECT given** those W_2 inputs. The hypothetical M ≤ U^{2+o(1)} variants (semiprimes; Ω ≤ 4) also check.
- **GAP (labelling only).** §5.5 (line 746 on) does not state that (40), (41) are conditional on W_2 (they use M ≤ U^{2ρ+o(1)}
  and V ∼ √U). The summary list at the top of ANS-023B does not list them, so no stated result is affected.

## 10. ANS-023B §6 (lines 775–839)

- **(42)**: bin i has 2^i integers; the superlevel bounds give 2^{i+1−j}H and 2^{j+1−i−r}H; the four products are as
  displayed. **CORRECT.** At r = 0 and 2^i, 2^j ≍ H every term is ≍ H². **CORRECT.**
- §6.2 table: 1/4, 1/(2+ρ) = 0.268193781, 2/(2+3ρ) = 0.278321211, 1/(2ρ) = 0.289243513 (numerical). The third row uses
  (N−3)² ≤ 8MH³ (ANS-021A (10), refereed CORRECT in ANS-024). **CORRECT.**

## 11. What the two reports establish (status after this review)

- Unconditional: N − 3 ≤ eHG ≤ e𝔥_M H² (paper proof, CORRECT); N − 3 ≤ 4HG ≤ 4𝔥_M H² for A384336 and N ≤ 4𝔥_M H²
  for A124056 (**Lean**). So H_N ≥ √((N−3)/(4(1 + log M))), one logarithm instead of L².
- The exponent 1/2 is a barrier for every argument that uses only pair injectivity, increasing outputs, the upper
  envelope F_t − 1, source budgets, longer-word distinctness and time-dependent counter identities (Prop. 2,
  CORRECT with the repaired (18)); the scale-flow LP has optimum exactly 1/2.
- Under W_2: H^out ≤ N^{o(1)} min{U^β, U^{1/λ}N^{1−1/λ}}, β = 1.3432992243; a maximum generated outside S satisfies
  M ≤ U^{ρ+β+o(1)} = U^{3.0719464633+o(1)} (CORRECT given the W_2 inputs (1), (3)).
- The W_2-conditional lower exponent for U stays 1/(2ρ) = 0.2892435129.

## Not refereed

- ANS-023A §7 (the author's own numerical tables beyond the values I reproduced: §7.2 capacity ratios, §7.3 temporal
  ratios of the actual sequence, §7.5 incidence slack) and §8 (its verdicts on the request and on ANS-022A, except
  where they coincide with items above), §9.
- ANS-023B §7 (numerical audit tables: head/tail split, M-source table, coefficient sums) and §8 (verdicts on
  the request), §9, §10.
- The W_2 inputs used as "given": ANS-023B (1) (ANS-019A (11)), (3) (uniform low-Ω successor bound), the uniform
  Ω-cutoff of ANS-019A Lemma 1, ANS-019B "LL = o(N) for θ < 1/2", V ∼ √U (ANS-010).
- The external searches reported by the author (not repeated).
