# Referee report on ANS-037 (weighted moments of the 2,3-smooth family; repeat arrivals)

Referee: Claude (Anthropic), an AI system; the report refereed here was written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06. Labels as before. W_2 = "5 occurs finitely often"; s = 1.45 = 29/20.
The crossing estimate C_N(n) ≤ B_N + κΣ_{d|n,d<n}C_N(d), B_N ≤ U^{1+o(1)}, any fixed κ > 1, is used as refereed in
ANS-036 §1 (its W_2 inputs are in Lean).

## Summary

| Item | Verdict |
|---|---|
| (3) H ≪ (D_s + 1)U^{s−1+o(1)} | **CORRECT** (extraction + Hölder) |
| (4) completely multiplicative weighting lemma | **CORRECT** (unconditional) |
| (5) Σ C_N(2^a3^b)/(2^a3^b)^{1.45} ≤ U^{1+o(1)}, no rank restriction | **CORRECT**; Z₂₃(1.45) < 10⁶/503868 = 1.98465 < 2 checked |
| (6), (7) the k(n) ≤ K part | **CORRECT**; all rational bounds checked |
| (8) the v₂(n) ≤ K part | **CORRECT**; bound 26126189/13486500 = 1.93721 < 2 checked |
| (9), (10) with δ = 1/(40 log 1000); mass on R_U ≥ U^{1.05−o(1)} | **CORRECT** (1000^{δ log U} = U^{1/40}; 1.5 − 0.45 = 1.05 > 41/40 = 1.025) |
| (11) ⇒ contradiction (H ≤ U^{59/40}) | **CORRECT** as an implication; (11) itself is unproved, as stated |
| (12), (13) row envelopes, w_{a,b} ≤ q^{a+b}C(a+b, b) | **CORRECT** |
| §4.2 late cubic suppliers and their heavy divisors are not odd prime powers | **CORRECT given** M ≤ U^{2ρ+o(1)}, H ≤ U^{ρ+o(1)} at time t (ANS-036) |
| §6.1 D(A(x)) = 9 + 4e; the e = 1 word 3E 6E 18A 20E 21E 24B | **CORRECT** |
| (23) the ten (D₂, D₃) pairs; both extra arrivals before A(qr) | **CORRECT** |
| (24) the delayed word 3E 9E 12E 15A 18E 20B | **CORRECT** for the local automaton (the clock order uses V ∼ √U, as stated) |
| §6.4 objection to "3H(1 − o(1)) cubic events by tick H" | **CORRECT** |
| §6.5 the parameter a | **CORRECT** |

No WRONG, no GAP.

## 1. §2–§3

- **(3).** Extraction: H ≤ (4/3)Σ r(n)/n + O(1), R = Σ r(n) ≤ A_{N+2}(Q) ≤ Q^s(D_s + 2) with Q ≤ U^{1+o(1)}; Hölder
  Σ r(n)/n ≤ D_s^{1/s}R^{1−1/s} ≤ (D_s + 2)Q^{s−1}. **CORRECT.**
- **(4).** Multiply the crossing inequality by w(n)n^{−s} and sum; complete multiplicativity factors the proper-divisor
  term as (Z_w(s) − 1)·Σ C(d)w(d)d^{−s}. **CORRECT.**
- **(5).** 2^{−1.45} = 0.36602 < 0.367 (equivalently 2^{29}·367^{20} > 1000^{20}); 3^{−1.45} = 0.20330 < 0.204;
  1/(0.633·0.796) = 1.98465 < 2, so κ(Z₂₃ − 1) < 1 for κ close to 1. **CORRECT.** σ₂₃ = 1.43528 as in ANS-025A.
- **(6), (7).** Σ_{p≥5} p^{−s} < ∫₄^∞ t^{−s}dt = (20/9)4^{−9/20} < 20/9; times z/(1 − z) = 1/999 gives < 20/8991;
  e^x ≤ 1/(1 − x) gives the factor 8991/8971; Z_w < 749250000/376683319 = 1.98907 and
  κ(Z_w − 1) < 0.99006 with κ = 1.001. **CORRECT.** (7) by z^{−K}. The o(1) is from B_N only, independent of K.
  **CORRECT.**
- **(8).** Z_{w₂}(s) = ζ(s)(1 − 2^{−s})/(1 − z2^{−s}); ζ(s) < 1 + 0.367 + 0.204 + (20/9)3^{−9/20} with
  3^{−0.45} = 0.6100 < 2/3; product < 1.93721. **CORRECT.**
- **(9), (10).** With K = ⌊δ log U⌋, 1000^K ≤ U^{δ log 1000} = U^{1/40}; the complement of R_U is covered by (7) ∪ (8):
  ≤ U^{41/40+o(1)}. From N ≥ (2 − o(1))U³ and N ≤ 4𝔥_M H² (Lean), H ≥ U^{3/2−o(1)}; by (3),
  D_{1.45} ≥ H·U^{−0.45−o(1)} ≥ U^{1.05−o(1)} > U^{1.025}. So the mass on R_U is ≥ U^{1.05−o(1)}. R_U ⊂ 4ℕ ⊂ S for
  large U and Ω > 2δ log U there. **CORRECT.**
- **(11) ⇒ contradiction.** D_{1.45} ≤ U^{41/40+o(1)} would give H ≤ U^{41/40+9/20} = U^{59/40} < U^{3/2}. **CORRECT**
  as an implication.

## 2. §4

- **(12), (13).** The rectangular recursion gives W = 1/((1−X)(1−Y)) + κ(1/((1−X)(1−Y)) − 1)W, hence
  W = 1/(1 − qX − qY + qXY) (q = 1 + κ); the coefficient of Y^b is q^b(1 − X)^b/(1 − qX)^{b+1}; since
  (1 − X)/(1 − qX) = 1 + κΣ q^{a−1}X^a is coefficientwise ≤ 1/(1 − qX), the coefficient of X^a is ≤ q^{a+b}C(a+b, b).
  Check: w_{a,1} = q^a(q + κa). **CORRECT.**
- **§4.2.** For prime powers the envelope is exactly q^j (w_j = 1 + κΣ_{i<j} q^i = q^j). A designated heavy divisor
  d = p^j (p ≥ 3) with C_t(d) ≥ u^{3−o(1)} and C_t(d) ≤ u^{1+o(1)}q^j (q = 2.001) needs q^j ≥ u^{2−o(1)}, so
  d ≥ 3^j ≥ u^{2 log 3/log q − o(1)} with 2 log 3/log 2.001 = 3.168 > 3 (q³ = 8.012 < 9); then
  dC_t(d) ≥ u^{6.168−o(1)} > u^{3ρ+o(1)} ≥ M_tH_t (3ρ = 5.186). **CORRECT given** M_t ≤ U_t^{2ρ+o(1)} and
  H_t ≤ U_t^{ρ+o(1)} at time t (both established at every large horizon, ANS-036 §1). The supplier statement follows
  since all proper divisors of an odd prime power are odd prime powers.

## 3. §6

- **§6.1.** (22) is ANS-035A (11) (refereed in ANS-036). The e = 1 word: outputs 2 + j + D_j = 3, 6, 18, 20, 21, 24 with
  D = (0, 2, 13, 14, 14, 16) all in S, A at D = h = 13 (visit 3), B at D = g = 16; my enumeration of the e = 1 profile
  also lists A at visit 3. **CORRECT.**
- **(23).** Visit 2 needs 4 + D₂ ∈ S: D₂ ∈ {0, 2, 4, 5, 8}; visit 3 needs 5 + D₃ ∈ S: D₃ ∈ {1, 3, 4, 7} (D₃ ≤ 9);
  with D₂ ≤ D₃ exactly the ten pairs (D₂ = 8 has no partner). At A(qr): ANS-029B (5) for the closed pairs gives
  B(q) < A(qr) < B(r), and pq < pr < qr gives the pair A-arrivals, so D(A(qr)) = 2 + 2 + 1 + 3 = 8 > 7 ≥ D₃: both extra
  arrivals precede A(qr). **CORRECT** (this step does not need V ∼ √U).
- **(24).** Outputs 3, 9, 12, 15, 18, 20 = 2 + j + D_j with D = (0, 5, 7, 9, 11, 12), all in S; with
  p ∼ 11u, q ∼ 12u, r ∼ 13u the B-arrival clocks p², q², r² and the pair A-clocks pq, pr, qr have leading constants
  121 < 132 < 143 < 144 < 156 < 169, which fixes the order B(p) < A(pq) < A(pr) < B(q) < A(qr) < B(r) (this uses
  V ∼ √U, the gap 143 < 144 being < 1%); then each D_j lies in the stated window. **CORRECT** as a statement about the
  local automaton.
- **§6.4.** The repeat arrivals of a target born at clock u can occur at clock w ≍ u², where F_t(y) = x + 1 ≍ u³ ≍ w^{3/2};
  so they are neither completed by tick H nor "cubic" in their own clock. The coordinator's count 3H(1 − o(1)) is not
  justified. **CORRECT.**
- **§6.5.** x = u^{3+a} and the occupancy bound give N ≥ 2x − U^{o(1)}; a ≤ 2ρ − 3 + o(1) from M ≤ U^{2ρ+o(1)}; a frequency
  assumption a ≥ a₀ > 0 would give θ ≤ 1/(3 + a₀). **CORRECT.**

## Not refereed

§5 (the two-scale counter-array relaxation and the extraction check), §7 beyond the items above, §8 (numerics).
