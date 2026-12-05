> **Public-export note.** This report was written by Claude (an AI system made by Anthropic), not a human. File
> names refer to this folder.

# Referee report on ANS-018 and ANS-017A (rate bounds)

Referee: Claude (Anthropic). Date: 2026-12-05.

Labels:
- **CORRECT**: every step re-derived.
- **GAP**: a step not justified as written.
- **WRONG**: false as written.
- **Lean**: machine-checked; axioms only propext, Classical.choice, Quot.sound.

## Summary

| Item | Verdict |
|---|---|
| ANS-018 §2, Lemma 1 (the harmonic-weight pair inequality, unconditional) | **CORRECT; Lean** for the parent sequence (`FactorCounting.Parent.harmonic_pairs`); also checked numerically for both sequences |
| ANS-018 §2, (2), (4): H ≥ N^{1/4−o(1)} (unconditional) | **CORRECT** |
| ANS-018 §2, Proposition 2: #{t ≤ N : Ω(z_t) ≤ K_N} ≥ N^{1/4−o(1)} (unconditional) | **CORRECT** |
| ANS-018 §3, (7)–(12), Lemma 3, (19): W_2 ⇒ U_N ≥ N^{a_*−o(1)} | **CORRECT** (relies on ANS-017A (9) and ANS-015 Theorem 4; see §3) |
| ANS-018 §4, the limits of the envelope (ρ is a true barrier for w_1; 1/(1+ρ) ≈ 0.366) | **CORRECT** |
| ANS-018 §5 (bootstrap fixed point) | **CORRECT** as a statement about the derived inequalities |
| ANS-018 §6, (24) a_* > 1/11 and Proposition 4(1) | **CORRECT** |
| ANS-018 §6, Proposition 4(2) | **CORRECT given** the source profiles of ANS-010 §3, which have not been refereed |
| ANS-017A §2: (2), (3), Lemma 2, (8)–(10) | **CORRECT** |
| ANS-017A §5: (16), (17), Lemma 5, (34) | **CORRECT** |
| ANS-017A §1, §3, §4, §6–§8; ANS-018 §6 (rest), §7, §8; ANS-017B; ANS-017C | **not refereed** in this round |

## 1. ANS-018, Lemma 1 — CORRECT; Lean

Let z_0 → z_1 → … → z_N be the first N transitions, h(d) = #{t < N : z_t = d}, H = Σ h(d)/d, M = max z_t and
T = max τ(z_t).
- **Heavy divisors.** If z_{t+1} > R, then Σ_{d | z_t} (count of d up to t) ≥ z_{t+1} > R. The count of d up to t
  is at most h(d) for t < N. In the lag-1 sequence there is an extra −1, which only helps. Since τ(z_t) ≤ T, some
  divisor d has h(d) > R/T: a "heavy" divisor.
- **(3).** The multiples of heavy divisors up to M number at most Σ_heavy M/d ≤ (M T / R) Σ h(d)/d ≤ MTH/R.
- **Small values.** #{t < N : z_t ≤ R} ≤ Σ_{d ≤ R} h(d) ≤ R H.
- **Pairs.** A time t ≤ N − 2 is good if z_{t+1} > R and z_{t+2} > R; then (z_t, z_{t+1}) ∈ B × B. A position s ≤ N
  with z_s ≤ R spoils at most the two times s − 1 and s − 2. There are at most RH + 1 such positions (the extra one is
  s = N), so at least N − 1 − 2(RH + 1) times are good. Consecutive pairs are distinct (pair injectivity), so
  N − 3 − 2RH ≤ |B|².
- **(2).** The choice R = (MT)^{2/3} H^{1/3} makes both terms equal to (MT)^{2/3} H^{4/3}. Then M ≤ N + O(1) and
  T = N^{o(1)} give (4).

**Lean.** `FactorCounting.Parent.harmonic_pairs` (`lean/Landing/PHarm.lean`) states, for the parent sequence, every
N, M, T with F(t) ≤ M (t ≤ N), τ(F(t)) ≤ T (t < N), T ≥ 1, and every real R > 0:

    (N : ℝ) − 3 ≤ 2 R H + (M T H / R)²,   H = Σ_{d ≤ M} h(d)/d.

The explicit constant is 3. The asymptotic consequence (2), (4) is not formalized.

**Numerical check (mine).** For both sequences, N ∈ {100, 1000, 5000, 20000}, and nine values of R including the
optimal one, the inequality held in all 72 cases. The smallest ratio of the right side to N − 3 was 36.8. At
N = 20,000, H = 499.3 (parent) and 495.0 (A384336), against N^{1/4} = 11.9.

## 2. ANS-018, Proposition 2 — CORRECT

- The window recursion h(v) ≤ κ_N Σ_{d|v, 2≤d<v} h(d) + E_N + 2b(v) is the class-free form of 08_paper Lemma 2.8. The
  lag-1 form is the shifted window of the δ = 1 table, and is Lean in the class-map version.
- Weighting by 1/v and summing, the proper-divisor term is at most κ_N H_s · H ≤ H/2, where H_s is the harmonic sum
  up to N + O(1).
- So H ≤ O(1) + 2E_N H_s + 4Σ b(v)/v. Since Σ b(v)/v ≤ Σ b(v) ≤ L_N + O(1) by injectivity of successor positions,
  H ≪ N^{1/100+o(1)} + L_N.
- With (4), L_N ≥ N^{1/4−o(1)}.
- This improves 07_density.md §2.5 ("the E/F method can only exclude X ≲ N^{1/6}"). That ceiling concerned the old
  covering estimate (N/H)(N/D), which (3) replaces.

## 3. ANS-018 §3 — CORRECT

- **(7)–(8)** under saturation. Non-emitters do not output large primes, so prime crossings give
  D_N(x) ≤ A(P + 1) log(P + 2) outside S_𝓔. The complement of S_𝓔 is divisor-closed, so induction on Ω gives
  exp(O(k²)).
- **(10)–(11).** These follow from (8) and the envelope (9) by counting successor positions. (9) is ANS-017A (10),
  checked below.
- **Lemma 3.**
  - Crossings of the counter of x through a set Φ of initial-segment density ≥ δ give δA − C_0 ≤ P + b. With
    A = D + P this is (14), D ≤ κP + B_N, where κ = (1 − δ)/δ and b ≤ G_N (distinct output positions).
  - (15): the generating function of w_κ is ζ(s)/(1 − κ(ζ(s) − 1)). Indeed, Σ_x x^{−s} Σ_{d|x, d<x} w(d) = W(s)(ζ(s) − 1).
  - (17) uses Σ_{d|x} w(d) = (1 + 1/κ) w(x) − 1/κ.
  - The final count L_N ≤ 1 + C B_N Q_N^s gives (13).
- **(19).** The complement of 3ℕ ∪ 4ℕ has density 1 − 1/3 − 1/4 + 1/12 = 1/2, so κ → 1, ζ(s) < 2 and s ↓ ρ.
  - Numerically (mpmath, my check): ρ = 1.7286472390, a_* = 1/(4(1 + ρ)) = 0.0916204911, and
    1/(1 + ρ) = 0.3664819643.
  - The parent values also check: complement density 4/11 gives κ = 7/4, s = 2.0855513022 and a = 0.0810227980; density
    12/35 gives 0.0792922125.
  - The §4 table entries 0.0582928 (δ = 4/9) and 0.0610803 also agree.

## 4. ANS-018 §4–§6

- **§4.**
  - The E/F ceiling 1/6 concerns the old covering estimate only.
  - The envelope barrier is genuine: if Σ_{n≤X} w_1(n) = O(X^a) with a < ρ, the Dirichlet series would converge at some
    s < ρ, where κ(ζ(s) − 1) > 1 makes it diverge.
  - (20) is arithmetic.
- **§5.** The map 𝓕(α) = max{α, a_*} is correctly derived from the stated inequalities. The fresh-composite bound (22)
  follows from ANS-008 Proposition 2 (refereed in ANS-009). As ANS-018 says, this is not a theorem about all
  bootstraps.
- **§6, (24).** My numerical check of the certificate: 2^{−7/4} = 0.2973 < 0.3, 3^{−7/4} = 0.1462 < 0.15,
  4^{−7/4} = 0.0884 < 0.09, 5^{−7/4} = 0.0598 < 0.06, and ∫_5^∞ x^{−7/4} dx = (4/3)·5^{−3/4} = 0.3988 < 0.4. Hence
  ζ(7/4) < 2, ρ < 7/4 and a_* > 1/11.
- **Proposition 4(1).** A late fresh composite x at time t has all prime factors > U_t + 2 and x ≤ t + O(1). With
  U_t ≥ t^a, a > 1/11, this gives Ω(x) < 1/a < 11.
- **Proposition 4(2)** uses the local profiles (j, s) ∈ {(1, 1), (2, 0)} of composite predecessors of 4, which come
  from ANS-010 §3. That section is not yet refereed, so 4(2) is correct conditional on it.

## 5. ANS-017A §2 — CORRECT

- **(2)** is ANS-013 Proposition 1, which is Lean (`prime_crossing`).
- **(3)** uses y ≤ R(π(y) + 1) for y ≤ N + 1 with R = C log(N + 3) (Chebyshev).
- **Lemma 2.**
  - (5) holds by induction.
  - (6): appending the remaining primes in a fixed order injects the words of divisors at each level into the full
    words of x, so Σ_{Ω(d)=j} b(d) ≤ b(x). Then w(x) ≤ 1 + b(x)((1+κ)^k − 1) ≤ b(x)(1+κ)^k.
  - (7) is the Dirichlet series above.
- **(8)–(10)** follow, with Σ_{d|x} w_R(d) ≤ 2 w_R(x).

## 6. ANS-017A §5 — CORRECT

- **(16).** #{n ≤ Y : Ω(n) > K} ≤ Y (3/2)^{−K} Π_{p≤Y} (1 − 3/(2p))^{−1}. The factor for p = 2 is 4, and the product
  is O((log Y)^{3/2}), well within the stated (log)^{12}. So (17) holds uniformly on initial segments with
  K_N = O(log log N).
- **Lemma 5.** This is the same transfer as ANS-018 Lemma 3, with γ = 1/6.
- **(34).** δ = 4/9 gives κ = 5/4. Also ζ(2) − 1 ≤ 1/4 + ∫_2^∞ t^{−2} dt = 3/4, so κ(ζ(2) − 1) ≤ 15/16 < 1. Hence
  W_2 ⇒ U_N ≥ N^{1/18−o(1)}.
- The input G_k(N) bound (33) is ANS-015 Theorem 4. ANS-015 has not been sent to me; ANS-018 (10) supplies an
  independent route through (8) and (9), which I checked.

## 7. Not refereed in this round

- ANS-017A §1, §3 (the 1/6 parameter scheme), §4 (the quasi-polynomial re-proof), §6–§8.
- ANS-018 §6 beyond Proposition 4, §7, §8.
- ANS-017B and ANS-017C (the improved uniform multiplicity bounds, D_N(3)/log² ≪ D_N(4) ≪ D_N(3) log, and the
  saturated-W_4 bound D_N(e) ≪ √D_N(3) log³).

## 8. Addendum: ANS-017C Proposition 5 (the prime-square criterion) — CORRECT

For the parent sequence: #{p odd prime : t_k(p) < s(p²) ≤ N − 1} ≤ D_N(k + 3), where t_k(p) is the k-th occurrence of
p and s(p²) the first occurrence of p².
- At s = s(p²), F(s+1) = D(1) + D(p) + D(p²) = 2 + D_s(p) + 1 = 3 + D_s(p).
- If D_s(p) = k, this is k + 3. If D_s(p) ≥ k + 1, the (k+1)-st visit of p already output k + 3.
- The predecessor values p and p² separate different primes.
- Since s(p²) ≥ p² − 1 (F(n) ≤ n + 1), the condition t_k(p) ≤ p² − 2 suffices.

So, if for infinitely many primes the k-th visit comes before p², then k + 3 occurs infinitely often. The rest of
ANS-017C is not refereed.
