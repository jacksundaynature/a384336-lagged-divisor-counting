# Theorem F at density strength? Measurements, exact identities, and the precise gap

> Public-export note: working notes written by AI instances (Claude, made by Anthropic), not refereed by a human.
> "08_paper" is paper/08_paper.md and "notes/04" is notes/04_theory_independent.md of
> https://github.com/jacksundaynature/factor-counting-sequence (the proof for A124056). The README gives the current
> status of every result.

Date: 2026-12-05. Labels: **[proved]** (a paper proof, not refereed), **[numerical]** (range stated),
**[hypothesis]**.

Sequences:
- A124056 (δ = 0): a(0) = 1, a(n+1) = #{j ≤ n : a(j) | a(n)}.
- A384336 (δ = 1): a(0) = 1, a(1) = 2, a(n+1) = #{j ≤ n−1 : a(j) | a(n)}.

Notation:
- "low_k" means Ω ≤ k. d_k(Y) is the density of low_k integers near Y, ≍ (log log Y)^{k−1}/((k−1)! log Y).
- occ_N(y) is the number of visits of y by time N. The counter of v is c_t(v) = #{j ≤ t : a(j) | v}.
- "The MO rate" is the growth rate of occ_N(3) in A124056, part of the rate questions around MathOverflow
  question 376929 (proved there only: occ_N(3) ≥ N^{c/log log N}).

Programs (in `../programs/`; their output files are not included):
- `dflow.c`: both sequences to N = 1e9.
- `check_D.py`: independent checks (N = 1e5 and 3e5).

## 1. Measurements [numerical, N = 1e9, both sequences]

Fractions are over the block n ∈ (T/2, T]. "exp" is the same fraction for random integers of the same sizes
(dyadic-bin densities of Ω ≤ k, weighted by the actual term sizes).

| T | low1 (exp) | low2 (exp) | low3 (exp) | a(n) ≤ T^{1/2} | ≤ T^{0.7} | above mex | low2 · log T / log log T |
|---|---|---|---|---|---|---|---|
| 1e5 | 0.1679 (0.1677) | 0.4625 (0.4609) | 0.7093 (0.7088) | 0.232 | 0.925 | 0.146 | 2.18 |
| 1e6 | 0.1375 (0.1371) | 0.4085 (0.4073) | 0.6606 (0.6597) | 0.186 | 0.918 | 0.140 | 2.15 |
| 1e7 | 0.1150 (0.1148) | 0.3645 (0.3639) | 0.6175 (0.6171) | 0.150 | 0.897 | 0.106 | 2.11 |
| 1e8 | 0.0981 (0.0979) | 0.3284 (0.3276) | 0.5799 (0.5792) | 0.126 | 0.857 | 0.085 | 2.08 |
| 1e9 | 0.0850 (0.0849) | 0.2979 (0.2974) | 0.5460 (0.5456) | 0.110 | 0.795 | 0.068 | 2.04 |

(A124056. A384336 agrees to 3 decimals at every checkpoint: e.g. 1e9: 0.0850, 0.2979, 0.5461.)

- **The true rate.** The share of low_k terms equals the share for random integers of the same sizes, to within
  0.25% relative at 1e8 and 1e9 (0.17% at 1e9).
  - So the rate is d_k at the term sizes: ≍ (log log T)^{k−1}/log T. The last column is nearly constant.
  - For fixed k it is NOT a constant; it tends to 0 like a power of 1/log T (the first power, up to log log
    factors). For Ω < C log log T it tends to 1.
- **Size.** By size class, the low2 share is 0.48 (≤ T^{1/2}), 0.28 (T^{1/2}..T^{0.7}) and 0.26 (> T^{0.7}). These
  are the integer densities at those sizes.
- **Frontier.** Only 6.8% of the terms lie above the mex (the smallest value not yet seen; 4.7e6 at 1e9). In 06 §6.9
  the frontier was the emitter counter K(3) (6.6e5). Against that frontier, 65% of the terms lie above it. The two
  frontiers differ by a factor of 7.
- **Visits per integer do not depend on Ω.** For every dyadic bin [2^j, 2^{j+1}), j = 4..23, the mean of occ(y)
  over Ω(y) = 1, 2, 3, ≥ 4, divided by the bin mean, is within 1.000 ± 0.03 (± 0.002 for j = 12..21).
  - Below the mex the visit counts are also very uniform within a bin: sd/mean = 0.03–0.10 and max/mean = 1.11–1.31
    for j = 12..19.
  - There is a heavier, less uniform core near j = 9..11 (sd/mean ≈ 0.28–0.67), which is the core step of 06 §6.9.

**Mechanism** (share of time, and P(next term low2 | class), at T = 1e9 for A124056; A384336 is identical):

| class of the predecessor x = a(n) | share | P(low2 out) | P(out ≤ 100) | share of all low2 terms |
|---|---|---|---|---|
| P: x prime (output = 3 + visits so far: initial segment) | 0.085 | 0.469 | 0.232 | 13% |
| N: x composite, first visit | 0.008 | 0.293 | 0.035 | 1% |
| F: x composite, output = previous output + 1 (no proper divisor visited in between: emitter-like) | 0.032 | 0.378 | 0.015 | 4% |
| L: x composite, skipped (landing) | 0.875 | 0.278 | 0.002 | 82% |

- The bulk (82%) of the low terms are produced by landings.
- The landing outputs are low at exactly the integer density for their sizes (0.278, against 0.26–0.28).
- "Restart after a prime" (class P) supplies 13%. The emitter-like runs supply 4%.
- Over the five decades the share of L grows (0.71 → 0.87), and that of P and F shrinks.

## 2. Exact identities [proved]

**2.1 Pass identity** (08_paper Lemma 6.1; δ = 1: Theorem L's shift).
- For every v and every window (T, N], the integers of (c_T(v), c_N(v)] − δ are exactly the own outputs of v in the
  window, together with one integer per visit of a proper divisor > 1 of v in the window.
- Hence for every set Φ: #(Φ ∩ J_v) ≤ P(v) + x_Φ(v).

**2.2 Primes output initial segments.**
- In both sequences, the k-th visit of a prime p outputs k + 2. (δ = 0: occ(1) = 2 and the visit counts itself.
  δ = 1: 1 occurs 3 times and the visit is not counted.)
- Hence, exactly, for every set Φ:
      #{t ≤ N : a(t) prime, a(t+1) ∈ Φ} = Σ_p |Φ ∩ [3, occ_N(p) + 2]|.
- In particular: low_k terms ≥ Σ_p |low_k ∩ [3, occ_N(p) + 2]|, and the number of prime terms is
  ≥ Σ_p (π(occ_N(p) + 2) − 1).
- As a renewal for k = 1 this is subcritical: on average each prime term produces about 1/log(occ) prime terms. The
  self-sustaining part of the supply must come from landings. The data agree: P supplies 13%.

**2.3 Rank bound.** occ_N(y) ≤ #{v : c_N(v) ≥ y + δ}.
- Each v outputs y at most once (E1), and only when its counter passes y.

**2.4 Harmonic form of Theorem F (new, [proved]).**
- Use Theorem 6.2 and Lemma 7.1 of 08_paper with the weighted right-hand side, i.e. without the crude step
  Σ x(v)/v ≤ Σ x(v).
- This gives, for Φ = {Ω < K} under the density hypothesis (E, η) of Theorem 5.7 with κ·Hs ≤ 1/2:
      Σ_{t ∈ (T,N]} 1/a(t) ≤ 2E·Hs + 4·Σ_{t ∈ (T,N], a(t+1) ∈ Φ} 1/a(t).
- In words: in harmonic measure, at least about 1/4 of the window is followed by a low term.
- The count consequence is #{t : a(t+1) ∈ Φ} ≥ (1/4)Σ_t 1/a(t) − E·Hs/2. It is dominated by the visits of the
  smallest values. Up to a log factor it gives nothing beyond 2.2 applied to the primes 2, 3: the prime 3 alone
  yields occ_N(3)·(1 − η) − E low outputs.
- **Corollary [proved].** If occ_N(p) ≥ N/(log N)^C for one prime p, then #{n ≤ N : Ω(a(n)) < K_N} ≫ N/(log N)^C.
  So density-strength F for Ω < K ~ log log N follows from the MO rate of 3 (data: occ(3) ~ N/(log N)^4).
  - The converse is open.

**2.5 The ceiling of Theorem F's method [proved].** Theorem 8.1 (08_paper) can only exclude X ≲ N^{1/6}.
[Later note: this ceiling concerns the covering estimate (N/H)(N/D) of Theorem E. Retaining a harmonic weight
raises the unconditional count of low-Ω positions to N^{1/4−o(1)} (ANS-018 Lemma 1, Lean for the finite inequality;
see 11_rates.md §2).]
*Proof.* The hypotheses force the following.
- (E0) gives (N/H)(N/D) ≤ (N/2)^{1/2}, so HD ≳ N^{3/2}.
- (H5) gives H ≥ D·S with S ≥ 4X.
- (ii) gives V ≥ H, and (H4) gives 4VS < N.
- Hence H² ≥ HD·S ≳ N^{3/2} S, so H ≳ N^{3/4} S^{1/2}, and N > 4VS ≳ N^{3/4} S^{3/2}. So S ≲ N^{1/6}. ∎
- So the pair-injectivity count of Theorem E caps the conclusion at X ≥ N^{1/6−o(1)}. (The 1/10 is a choice inside
  this cap.)
- Against the truth this is a factor N^{5/6}/polylog short: N·d_k for fixed k, (1 − o(1))N for K ~ log log N.
- Theorem E's count N ≤ 2Q² is sharp for abstract pair-injective sequences (notes/04 §31.4). So no reparametrisation
  closes this gap.

**2.6 Pigeonhole [proved, elementary].**
- For any finite interval I of integers and any Φ:
      Σ_{y ∈ Φ∩I} occ(y) ≥ (sum of the |Φ ∩ I| smallest values of occ on I).
- So density strength follows from anti-concentration of the visit counts:
  - (AC) on dyadic I below the frontier, the smallest d·|I| visit counts (d = d_k) have average ≥ c·mean_I occ.
  - (AC) gives Σ_{Φ∩I} occ ≥ c·(|Φ ∩ I|/|I|)·Σ_I occ, for any Φ whatsoever. No arithmetic is needed.
- Data: (AC) holds with c close to 1 (sd/mean 0.03–0.10 below the mex; for A384336 the primes have min/median ≈ 0.85,
  06 §6.9).
- **But (AC) is at least as strong as the root for A384336 [proved].** Take the fixed-bin form (AC_fix):
  - for each fixed dyadic bin I, as N → ∞, mean_I occ_N → ∞ (true in the data);
  - and the smallest (d/2)|I| counts have average ≥ c·mean_I occ_N, where d is the prime fraction of I.
  In a world W_r every prime outside the finite set Q keeps ≤ r visits. Once I has more than 2|Q|/d elements, the
  (d/2)|I| smallest counts are all ≤ r. This contradicts c·mean_I occ_N → ∞. So, given H1, (AC_fix) implies the root.
- So the pigeonhole route moves the problem to a uniformity statement on all integers. That statement is stronger than
  what we want.

**2.7 What the exact tools do and do not determine.**
- Σ_v (own passes in the window) = N − T exactly.
- Σ_v (passes of Φ-integers) = Σ_t #{v : a(t) | v, c_t(v) ∈ Φ}. This is computable from the divisor structure.
- What is NOT determined is which pass is an own pass. At time t the own pass is that of v = a(t). Whether c_t(a(t))
  lies in Φ is the landing event.
- An average over v does not help. The constraint "exactly one own pass per time" fixes the number of own passes but
  not their position in the counter ranges. Every identity above is invariant under moving own passes between Φ and
  non-Φ integers, as long as the run structure (2.1) is kept.
- Only long runs pin own passes to consecutive integers. Long runs exist only for emitters and primes (2.2), which
  carry 13% + 4% of the supply.

## 3. Consequence for A384336 (correction to 06 §6.6) [proved + numerical]

Theorem 6.6 of 06 is correct, but by the data its hypothesis (Dens) fails: the measured rate tends to 0 like
d_k. So the route is closed [numerical for the failure of (Dens), which finite data cannot prove; proved for the
comparison below].
- §1 shows that G_S^k(N) (Ω ≤ k, S-free) ≈ c_S·N·d_k(N) ≍ N (log log N)^{k−1}/log N. This is o(N), and below
  N (log N)^{−1+ε}.
- Worse, even this true size lies below the W_r upper bound of 06 Lemma 6.5, (V−2)·#{poor values}
  ≍ N (log log N)^{V_k}/log N with V_k ≫ k. That bound counts the integers with ≤ V_k − 3 small prime factors, and
  the low-Ω S-free terms are among exactly those integers.
- So no density statement about low-Ω terms can refute W_r through 6.5. One would need an upper bound on small
  successors that beats the poor-value sieve. In W_r the poor values are precisely the low-Ω terms, so that is
  circular.

## 4. Verdict

- Not proved: Theorem F at density strength, for fixed k or for K ~ log log N.
- Proved here:
  - 2.4, the harmonic form of F, and its corollary: density-F for Ω < K_N ⇐ one prime with occ ≥ N/(log N)^C.
  - 2.5, the N^{1/6} ceiling of the Theorem E/F method.
  - 2.6, the pigeonhole lemma, and that its hypothesis (AC) implies the A384336 root.
  - §3: the 06 §6.6 route is closed.
- Where the inequalities fall short, in numbers:
  - Theorem E/F: at most N^{1/6} against the true N·d_k. Short by N^{5/6}/(log N)^{O(1)}.
  - Window recursion with fixed k: κ = (1 − d_k)/d_k ≈ log N/(log log N)^{k−1}, while (WS) needs κ·log N ≤ 1/2.
    Short by (log N)²/(log log N)^{k−1}.
  - Pigeonhole: needs (AC) at quantile d_k. Unproved, and for A384336 stronger than the root.
  - Emitter/prime supply (2.2, 2.4): proved, but only occ(primes)·d_k. Short by the factor of landings, 1/(1 − 0.82)
    ≈ 5.6 in the data, i.e. a constant. Its absolute size, however, needs the rate of occ(3), which is the MO rate
    question (proved only ≥ N^{c/log log N}).
- [numerical] The mechanism is plain. Landings are arithmetically unbiased: visit counts per integer are independent
  of Ω to within 0.2% (dyadic bins 2^12–2^21). Any proof has to explain this.
- [hypothesis] The most direct target is therefore the MO rate question itself, occ_N(3) ≥ N/(log N)^C. By 2.4 it
  gives density-F for Ω < K_N. For fixed k nothing in our toolkit applies.

## 5. Independent checks [numerical]

check_D.py (trial-division divisors; separate code), N = 1e5 and 3e5, both sequences:
- 2.1: 3000 values each, 0 violations. The window counter interval equals own outputs plus proper-divisor passes,
  and #low ≤ P + x.
- 2.2: 1489 (δ = 0) and 1448 (δ = 1) primes, all with outputs exactly [3, occ + 2].
  - My first version used the start 2 for δ = 0 and failed on all 688 primes. The fix is occ(1) = 2, so the start is
    3. The program caught my error.
- Prime outputs are low2 with share 0.607 at 3e5 (dflow: 0.469 at 1e9; the share falls as occ grows).
- Ω-independence of occ on the bin 2^10 agrees with dflow: relative means 0.99–1.03.
- 2.4 and 2.5 are formal consequences of lemmas of 08_paper (6.2, 7.1, 8.1). They were checked line by line, not
  numerically.
