# Rates: how fast must 3 recur, and what the counting methods can give

> **Provenance.** The results are due to an independent AI model (OpenAI Codex; `reviews/ANS-017A-rate.md`,
> `ANS-017B-rate.md`, `ANS-017C-rate.md`, `ANS-018-exponent.md`). They were checked by Claude
> (`reviews/ANS-020-claude-referee-of-ANS-017-018.md`); one inequality is machine-checked in Lean. Neither AI is a
> human referee. Unrefereed parts are marked.

Date: 2026-12-05. Notation:
- U_N = D_N(3), the number of occurrences of 3 up to time N, in either sequence;
- W_2 for A384336, and saturated W_4 for A124056, are the hypothetical counter-worlds of `09_semiprime.md` and
  `10_parent_five.md`.

## 1. Why rates matter: criteria

- **Square criterion (A124056)** [proof; 1 AI referee: correct; ANS-017C Proposition 5, ANS-020 §8]. If, for
  infinitely many primes p, the k-th visit of p happens before p² first occurs, then k + 3 occurs infinitely often.
  - At the first occurrence of p² the successor is 3 + D(p).
  - If D(p) ≥ k + 1 at that time, the (k+1)-st visit of p has already output k + 3.
- **Rate criteria** (ANS-017A §7, not refereed). If k emitters each had count at least N^θ with θ > 1/2, their output
  streams would deliver k visits to every large prime before time p². For A384336, U_N ≥ N^θ with θ > 1/2 would
  contradict W_2, since U_N ≤ (1 + o(1))√N there (ANS-008).
- So the question is a lower bound on U_N (and on the slowest emitter) above √N.

## 2. An unconditional power: N^{1/4} [Lean for the finite inequality]

**Lemma (ANS-018, Lemma 1).** For the first N transitions of either sequence, let h(d) = #{t < N : z_t = d} and
H = Σ h(d)/d. Let M bound the values and T bound the divisor counts. Then for every real R > 0:

    N − O(1) ≤ 2RH + (MTH/R)².

- Lean, for the parent sequence, with explicit constant 3: `FactorCounting.Parent.harmonic_pairs`
  (`lean/Landing/PHarm.lean`). Checked numerically for both sequences up to N = 20,000.
- Proof idea:
  - a value > R must be preceded by a multiple of a "heavy" divisor (h(d) > R/T);
  - the multiples of heavy divisors up to M number at most MTH/R, because each heavy d contributes M/d ≤ MT h(d)/(Rd);
  - consecutive pairs are distinct.
- With M ≤ N + O(1) and T = N^{o(1)}, choosing R optimally gives **H ≥ N^{1/4−o(1)}** [proof; 1 AI referee].
- **Consequence** [proof; 1 AI referee]: at least N^{1/4−o(1)} positions t ≤ N carry values with Ω ≤ K_N = O(log log N),
  in both sequences and without any hypothesis. This improves the N^{1/6} ceiling of the old E/F method
  (`07_density.md` §2.5). That ceiling belonged to its covering estimate (N/H)(N/D), which the harmonic weight
  replaces.

## 3. Powers inside the counter-worlds [proof; 1 AI referee: correct]

- **The transfer** (ANS-017A Lemma 5, ANS-018 Lemma 3). In a saturated world, the values outside the multiples of the
  emitters form a set Φ of positive density δ, and Φ is visited rarely: (U_N + 1)·N^{o(1)} times.
  - Counting the crossings of each counter through Φ gives D_N(x) ≤ κ P_N(x) + B_N, with κ = (1 − δ)/δ and P_N(x) the
    visits of proper divisors.
  - The divisor recursion w_κ has the Dirichlet series ζ(s)/(1 − κ(ζ(s) − 1)).
  - Feeding in N^{γ} low-Ω positions gives U_N ≥ N^{γ/(s+1)−o(1)} for every s with κ(ζ(s) − 1) < 1.
- **Results.**
  - A384336 under W_2 (δ = 1/2): U_N ≥ N^{1/18−o(1)} with the old γ = 1/6 (ANS-017A (34)).
  - With γ = 1/4 the bound is **U_N ≥ N^{a_*−o(1)}**, where a_* = 1/(4(1 + ρ)), ζ(ρ) = 2, ρ = 1.72865…,
    a_* = 0.09162… > 1/11 (ANS-018 (19), (24)).
  - Parent, saturated W_4: U_N ≥ N^{0.0793…−o(1)}, and N^{0.0810…−o(1)} when the fourth emitter is ≥ 11.
  - The decimal values were checked numerically.
- **Bounded complexity under W_2** (ANS-018 Proposition 4).
  - Every late "fresh composite" predecessor of 3 has 2 ≤ Ω ≤ 10.
  - Every late predecessor of 4 has Ω ≤ 21; this part depends on the unrefereed source profiles of ANS-010 §3.

## 4. The ceiling of this method: 1/(1+ρ) ≈ 0.366 < 1/2 [proof; 1 AI referee]

- Even a perfect low-Ω input (γ = 1) would give only U_N ≥ N^{1/(1+ρ)} = N^{0.3665…} through this transfer.
- ρ is a genuine barrier for the envelope w_1: its summatory function cannot be O(X^a) with a < ρ.
- So the counting route, as it stands, cannot reach the exponent 1/2 that the criteria of §1 need.
- The bootstrap from U_N ≥ N^α back into the inputs stops at the fixed point max{α, a_*} (ANS-018 §5).

## 5. Not refereed

- ANS-017A §1, §3, §4: the 1/6 parameter scheme, and a sieve-free re-proof of the quasi-polynomial lower bound.
- ANS-017A §6–§8, and ANS-018 §6 (beyond Proposition 4), §7, §8.
- ANS-017B: improved uniform multiplicity bounds.
- ANS-017C, except Proposition 5: D_N(3)/log² ≪ D_N(4) ≪ D_N(3) log, and in saturated W_4, D_N(e) ≪ √D_N(3) log³.
