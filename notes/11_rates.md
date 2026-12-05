# Rates: how fast must 3 recur, and what the counting methods can give

> **Provenance.** The results are due to an independent AI model (OpenAI Codex; `reviews/ANS-017A-rate.md`,
> `ANS-017B-rate.md`, `ANS-017C-rate.md`, `ANS-018-exponent.md`, `ANS-019A-rate.md`, `ANS-021A-rate.md`,
> `ANS-022A-rate.md`, and the unrefereed `ANS-019B`, `ANS-021B`, `ANS-022B`). They were checked by Claude
> (`reviews/ANS-020-claude-referee-of-ANS-017-018.md`, `reviews/ANS-024-claude-referee-of-ANS-019-022.md`); two
> finite inequalities are machine-checked in Lean. Neither AI is a human referee. Unrefereed parts are marked.

Date: 2026-12-05, updated 2026-12-06. Notation:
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

## 2. An unconditional power: H ≥ N^{1/2−o(1)} [Lean for the finite inequalities]

Here H = H_N = Σ_x C_N(x)/x is the harmonic mass of the first N terms, M the largest value, T the largest divisor
count. History of the unconditional exponent of H: 1/4 (ANS-018) → 2/5 (ANS-021A) → **1/2** (ANS-022A).

### 2a. The dyadic two-step inequality (ANS-022A, Theorem 1) [Lean; proof; 1 AI referee]

**Theorem.** With L = 1 + ⌊log₂ M⌋: **N − 3 ≤ 8L²H²** (A384336, 1-based, M over the first N + 1 terms).
Since M ≤ N − 1, **H ≥ √(N − 3)/(√8 L) = N^{1/2−o(1)}**, with no hypothesis.

- Lean: `FactorCounting.Dyadic.dyadic_a384336` is exactly this inequality, in the 0-based indexing of the formal
  statement; `Dyadic.dyadic_parent` gives N ≤ 8L²H² for A124056; both come from `Dyadic.dyadic_abstract`, an
  inequality for any sequence with z(t+1) ≤ #{j : z(j) | z(t)} and distinct consecutive pairs
  (`lean/Landing/LDyadic.lean`).
- Proof idea:
  - F(x) = Σ_{d|x} C_N(d) exceeds every output of x, and #{x ≤ Z : F(x) > R} ≤ ZH/R for every Z.
  - Let b_t = ⌊log₂ a(t)⌋ and Δ_t = b_{t+2} − b_t. If a(t), a(t+1) lie in the dyadic bins i, j and Δ_t ≥ r, then
    a(t) is one of ≤ 2^{i+1}H/2^j values and a(t+1) one of ≤ 2^{j+1}H/2^{i+r}; the pairs are distinct, so there are
    ≤ 4H²/2^r such t. The absolute scales cancel.
  - The Δ_t telescope to a nonnegative sum, so the decreases are paid for by the increases:
    N − 3 ≤ Σ_{r ≥ 0} #{t : Δ_t ≥ r} ≤ L² · 4H² · Σ 2^{−r} = 8L²H².
- Numerical: in A384336, H = 1481 ≈ 4.7√N at N = 10⁵, so the order N^{1/2} is close to the truth there.

### 2b. Earlier forms (superseded for the exponent, still used)

- **ANS-021A §2–§3** [proof; 1 AI referee]: N − 3 ≤ 2RH + MH²/R for every R > 0, hence (N − 3)² ≤ 8MH³; and
  yC_N(y) ≤ MH, M ≤ TH² (Cauchy–Schwarz on the counter of the source of the maximum); together H ≥ N^{2/5−o(1)}.
  Also Q ≤ M < TQ, where Q is the largest multiplicity (ANS-022A §4.1).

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

**Exponent history** for A384336 under W_2 (U_N ≥ N^{e−o(1)}; ζ(ρ) = 2, ρ = 1.7286472390):

| e | source | how |
|---|---|---|
| 1/18 ≈ 0.0556 | ANS-017A (34) | unweighted transfer, γ = 1/6 |
| a_* = 1/(4(1+ρ)) ≈ 0.0916 | ANS-018 (19) | unweighted transfer, γ = 1/4 |
| 1/(4ρ) ≈ 0.1446 | ANS-019A (20) | weighted transfer H ≤ U^{ρ+o(1)}, H ≥ N^{1/4} |
| 2/(5ρ) ≈ 0.2314 | ANS-021A | same transfer, H ≥ N^{2/5} |
| **1/(2ρ) ≈ 0.2892** | ANS-022A (3) | same transfer, H ≥ N^{1/2} |

- **The weighted transfer** (ANS-019A Lemmas 1–2) [proof; 1 AI referee]. Unconditionally H ≤ (4/3)W + 16/3, where W
  weights each low-Ω output by 1/(its source) (Lemma 1). Under W_2 the low-Ω sources have successors ≤ U^{1+o(1)}
  and the occupancy is A_N(X) ≤ U·N^{o(1)}X^s (s > ρ), so W, and hence H, is ≤ U^{ρ+o(1)}. Keeping the weight 1/x
  replaces the denominator 1 + s of the unweighted transfer by s.
- **The maximum value under W_2** (ANS-022A Theorem 3, (5)) [proof; 1 AI referee]:
  (1 − o(1))U_N² ≤ M_N ≤ U_N^{2ρ+o(1)}. The lower bound: almost every predecessor of 3 would have to be a fresh
  composite with all prime factors above the number of earlier 3s. So a bound M_N ≤ U_N·N^{o(1)} cannot hold under
  W_2. In the actual sequence up to N = 2·10⁵, all 1100 predecessors of 3 are primes and M ≈ 16U_N (numerical).
- **Bounded complexity under W_2** (ANS-019A (23), (24)) [proof; 1 AI referee]: late fresh-composite predecessors of
  3 have 2 ≤ Ω ≤ 6; late predecessors of 4 have Ω ≤ 13. (With exponent 0.2892 the same argument gives Ω ≤ 3 for
  the predecessors of 3; this remark is the referee's.)

Older material of this section (unweighted transfer):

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

## 4. What the methods cannot reach [proof; 1 AI referee]

- **The weighted transfer.** With H ≥ N^{1/2−o(1)}, reaching U_N ≥ N^{1/2} (which would refute W_2) needs
  H_N ≤ U_N^{1+o(1)} under W_2; the proved transfer has exponent ρ ≈ 1.73. ANS-021B (not refereed) explains why the
  natural attempts to lower ρ do not work. In the actual sequence H ≈ 4.7√N up to N = 10⁵ (numerical), so an
  unconditional lower bound for H cannot go much beyond the exponent 1/2; the gain must come from the transfer.
- **The unweighted transfer** (ANS-018 §4): even a perfect low-Ω input (γ = 1) would give only
  U_N ≥ N^{1/(1+ρ)} = N^{0.3665…}.
- ρ is a genuine barrier for the envelope w_1: its summatory function cannot be O(X^a) with a < ρ.
- So the counting route, as it stands, cannot reach the exponent 1/2 that the criteria of §1 need.
- The bootstrap from U_N ≥ N^α back into the inputs stops at the fixed point max{α, a_*} (ANS-018 §5).

## 5. The two escape regimes under W_2 [not refereed]

ANS-021A §4–§6 and ANS-022B describe how a trajectory satisfying W_2 with U_N ≤ N^θ, θ < 1/2, would have to look.
With K = O(log log N), split the values into low Ω (≤ K) and high Ω, and count the transitions L→L, L→H, H→L, H→H.
Under W_2 the L→L transitions are N^{2θ+o(1)} = o(N). So either:

- **(a) many high→high transitions**: H→H ≥ cN. Each source has few high-Ω outputs (they occupy a sparse set of its
  counter levels), so this needs many proper-divisor visits among large high-Ω values; what is missing is an upper
  bound on these repeated incidences well below the available MH.
- **(b) the alternating regime**: H→H = o(N), so the sequence alternates between low-Ω values ≤ U^{1+o(1)} and
  high-Ω values almost perfectly. Then H ≥ N^{1−θ−o(1)}, and the exponent β of the small values must satisfy
  1/(1+ρ) ≈ 0.3665 ≤ β ≤ θ < 1/2 (ANS-021A); excluding this window needs a temporal or incidence estimate not yet
  available.

Neither regime is excluded. These statements are stated here as the reports give them; they have not been refereed.

## 6. Not refereed

- ANS-017A §1, §3, §4: the 1/6 parameter scheme, and a sieve-free re-proof of the quasi-polynomial lower bound.
- ANS-017A §6–§8, and ANS-018 §6 (beyond Proposition 4), §7, §8.
- ANS-017B: improved uniform multiplicity bounds.
- ANS-017C, except Proposition 5: D_N(3)/log² ≪ D_N(4) ≪ D_N(3) log, and in saturated W_4, D_N(e) ≪ √D_N(3) log³.
- ANS-019A §5–§9; ANS-019B (high-Ω occupancy, counter incidences, the alternating escape).
- ANS-021A §1, §4–§8; ANS-021B (crossing weights, emitter clocks, restricted-range transfer).
- ANS-022A §3, §4.3, §5–§9; ANS-022B (counting the two escape regimes).
