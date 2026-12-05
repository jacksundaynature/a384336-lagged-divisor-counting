# A general theorem: lagged self-reading counters

> Public-export note: working notes written by AI instances (Claude, made by Anthropic), not refereed by a human.
> Statements machine-checked since are marked **[Lean]**. The README gives the current status of every result.
> "08b" below is paper/08b_scope.md of https://github.com/jacksundaynature/factor-counting-sequence.

## 1. Statement

A **class map** is a function g : ℤ_{≥1} → ℤ_{≥1} with g(m) | m for all m. Fix:
- a lag δ ≥ 0;
- a seed a(0) = 1, a(1), …, a(r) of positive integers with r ≥ δ.

Define, for n ≥ r,

    a(n+1) = #{ j : 0 ≤ j ≤ n − δ, g(a(j)) | g(a(n)) }.

Since g(a(0)) = 1 divides everything, every term is ≥ 1. Put K_m(c) = #{j ≤ m : g(a(j)) | c}, so
a(n+1) = K_{n−δ}(g(a(n))).

**Theorem L.** In each of the following cases:
- (a) δ ∈ {0, 1} and g is any class map;
- (b) δ = 2 and g = id;

(i) some class g(a(n)) is visited infinitely often, and (ii) every sufficiently large integer occurs in the
sequence.

**Theorem L′ (conditional).** Let g = id and δ ≥ 3. Suppose there is a constant B such that for every value v and
every 1 ≤ h < δ, #{t ≥ r : a(t) = a(t+h) = v} ≤ B. Then (i) and (ii) hold.

**Corollary (A384336, LtS `oeis-a384336.R1.H1`).** A384336 is case (a) with g = id, δ = 1 and seed (1, 2).
- Indeed a(n) = #{k ≤ n−2 : a(k) | a(n−1)} is a(n+1) = K_{n−1}(a(n)) after shifting the index.
- Hence some value occurs infinitely often (this is exactly H1 of the merged reduction R1), and every
  sufficiently large integer occurs. [Lean: `FactorCounting.Lag.a384336_H1`, `a384336_cofinite`.]
- The full conjecture (every m ≥ 3 infinitely often) still needs H2 of R1, which this theorem does not give.

Status:
- δ = 0 is Theorem S of 08b [Lean in factor-counting-sequence, seed (1)].
- (a) with δ = 1 and seed (1, 2): **[Lean]** for every divisor map g (only g(m) | m is assumed):
  `FactorCounting.Lag.theoremL1` (part (i)) and `theoremL2` (part (ii)). The Lean proof follows §2; the exact
  differences from the table below are recorded in 05_lean_delta1.md. With other seeds, (a) is a paper proof only.
- (b) (δ = 2) and Theorem L′ (under its uniform hypothesis): paper proofs. An independent referee (an AI model;
  reviews/ANS-001-theoremL-delta2.md) found that, **as first written, neither was a proof**: M3 contained a false identity, the
  2.7(b) row a false coverage claim, and seed and boundary corrections were missing. §3 and §4 below are the repaired
  versions, following the referee's repairs. No independent reader has checked the repaired text.

## 2. Proof of (a) for δ = 1

For δ = 1 the index j = n is excluded, and g(a(n)) | g(a(n)), so

    a(n+1) = K_n(g(a(n))) − 1.

So the sequence is the class-map sequence of 08b with every output lowered by 1. Each lemma of 08b §1–2, and what
the shift does to it (s = 1; the same list works for any constant s ≥ 0 as long as all terms stay ≥ 1):

| 08b lemma | uses the value a(n+1)? | effect of the shift |
|---|---|---|
| 1.1(a) a(n) ≤ n+1 | yes | still true (smaller) |
| 1.1(b) unit steps of K | no | unchanged |
| 1.1(c) pair injectivity | only differences a(w+1) − a(u+1) | unchanged, for u ≥ r |
| 1.1(d) freeze: successors of a run fill an interval | differences | unchanged |
| 1.1(e) class-1 renewal | yes | becomes co_n(1) − 1; used only in the corollaries S.1/S.2, not in Theorem S |
| 1.2 renewal ⇒ cofinite | consecutive outputs | unchanged: the outputs are still consecutive and unbounded. This gives (ii) from (i). |
| 2.1 finitely many minimal classes | first visit outputs a constant | the constant is A instead of A + 1; still one fixed value, visited finitely often under NoRec |
| 2.2 confinement mod P | only a(n) | unchanged |
| 2.3 run bound | via 1.1(d) | unchanged |
| 2.4 multiplicity bound | via 2.3 | unchanged; seed terms go into T_1 |
| 2.5(a) successor bound | upper bound | still holds (V* − 1) |
| 2.6 Theorem E | a(n+1) > V ⇒ K > V; pair count via 1.1(c) | unchanged; at most r seed pairs are exceptional, which adds r to the count |
| 2.7(b) low points in the window J_v = (K_T(v), K_N(v)] | outputs at visits of v are K_t(v) − 1 | becomes #{z ∈ J_v − 1 : z low} ≤ P(v) + x(v). J_v − 1 ⊂ [1, N], because K_T(v) ≥ 1 (a(0) = 1 is counted). |
| 2.8 window recursion with (DL) | applies (DL) to integer intervals in [1, N+1] | applied to J_v − 1 instead of J_v; unchanged |
| 2.4 (conclusion) | via 2.5 | unchanged |

Hence NoRec is contradictory, which gives (i), and Lemma 1.2 gives (ii). ∎

The Lean proof (05_lean_delta1.md) confirms every row of this table for seed (1, 2). Two rows are realized slightly
differently: the successor formula holds only for n ≥ 1 (so several lemmas carry an index ≥ 1 condition), and in
2.6 the seed pair is excluded by the hypothesis V ≥ 2 instead of adding r to the count. Part (ii) is proved from the
least recurring class (08b Lemma 1.2), without the class-1 renewal of row 1.1(e).

## 3. Proof of (b): δ = 2, g = id

[Corrected 2026-12-05 after an independent referee report, reviews/ANS-001-theoremL-delta2.md §4–§5. The first
version of this section was not a proof: it relied on the old Lemma M3, whose identity is false; its 2.7(b) row
claimed a coverage property that is false (counterexample: seed (1, 2, 1), v = 8, T = 2, N = 71); it ignored the
seed in 1.1(c) and 2.1; and it described E wrongly. The table and the completion below are the repaired versions,
following the referee's repairs. We checked each repair line by line; nobody independent has read this repaired
text.]

Now a(n+1) = K_{n−2}(a(n)) = K_n(a(n)) − 1 − [a(n−1) | a(n)]. This is not a constant shift. Use Lemmas M1–M3 of
02_model.md, with M3 in its corrected form (F), (F2).

| 08b lemma | replacement |
|---|---|
| 1.1(c), pair count | M2: a pair repeats only at consecutive times, only in the form (v, v), and at most twice (M1). The pair count of Theorem E loses a factor 2. With Q = ⌊(N+1)/(H+1)⌋(⌊(N+1)/D⌋ + 1), discarding the indices n < r gives N/2 − 1 − r < 2Q², so the numerical condition becomes **4Q² + 2r + 2 ≤ N** (E2). With the main paper's parameters Q² = O(N^{0.92}), so (E2) holds for large N. |
| 1.1(d), 2.3, run bound | Take an original-style run of visits to v in [u, w] (u ≥ r, u > T_1, no proper divisor of v in (u, w]). Discard the visits at u and u + 1 (at most two). The remaining visits form a complete block with (t_1 − 2, t_k − 2] ⊆ (u, w], so (F2) applies: its outputs miss at most 2 integers of [y_1, y_k]. An interval of ≥ 3P integers contains three integers ≡ 1 (mod P), and outputs after T_1 avoid them (2.2), so the output interval has ≤ 3P − 1 integers. By M2 the remaining visits exceed the distinct outputs by at most one. So k ≤ 3P + 2: **J = 3P + 2** in 2.4. |
| 2.1, minimal classes | Use only first visits at t > max(r, T_1 + 2); the others form a finite set. Such a first visit to a minimal value c outputs K_{t−2}(c) = co_{t−2}(1) + co_{t−2}(c) = A + 0. A constant, so the argument is unchanged. |
| 1.2, renewal | Take a divisor-minimal recurring value c. After its proper divisors stop and after its finitely many gap-1 repeats (M1), every gap between later visits is ≥ 2, so (F2) has e_i = 0 and the outputs increase by exactly 1. Gives (ii). |
| 2.7(b), window inequality | **Replacement proof (W2).** For T ≥ r, let Y be the set of distinct outputs of the h visits to v in (T, N]. By M2, \|Y\| ≥ h − 1. Every output lies in [K_{T−1}(v), K_N(v)], and K_T(v) − K_{T−1}(v) ≤ 1, so at most two elements of Y lie outside J_v = (K_T(v), K_N(v)]. Since \|J_v\| = h + P(v), \|J_v \ Y\| ≤ P(v) + 3. The distinct low elements of Y number at most x(v). So #{y ∈ J_v : y low} ≤ P(v) + x(v) + 3. No freezing is used. |
| 2.8, window recursion | If \|J_v\| < E then h(v) < E; otherwise (DL) and (W2) give (1 − η)(h(v) + P(v)) ≤ P(v) + x(v) + 4, so h(v) ≤ κP(v) + 2x(v) + 8. Together: h(v) ≤ κP(v) + (E + 8) + 2x(v). Here **E = 2^{⌊L/100⌋}** with L = ⌊log₂ N⌋ (08_paper), comparable to N^{1/100}; the first version wrongly called E a power of log N. The parameter check below accommodates E + 8. |

**Completion** (reviews/ANS-001 §5; we re-derived each step). Assume NoRec. Let A be the number of occurrences of 1
and T_1 its last time. By 2.1 there are finitely many minimal values > 1; let P be the product of their primes.
Then no term after T_1 is ≡ 1 (mod P) (2.2, unchanged). Put R = max(r, T_1) + 2, J = 3P + 2, C_0 = R + 2 + A.
- The visits of v > 1 after R split into at most 1 + A + Π_N(v) runs, so co_N(v) ≤ R + 1 + J(1 + A + Π_N(v)) ≤
  J(C_0 + Π_N(v)). Induction on v gives co_N(v) ≤ C_0(2Jτ(v))^{Ω(v)} (M).
- Since a(n+1) = K_{n−2}(a(n)) ≤ K_n(a(n)): Ω(a(n)) < k ⇒ a(n+1) ≤ V_k := A + 2^k C_0 (2J 2^k)^k (S1), and
  #{n : a(n) ≤ V} ≤ A + V C_0 (2JV)^{⌊log₂ V⌋} (S2).
- With the main paper's parameters (T, V, H, D, τ_m, E, b, η, K as in 08_paper) and the recursion of 2.8, the
  weighted sum gives S ≤ 2((E + 8)H_s + 2(X + 1)) (WS2). If X < b = 2^{⌊L/10⌋}, then S = O(N^{0.1}); the terms ≤ V
  number O(N^{0.95}) and every class d < D has co_N(d) = O(N^{0.8}) < H, so both alternatives of Theorem E fail,
  while τ_m H ≤ V and (E2) hold. Contradiction, so X ≥ b.
- The ≥ b low-Ω times have successors ≤ V_K at distinct times (S1), but by (S2) only exp(O(K⁴)) = N^{o(1)} terms are
  ever ≤ V_K. Contradiction. So some value recurs, and the renewal row gives (ii). ∎

## 4. Proof of L′

[Corrected 2026-12-05 after an independent referee report, reviews/ANS-001-theoremL-delta2.md §6. The first version
was a three-line sketch; the referee found that it needs delayed blocks, a window correction and the uniform form of
the hypothesis. The repaired argument follows. Nobody independent has read this repaired text.]

Put C = (δ − 1)B. Start after a cutoff R ≥ max(r, T_1) + δ.
- **Delayed blocks.** Split the visits of v into blocks t_1 < … < t_k so that no proper divisor of v occurs in
  (t_1 − δ, t_k − δ]. With b_i = #{s : t_i − δ < s < t_i, a(s) = v}, identity (F) gives
  y_i = y_1 + (i − 1) + b_1 − b_i. The hypothesis gives Σ b_i ≤ C. So at most C integers are skipped and at most C
  outputs repeat. An output interval of ≥ (C + 1)P integers would contain C + 1 integers ≡ 1 (mod P), more than can
  be skipped. Hence k ≤ (C + 1)P + C − 1, and **J = (C + 1)P + C** is valid. Distinct blocks are separated by
  proper-divisor visits in disjoint delayed windows, so there are at most 1 + A + Π_N(v) blocks.
- **Pair multiplicity.** By M2 the copies of a repeated pair lie within distance < δ of each other, so m copies give
  m − 1 close pairs of visits: m ≤ C + 1. Theorem E needs 2(C + 1)Q² + 2r + 2 ≤ N, true for large N.
- **Window.** The distinct outputs Y of the h(v) visits in (T, N] satisfy \|Y\| ≥ h(v) − C, and at most δ of them lie
  outside J_v (since K_T(v) − K_{T+1−δ}(v) ≤ δ − 1). So #{y ∈ J_v : y low} ≤ P(v) + x(v) + C + δ, and the recursion
  becomes h(v) ≤ κP(v) + E + 2(C + δ) + 2x(v).
- **Renewal.** For a divisor-minimal recurring value, only finitely many close pairs of visits occur; after them and
  after its proper divisors, the outputs increase by exactly 1.

The rest is §3 with these constants. ∎ This uses the **uniform** bound B. It does not prove the value-dependent form
B(v) ≤ v^{O(1)} mentioned in 02_model.md §4.

## 5. Does the theorem decide anything else in the catalogue?

Checked against each open entry of 01_wall.md §1:
- **A384336.R1.H1: decided** (Corollary) [Lean]. This is the only new decision.
- **A124056 MO (2), a|2b, bits, gcd>1:** no.
  - MO (2) is quantitative.
  - a|2b and gcd>1 are not class maps: the counted set is not {j : g(a(j)) | g(a(n))}.
  - In the bits world the class structure exists, but (DL) fails: down-sets need weight v^{Θ(log log v)}.
  - **Missing condition:** a class-map structure with the density lemma (DL) for the class lattice.
- **A350768:** no. The output k·q_k is not a counter of a down-set containing the current term.
  **Missing condition:** an output that is a unit-step counter which counts the current term.
- **A354971:** no. The counter read is occ(a(p_n)) for a pointer p_n ≠ n; the read does not count the current
  term (δ is effectively unbounded and state-dependent). **Missing condition:** (U) of 01_wall §3.
- **mo-396438, A377362, A236266, A353125, A353960:** no counter structure at all. **Missing condition:** (U), or
  one of (P)/(S).
- **A384336 full conjecture (H2):** no. This is a statement about infinite multiplicity of every value, beyond
  (U)+(G) (Hypothesis B).

## 6. What the abstraction teaches

- The proof of the A124056 main theorem uses exactly one dynamical feature: **the current term is counted in its
  own counter no later than one step after it is read.** It may be counted with a lag of up to 2 when equal
  consecutive terms are rare, and Lemma M1 shows they are rare automatically.
- All arithmetic enters through (DL) and the confinement mod P.
- The wall in D_δ for δ ≥ 3 is the first place where the defect of the self-reading is itself a landing event: two
  counters landing on each other's values.
- This suggests that, within this method, every landing problem in the catalogue would have to be reduced first to
  a self-reading counter with a bounded or monotonically controlled defect. None of the open cases is of that form.
