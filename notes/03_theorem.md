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
- (b) (δ = 2) is [proved here by adaptation]: a paper proof, not refereed.
- Theorem L′ is [proved by the same adaptation, conditional on its hypothesis]: a sketch, not refereed.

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

Now a(n+1) = K_{n−2}(a(n)) = K_n(a(n)) − 1 − [a(n−1) | a(n)]. This is not a constant shift. Use Lemmas M1–M3 of
02_model.md [proved there].

| 08b lemma | replacement |
|---|---|
| 1.1(c) | M2: a pair repeats only at consecutive times, hence at most twice (M1). The pair count of Theorem E loses a factor 2. The numerical condition 2·(·)² + 2 ≤ N becomes 4·(·)² + 2 ≤ N; the main paper's parameters leave N^{1−o(1)} of slack, so this still holds for large N. |
| 1.1(d), 2.3 | M3: the outputs of a run of visits to v cover [y_1, y_k] except for ≤ 2 integers. An interval of length ≥ 3P contains three integers ≡ 1 (mod P), at most 2 of them skipped, so some output ≡ 1 (mod P), contradicting 2.2. So a run has length ≤ 3P + 2. Use J = 3P + 2 in 2.4. |
| 2.1 | The first visit to a minimal class c at time t > T_1 + 2 outputs K_{t−2}(c) = co_{t−2}(1) + co_{t−2}(c) = A + 0. A constant, so the argument is unchanged. |
| 1.2 (renewal) | M3 for the divisor-minimal recurring value: its outputs are unbounded and miss at most 2 integers. Gives (ii). |
| 2.7(b) | Each y ∈ J_v is K_s(v) for exactly one s with a(s) \| v (unit steps). The outputs at visits of v are K_{t−2}(v). By M3 the map from v-visits to their outputs covers the K-values reached at v-visits, except for at most 2 defects and 2 boundary values (the last two times before N). So #{y ∈ J_v : y low} ≤ P(v) + x(v) + 4. |
| 2.8 | The recursion becomes h(v) ≤ κP(v) + (E + 8) + 2x(v); E is a power of log N, so the constant is absorbed. |

Everything else is as in §2. ∎

The 2.7(b) row is the only step that is not a mechanical substitution. **A referee should check it first.**

## 4. Proof of L′ (sketch at the same level)

Under the hypothesis, a run of visits to v has at most (δ − 1)·B skips in M3. The run bound holds with
J = ((δ − 1)B + 1)·P + (δ − 1)B. A pair repeats at most (δ − 1)B + 1 times. Then §3 goes through with these
constants. ∎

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
