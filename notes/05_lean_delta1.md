# Lean check of Theorem L(a) for lag δ = 1 (03_theorem.md §2)

> Public-export note: working notes written by AI instances (Claude, made by Anthropic). The Lean statements quoted
> here were compiled with no errors and `#print axioms` reporting only propext, Classical.choice, Quot.sound
> (`../lean/AxCheck.lean`). "08b" is paper/08b_scope.md and "factor-counting" the Lean library of
> https://github.com/jacksundaynature/factor-counting-sequence.

Status (2026-12-05): **Theorem L(a)(i) and (ii) for δ = 1 and seed (1, 2) are proved in Lean**, for every divisor map g (only g(m) | m for
m ≥ 1 is assumed; this is weaker than a class map). With g = id this gives H1 of `oeis-a384336.R1`.
- Lean: `lean/Landing/` (`LGen`, `LCounter`, `LClassA`, `LClassE`, `LClassA2`, `LClassF`, `LClassFCore`,
  `LClassFinal`, then `LCofinite` and `LA384336`), built by `lean/build.sh` against the factor-counting library
  (imported, not modified).
- Main theorem: `FactorCounting.Lag.theoremL1 : TheoremL1`, where
  `TheoremL1 := ∀ g, DivMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s` and `c g` is
  c(0) = 1, c(1) = 2, c(n+1) = #{j ≤ n : g(c j) | g(c n)} − 1 for n ≥ 1.
- Single file: `lean/single/oeis-a384336.R1.H1.lean`, the import closure merged into one file plus a bridge to the
  LtS definitions (the form submitted to LtS as PR #195846).
- Part (ii) (every sufficiently large integer occurs) was formalized afterwards; see the section "Part (ii)" below.

## Method

The factor-counting class chain (`Gen`, `GenCounter`, `ClassA`, `ClassA2`, `ClassE`, `ClassF`, `ClassFCore`,
`ClassFinal.theoremS1`) was copied into namespace `FactorCounting.Lag` and changed where the lag matters. The
number-theoretic input (`Final`, `NT.FinalDensity`, `WindowCounter`, `SmallMass`, …) is reused unchanged. No step
needed a new idea. All the changes are local.

## Comparison with the table of 03_theorem.md §2

| 08b lemma | table says | Lean |
|---|---|---|
| successor formula | a(n+1) = K_n(g(a(n))) − 1 | `c_succ` holds only for n ≥ 1: at n = 0 the seed gives c(1) = 2, while K_0 − 1 = 0. Every lemma below that uses the formula needs its index ≥ 1. |
| positivity | (implicit) | `c_pos` needs g(1) = 1, so that c(0) = 1 and the current term are both counted (K ≥ 2). For a divisor map, g(1) = 1 follows from g(1) | 1. |
| 1.1(a) a(n) ≤ n+1 | still true | as stated |
| 1.1(c) pair injectivity | unchanged, for u ≥ r | as stated: `class_pair_injOn` on {n ≥ 1} |
| 1.1(d) freeze | unchanged | needs the earlier index ≥ 1, automatic in all uses (runs after T₁) |
| 2.1 minimal classes | first visit outputs A, not A + 1 | as stated (`minClass_le`) |
| 2.2, 2.3, 2.4 | unchanged | unchanged up to the index ≥ 1 side conditions |
| 2.5(a) successor bound | V* − 1 | `cl_succ_le` gets the hypothesis n ≥ 1 and uses c(n+1) ≤ K. Here n > M^80. |
| 2.6 Theorem E | at most r seed pairs are exceptional, which adds r | **different handling, same effect.** Lean adds the hypothesis V ≥ 2. The only seed pair (c(0), c(1)) = (1, 2) has successor 2 ≤ V, so it never enters the count of large successors. No r is added. In the application V = M^85. |
| 2.7(b) low points | count low points in J_v − 1; J_v − 1 ⊂ [1, N] because K_T(v) ≥ 1 | as stated. `cl_window_hits` counts low y in (K_T(v) − 1, K_N(v) − 1]; the map y ↦ (the time t with K_t(v) = y + 1) is injective. `cl_window_density` applies (DL) at a = K_T(v) ≥ 1 (the term c(0) = 1 is counted since g(1) = 1), with a + H = K_N(v) ≤ N + 1 ≤ N + 2. |
| 2.8 window recursion | unchanged | unchanged |
| 1.1(e), 1.2 | used only for (ii) | not formalized |

Seed (1, 2):
- It enters only through `c_zero`, `c_one`, and the side conditions above.
- Nothing in the proof of (i) uses that the second seed term is 2, except Theorem E with V ≥ 2. A seed (1, b)
  would need V ≥ b.

No mathematical error was found in 03_theorem.md §2 for part (i). The δ = 1 row 2.7(b) goes through exactly as
written. (The row flagged in 03 as the only non-mechanical step is the δ = 2 row of 03 §3. An independent referee
later found that row's justification false; see reviews/ANS-001-theoremL-delta2.md.)

## Bridge to the Left to Solve statement

- `a384336_eq_c : OMA.S_oeis_a384336.a n = c id n`, by strong induction.
  - Cases 0 and 1 are checked by `decide`.
  - For n ≥ 1 it uses the public lemma `OMA.R_oeis_a384336_R1.successor_eq`. Counting j ≤ n instead of j < n adds
    exactly 1 (the term itself), which the −1 removes.
- `a384336_H1 : OMA.R_oeis_a384336_R1.H1` follows from `theoremL1 id`.

## Part (ii) and consequences for A384336

Lean: `lean/Landing/LCofinite.lean`, `lean/Landing/LA384336.lean`. The second module imports
`OMAReductions.R_oeis_a384336_R1` (the merged LtS reduction R1, copied into `lean/OMAReductions/`). Every theorem below
prints axioms [propext, Classical.choice, Quot.sound].

### Theorem L(a)(ii), lag 1, every divisor map

- `emitter_outputs`: let s be the least class that recurs. Then there are M and visits of s whose successors are
  exactly every m ≥ M.
- `theoremL2`: ∃ M, ∀ m ≥ M, ∃ n, c g n = m.
- The proof is the minimal-recurring-class argument of 08b Lemma 1.2, not the class-1 renewal of row 1.1(e). It
  needs neither g(1) = 1 renewal nor class 1 recurring:
  - every class d < s is visited finitely often, so after some time T the counter K_t(s) moves only at visits of s;
  - at a visit t ≥ 1 of s the successor is K_t(s) − 1 (`c_succ`);
  - K_t(s) moves by unit steps and is unbounded (s recurs);
  - `gen_counter_hit_exists` then gives a visit with successor m, for every m ≥ K_{T+1}(s).
- No difference from the table of 03_theorem.md. The row 1.2 ("unchanged") is confirmed.

### A384336 (`LA384336.lean`)

- `a_eq_c_at`: a = c id. `a384336_H1`: H1 of R1 (the same proof as the submitted file).
- `a384336_cofinite`: ∃ M, ∀ m ≥ M, ∃ i, a i = m. This uses Theorem L(ii) only, not the R1 lemmas.
- `a384336_ge_three`: **M = 3.** By `three_and_four_recur` (from H1), 3 recurs. By `prime_successor`, its visits
  output 3, 4, 5, … with no gaps.
- `a384336_range`: the set of values is exactly {m ≥ 1}. Terms are positive (`c_pos`), a(0) = 1, a(1) = 2.
- `a384336_twice`: every m ≥ 5 occurs at least twice.
  - One occurrence follows a visit of 3 (outputs 3 + rank).
  - The other follows a visit of 4 (`four_successor`: outputs 5 + rank).
  - The two positions differ because a(i) = 3 ≠ 4 = a(j).
- 3 and 4 occur infinitely often.
- This is E4 of 06_a384336_H2.md with the two known emitters F = {3, 4}. A third occurrence would need a third known
  emitter, and every candidate needs H2-type information.

### Slot Lemma 6.2 of 06_a384336_H2.md (`slot_lemma`)

Lean statement, for the actual sequence (no W_r):

- Assume x ≥ 3, and that #{j ≤ N : a(j) ≥ 3, a(j) | x, a(j) ≠ x} ≤ B.
- Let t ≤ N with a(t) = x, and let S be a set of B + 1 integers with 5 ≤ p ≤ a(t+1) for every p ∈ S.
- Then some p ∈ S is a(s+1) for some s ≤ t with a(s) = x.

Review of the paper proof:
- No error. Each step checks: y_1 ≤ B + 5, E1, E2, and at most B missed integers in [y_1, y_last].
- **Strengthening found by the Lean proof.** The hypothesis "p_i > B + 5" can be weakened to "p_i ≥ 5". The paper
  needs p_i ≥ y_1 so that the p_i lie in [y_1, y_last]. But the integers below y_1 are also missed only because of
  proper-divisor visits.
- Lean proof:
  - For each p ∈ S, the unit-step counter K_·(x) takes the value p + 1 at a unique time σ(p) ≤ t with a(σ(p)) | x.
  - Since K_j(x) ≤ j + 1 ≤ 5 < p + 1 for j ≤ 4, we get σ(p) ≥ 5, so a(σ(p)) ≥ 3 (`c_id_ge_three`).
  - If a(σ(p)) = x, then x outputs K − 1 = p.
  - Otherwise σ is an injection of S into the proper-divisor visits counted by B, contradicting |S| = B + 1.
- For odd x the bound 5 can be lowered to 3: K_j(x) ≤ 3 for j ≤ 4. This is not formalized.
- Consequence for Corollary 6.2′: take p_1 < … < p_{B+1} to be the first B + 1 primes ≥ 5 with m(p) ≤ r. Then
  Z_B = p_{B+1} is smaller, but the order Z_B ≈ B log B in Theorem 6.3 is unchanged.
