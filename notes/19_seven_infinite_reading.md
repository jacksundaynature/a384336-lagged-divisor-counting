# A paper reading of the argument of PR #281431: 7 occurs infinitely often in A384336

**Theorem.** The value 7 occurs infinitely often in OEIS A384336.

**Whose argument this is.** The argument is due to the author of the pull request
[lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431), @Valdemar1703 (opened on
2026-12-13; the PR text names the agent "codex" and the model "gpt-6.3-astra"). The PR presents it as a Lean proof. We found
none of the new ideas below. Claude (an AI system made by Anthropic) read the Lean file as text and wrote this paper version. The notation, the
use of exponents of one parameter T instead of powers of 2, and the wording of the proofs are ours, so any error in them is
ours too.

**Status.**
- One AI referee (OpenAI Codex) checked this paper version (`reviews/ANS-549`: proved, with one clarification about §6, made here). The pull request names the same family of models for its
  own proof, so the referee may not be independent of the source of the argument. No human has checked this text.
- **The Lean file compiles** (added later on 2026-12-24; this text first said that we had not built it). We built it with Lean v4.33.1, together with
  our Lean code: its theorem `through_seven` and our proof of its only hypothesis (some value occurs infinitely often, `a384336_H1`) give that 3, 4, 5, 6 and 7 occur infinitely often, without
  hypotheses, without `sorry`, and with only the axioms `propext`, `Classical.choice` and `Quot.sound`. Details: `records/pr281431-build/README.md`. The build checks the Lean proof, not this paper version. The file read and built is
  `reductions/oeis-a384336.R1.H2.R2.lean` at commit 42e22e2 (SHA-256
  `267472f92a6fbe0fb94cfd40c8bb38d50a7ffae85b6647956b7e8af7c350e13c`).
- **Out of scope:** the parts of the PR about the values 5 and 6 (`five_recurs`, `six_recurs`). They compiled in the same
  build, but we did not read them as proofs.
  The proof below assumes that 3, 4 and 5 occur infinitely often. This is known independently (`five_infinite` for 5 and
  earlier results for 3 and 4; Lean, note 13 of this repository). That 6 occurs infinitely
  often is not used.

**Used later.** Note 20 (`20_eight_eleven_thirteen.md`) adapts the method of this argument to a different hypothesis: 8, 11 and 13 all occur
only finitely often. Under it, all but finitely many primes occur exactly five times. That note uses the theorem above for some of its
results and says which. Note 21 (`21_eight_finite_four_slow.md`) also uses the theorem above, in one lemma. Nothing in this note depends on notes 20 and 21.

## 0. Definitions and elementary facts

a(1) = 1, a(2) = 2, and a(t+1) = #{s < t : a(s) | a(t)} for t ≥ 2. The sequence begins 1, 2, 1, 1, 2, 4, 5, 3, 3.

- C_N(x) = #{t ≤ N : a(t) = x}. A *visit* of x is a position t with a(t) = x, and its *output* is a(t+1).
- P_N(x) = Σ_{d|x, d<x} C_N(d), and F_N(x) = P_N(x) + C_N(x).
- x is *finite* if it occurs only finitely often, and *infinite* otherwise.
- Letters p, q denote primes. π is the prime counting function.

**(0.1)** If a(t) = x and t ≥ 2, then a(t+1) = Σ_{d|x} C_{t−1}(d). For t ≥ 6 we have a(t) ≥ 3, C_{t−1}(1) = 3 and
C_{t−1}(2) = 2. (The first six terms contain three 1's and two 2's, and every output from a position t ≥ 6 is at least
C_{t−1}(1) = 3.) So all visits of values ≥ 3 are at positions ≥ 6.

**(0.2)** For a fixed x ≥ 3 the outputs strictly increase from one visit to the next, because C(x) has gone up by one and the
other counts have not gone down. In particular different visits of x have different outputs.

**(0.3)** At a visit t:
- p ≥ 3: the output is 3 + C_{t−1}(p). So the j-th visit of p outputs j + 2.
- 4: the output is 5 + C_{t−1}(4). So the j-th visit of 4 outputs j + 4.
- pq, with 3 ≤ p < q: the output is 3 + C_{t−1}(p) + C_{t−1}(q) + C_{t−1}(pq).

**(0.4)** a(t) ≤ t for all t. So for every N₀, all visits of all values x ≥ N₀ are at positions ≥ N₀. Hence, given finitely many finite
values, for all large x no visit of x outputs one of them.

**(0.5) Deliveries.** Let d ∈ {3, 4, 5}, y ≥ 5 and C_N(d) ≥ y. By (0.3), d outputs y at exactly one of its visits, and this
visit is number y − 2 or y − 4, so it is not the last visit of d up to N. Hence that output y is at a position ≤ N. We say that d *has delivered* y by N. Moreover d delivers every u with 5 ≤ u < y before
it delivers y. If D ⊂ {3, 4, 5} and all d ∈ D have delivered y by N, then C_N(y) ≥ |D|, and if C_N(y) = |D|, then every
visit of y up to N is a delivery by an element of D.

**(0.6) Counting sources.** If m different values x each have a visit t ≤ N with output in a set S, then
m ≤ Σ_{s∈S} C_{N+1}(s) ≤ 1 + Σ_{s∈S} C_N(s). In particular, by (0.3),
#{p ≥ 3 : C_N(p) ≥ j} ≤ C_N(j+2) + 1.

**(0.7) Chebyshev.** π(y) ≥ y^{1−o(1)}. So if π(y) ≤ m, then y ≤ m^{1+o(1)} as m → ∞.

Write U_N, V_N, Z_N for C_N(3), C_N(4), C_N(5). They tend to infinity, because 3, 4, 5 are infinite. We omit N when it is clear.
o(1) refers to N → ∞ or, from §3 on, to T → ∞.

**Hypothesis F_7, in force from here to the end:** 7 is finite.

**(0.8)** The fifth visit of a prime outputs 7. So there is B₀ such that every prime p ≥ B₀ has at most four visits in total. By
(0.5) it has at least three.

## 1. Two general bounds

**Lemma 1 (inversion).** Let r ∈ {0, 1, 2}, v ≥ r + 3 and N ≥ 6. Let y be such that y ≤ C_N(v) and y ≤ C_N(d) for all d with
3 ≤ d ≤ r + 2. Then

    π(y) ≤ C_N(r+3) + P_N(v) + 4.

*Proof.* Let L be the set of outputs of the visits of v at positions ≤ N − 1. By (0.2), |L| ≥ C_N(v) − 1. By (0.1),
L ⊂ [1, F_N(v)]. Let P be the set of primes in [5, y]. Then |P| ≥ π(y) − 2, and P ⊂ [1, F_N(v)] because y ≤ C_N(v). So

    |P ∩ L| ≥ |P| + |L| − F_N(v) ≥ π(y) − 3 − P_N(v).

Let p ∈ P ∩ L. By (0.5) the r values 3, …, r + 2 have delivered p by N. The value v is not one of them, and it also has output p at
a position ≤ N. So C_N(p) ≥ r + 1. By (0.6) the number of such p is at most C_N(r+3) + 1. ∎

**Lemma 2 (upper bound).** For 3 ≤ v ≤ 11, C_N(v) ≤ U_N^{1+o(1)}.

*Proof.* Induction on v. For v = 3 it is trivial. For v > 3 take r = 0 and y = C_N(v) in Lemma 1:
π(C_N(v)) ≤ U + P_N(v) + 4. Every proper divisor of v is at most 2, where the count is at most 3, or is covered by the induction. So the right side is
≤ U^{1+o(1)}. Now use (0.7). ∎

(Lemma 2 does not use F_7.)

## 2. The counts of 4 and 5 are not much smaller than that of 3

**Lemma 3.** V_N ≥ U_N^{1−o(1)}.

*Proof.* Fix one prime p ≥ max(B₀, 7), and let s be its total number of visits, so s ∈ {3, 4}. Let y = ⌊U_N/p⌋. Let K be a constant, so
large that for x ≥ K every visit of x comes after the last visit of p and does not output 7, and K > p. Consider the primes q with K ≤ q ≤ y.

(i) If C_N(q) ≥ 2, the second visit of q outputs 4. By (0.6) there are at most V + 1 such q.

(ii) Suppose C_N(q) ≤ 1. Since pq ≤ U, 3 has delivered pq by N. Let t ≤ N be the position of this visit of pq. Since 3 delivered
q earlier, C_{t−1}(q) = 1. At each visit t′ of pq the output is 3 + s + C_{t′−1}(q) + C_{t′−1}(pq). We claim that pq outputs
8 at a visit ≤ t.
- *s = 4.* The first visit of pq is at a position ≤ t, so C(q) ∈ {0, 1} there, and the output is 7 or 8. It is not 7, so it is 8.
- *s = 3.* If t were the first visit of pq, it would output 3 + 3 + 1 = 7, which is excluded. So there are two visits ≤ t. The
  second one has C(q) ∈ {0, 1} and outputs 7 or 8, hence 8.

By (0.6) there are at most C_N(8) + 1 such q.

Together π(y) ≤ V + C_N(8) + O(1). Next, Lemma 1 with r = 1, v = 8 and y₁ = min(C_N(8), U) gives
π(y₁) ≤ V + P_N(8) + 4 ≤ 2V + 9, since P_N(8) = 3 + 2 + V.
- If C_N(8) ≥ U, then π(U) ≤ 2V + 9, and the lemma follows from (0.7).
- Otherwise C_N(8) ≤ V^{1+o(1)}. Then π(y) ≤ V^{1+o(1)} with y = ⌊U/p⌋, and the lemma follows from (0.7), since p is fixed. ∎

**Lemma 4.** There is a prime with exactly four visits in total.

*Proof.* Suppose not. By (0.8) there is B₁ such that every prime ≥ B₁ has exactly three visits, and by (0.5) they are its deliveries by 3, 4 and 5. So no
value other than 3, 4, 5 ever outputs a prime ≥ B₁.

*11 is finite.* Otherwise the visits of 11 output all integers ≥ 3, by (0.3), including primes ≥ B₁.

*A bound for 10.* The outputs of 10 at positions ≤ N − 1 are at least C_N(10) − 1 different integers in [1, F_N(10)], and none is a
prime ≥ B₁. So C_N(10) − 1 ≤ F_N(10) − π(F_N(10)) + B₁. Since P_N(10) = 3 + 2 + Z,

    π(C_N(10)) ≤ π(F_N(10)) ≤ Z_N + B₁ + 6.                                      (1)

*Many outputs 10.* Let T be a large integer. Let n be a position with U_n = T⁶, and m the first position with Z_m = T⁴. By Lemma 3,
V_n ≥ T^{6−o(1)}, so U_n and V_n are both ≥ T⁴. Let B be a constant such that B ≥ B₁ and every x ≥ B never outputs 7 or 11. Let p < q be primes in
[B, T⁴] such that pq has no visit up to n.

By (0.5) pq has at least three visits. Let t₁ < t₂ < t₃ be the first three; all are > n. By (0.5), 3 and 4 have delivered p and q by n. So
C_{t−1}(p), C_{t−1}(q) ∈ {2, 3} for t = t₁, t₂, t₃.
- The output at t₁ is 3 + C(p) + C(q). It is not 7, so C(p) + C(q) ≥ 5 at t₁, and therefore also at t₃.
- The output at t₃ is 5 + C(p) + C(q) ∈ {10, 11}. It is not 11, so it is 10, and C(p) + C(q) = 5 at t₃.
- So C_{t₃−1}(p) = 2 or C_{t₃−1}(q) = 2. If Z_{t₃−1} ≥ T⁴, then 3, 4 and 5 would all have delivered p and q by t₃ − 1, and
  both counts would be 3. So t₃ − 1 < m, and the output 10 is at a position ≤ m + 1.

The number of pairs p < q in [B, T⁴] is T^{8−o(1)}. If pq has a visit up to n, its first visit outputs at most 3 + 3 + 3 = 9, so by
(0.6) and Lemma 2 there are at most T^{6+o(1)} such pairs. Different pairs have different products. So C_m(10) ≥ T^{8−o(1)}. But (1)
and (0.7) give C_m(10) ≤ T^{4+o(1)}. This is a contradiction for large T. ∎

**Lemma 5.** Z_N ≥ U_N^{1−o(1)}.

*Proof.* Fix a prime p with exactly four visits (Lemma 4). Then p ≥ 7, because 2 has two visits and 3, 5 have infinitely many. Let
y = ⌊min(U, V)/p⌋, and let K be a constant chosen as in the proof of Lemma 3. Consider the primes q with K ≤ q ≤ y.

(i) If C_N(q) ≥ 3, the third visit of q outputs 5. There are at most Z + 1 such q.

(ii) Suppose C_N(q) ≤ 2. Since pq ≤ min(U, V), 3 and 4 have both delivered pq by N. Let t ≤ N be the later one of these two visits of pq. Both 3
and 4 delivered q before that, so C_{t−1}(q) = 2. Also k := C_{t−1}(pq) ≥ 1. The output at a visit t′ of pq is
7 + C_{t′−1}(q) + C_{t′−1}(pq).
- If k = 1, the output at t is 7 + 2 + 1 = 10.
- If k ≥ 2, the first visit outputs 7 + C(q) ≠ 7, so C(q) ≥ 1 from the first visit on. The third visit is at a position ≤ t, so C(q) ∈ {1, 2} there, and it outputs
  9 + C(q) ∈ {10, 11}.

By (0.6) there are at most C_N(10) + C_N(11) + 1 such q.

So π(y) ≤ Z + C_N(10) + C_N(11) + O(1). Put M = min(U, V), so M ≥ U^{1−o(1)} by Lemma 3. Lemma 1 with r = 2 gives

    π(min(C_N(10), M)) ≤ Z + (5 + Z) + 4,   π(min(C_N(11), M)) ≤ Z + 3 + 4.

If C_N(10) ≥ M or C_N(11) ≥ M, then π(M) ≤ 2Z + 9. Otherwise both are ≤ Z^{1+o(1)}, and π(y) ≤ Z^{1+o(1)} with y = ⌊M/p⌋. In both cases
Z ≥ M^{1−o(1)} ≥ U^{1−o(1)}. ∎

## 3. Set-up for the two final steps

Let T be a large integer. For an integer x ≥ 1, *time x* means the first position n with U_n = T^x. It exists because 3 is infinite. Only finitely many
x are used. By Lemmas 2, 3 and 5, at time x

    C_n(v) ≤ T^{x+o(1)} for 3 ≤ v ≤ 11,   and   U_n, V_n, Z_n ≥ T^{x−o(1)}.        (2)

So for every fixed b < x and T large, 3, 4 and 5 have delivered every integer in [5, T^b] by time x. (The referee made the
estimates explicit: C_N(v) = O(U log² U) for 3 ≤ v ≤ 11, V ≥ cU/log² U and Z ≥ cU/log⁴ U with a constant c > 0, for large N. So one error
term o(1) serves all the times used.)

Let B ≥ B₀ be a constant with B > 11. For a position n let A(n) be the set of products pq of primes B ≤ p < q that have a visit up to n. The first visit of
such a product outputs at most 3 + 4 + 4 = 11. By (0.6) and (2), at time x

    |A(n)| ≤ T^{x+o(1)}.                                                          (3)

A product pq determines the pair p < q.

## 4. 11 is infinite

**Proposition 6.** 11 is infinite.

Suppose that 11 is finite. Enlarge B so that no x ≥ B ever outputs 11.

**Lemma 7.** Let b < x and c < x′ be fixed, x < x′, and let n < n′ be the times x and x′. For T large the following holds. Let B ≤ p < q be primes with
q ≤ T^b, pq ≤ T^c and pq ∉ A(n). Then the fourth visit of p or the fourth visit of q is at a position in (n, n′].

*Proof.* By §3, C_n(p) and C_n(q) are ≥ 3, and they are ≤ 4 by (0.8). By §3 at time x′, pq has at least three visits up to n′. Let
t₁ < t₂ < t₃ be its first three visits. They lie in (n, n′]. Suppose that neither p nor q has its fourth visit in (n, n′]. Then neither has any visit there,
so C_{t_j−1}(p) = C_n(p) and C_{t_j−1}(q) = C_n(q) for j = 1, 2, 3. Put σ = C_n(p) + C_n(q) ∈ {6, 7, 8}. The output at t_j is
3 + σ + (j − 1). For j = 9 − σ ∈ {1, 2, 3} it is 11, a contradiction. ∎

*Proof of Proposition 6.* Let n₀ < n₁ < n₂ < n₃ be the times 7, 9, 11, 13. Let 𝒫 be the set of primes in [B, T⁴] and 𝒬 the set of
primes in (T⁴, T⁶]. So |𝒫| = T^{4−o(1)} and |𝒬| = T^{6−o(1)}.

*First interval: most p ∈ 𝒫 have their fourth visit by n₁.* Let 𝒫₀ = {p ∈ 𝒫 : C_{n₁}(p) ≤ 3}. If p < q are in 𝒫₀, neither has its fourth
visit in (n₀, n₁]. By Lemma 7 with (x, x′, b, c) = (7, 9, 4, 8), pq ∈ A(n₀). So by (3) ½|𝒫₀|(|𝒫₀| − 1) ≤ T^{7+o(1)}, and
|𝒫₀| ≤ T^{7/2+o(1)} < ½|𝒫|.

*Last interval: most q ∈ 𝒬 have no fourth visit by n₂.* Let 𝒬₁ = {q ∈ 𝒬 : C_{n₂}(q) = 4}. If p < q are in 𝒬₁, neither has its fourth visit in
(n₂, n₃]. By Lemma 7 with (11, 13, 6, 12), pq ∈ A(n₂). So by (3) |𝒬₁| ≤ T^{11/2+o(1)} < ½|𝒬|.

*Middle interval.* Let p ∈ 𝒫 \ 𝒫₀ and q ∈ 𝒬 \ 𝒬₁. The fourth visit of p is at a position ≤ n₁. The fourth visit of q, if there is one, is after
n₂. So neither is in (n₁, n₂]. By Lemma 7 with (9, 11, 6, 10), pq ∈ A(n₁). There are at least ¼|𝒫||𝒬| = T^{10−o(1)} such products,
but |A(n₁)| ≤ T^{9+o(1)} by (3). This is a contradiction for large T. ∎

## 5. End of the proof

By Proposition 6, 11 is infinite. By (0.3) its j-th visit outputs j + 2. So (0.5) holds for d = 11 as well, and 11 delivers every large integer
exactly once. By (0.8), after enlarging B, every prime p ≥ B has exactly four visits, and they are its deliveries by 3, 4, 5 and 11. So no other value
ever outputs a prime ≥ B.

*13 and 14 are finite.* If 13 were infinite, its visits would output all integers ≥ 3. If 14 were infinite, then after the last 7 the
output of 14 would be 5 + C(7) + C(14), with C(7) constant, so it would increase by exactly 1 from visit to visit, and the visits of 14 would output all large integers. In both cases a prime ≥ B
is output by a value other than 3, 4, 5, 11, a contradiction.

Enlarge B so that no x ≥ B ever outputs 13 or 14. Let n be time 6, and m the first position with C_m(11) = T⁴. Let
B ≤ p < q ≤ T⁴ be primes with pq ∉ A(n).

By the four deliveries pq has at least four visits. Let t₁ < t₂ < t₃ < t₄ be the first four; all are > n. By §3, C_n(p), C_n(q) ≥ 3. So at these visits C(p), C(q) ∈ {3, 4}.
- The output at t₄ is 6 + C(p) + C(q) ∈ {12, 13, 14}. It is not 13 or 14, so C(p) = C(q) = 3 at t₄, and hence also at t₃.
- So the output at t₃ is 5 + 3 + 3 = 11.
- If C_{t₃−1}(11) ≥ T⁴, then 3, 4, 5 and 11 would all have delivered q by t₃ − 1, so C_{t₃−1}(q) = 4. This is false. So t₃ − 1 < m, and this
  output 11 is at a position ≤ m + 1.

There are T^{8−o(1)} pairs p < q, and by (3) at most T^{6+o(1)} of them have pq ∈ A(n). By (0.6)
C_m(11) ≥ T^{8−o(1)}. But C_m(11) = T⁴. This is a contradiction for large T. So F_7 is false. ∎

## 6. Correspondence with the PR and with notes 16 and 17

(K1)–(K4) are the inputs listed in note 16 §0: (K1) deliveries; (K2) the clock inequalities π(V) ≤ U + 3, π(Z) ≤ U + 3,
π(min(U, Z)) ≤ V + 3; (K3) π(F_N(x) − 1) ≤ U + 3 + P_N(x); (K4) the outputs at the j-th visit. "New" means that we do not have
this step in notes 16 and 17. Line numbers are those of the file named at the top. The PR uses 0-based indices and counts c n v
over the first n terms.

| Step here | Lemmas in the PR (line) | Input from notes 16, 17 |
|---|---|---|
| (0.1)–(0.3) | `ones` 137, `twos` 141, `outcome` 145, `out_strict` 151, `prime_out` 171, `pair_out` 360 | (K4) |
| (0.4) | `beyond_indices` 283, `after_last` 2965 | note 16 §1 |
| (0.5) | `list_hit` 182, `sources` 199, `lists_count` 218, `lists_all` 238, `earlier_in_list` 367 | (K1) |
| (0.6) | `through` 549, `sum_next_le` 561 | counting of pairs, note 16 §4(b) |
| (0.7) | `pi_scale` 872, `reduce_count` 892 | the same estimate |
| (0.8) | `prime_cap` 226 | note 16 §1 |
| Lemma 1 | `common_gaps` 2617 | r = 0 is (K3); r = 1, v = 5 is the third inequality of (K2). The general form is new, with the same proof |
| Lemma 2 | `fixed_upper` 2676 | (K3) |
| Lemma 3 | `two_charges` 2716, `finish_in` 2748, `fixed_charge` 2775, `charge_bound` 2808, `no_lag` 2832 (r = 1), `fourth_fast` 2884 | (K1), (K4). New as a statement under F_7 alone; note 16 §4(c) gets a similar bound only under extra hypotheses |
| Lemma 4 | `cap_three_block` 2973 (with `missing_primes` 685, `stopped` 2949), `force_ten` 3062, `many_forced` 3212, `fourth_prime` 3239 | (K1), (K3), (K4). New: counting the outputs of *third* visits of pq |
| Lemma 5 | `no_lag` 2832 (r = 2), `three_fast` 3277 | as for Lemma 3 |
| §3, (3) | `available_products` 3035, `single_cost` 3199, `prime_pool` 3138, `clock_exact` 2905 | (K3), (K4); the pair bound of note 16 §4(b) is similar |
| Lemma 7 | `fourth_between` 3294, `prime_interval` 3317 | (K1), (K4). New |
| Proposition 6 | `fresh_product` 3152, `large_class` 3352, `fresh_cross` 3172, `eleven_unavoidable` 3376 | New: three time intervals and two sizes of primes |
| §5 | `prime_supply` 2911, `four_count` 2931, `cap_four_block` 3005, `force_eleven` 3100, `many_forced` 3212, `seven_recurs` 3432 | the structure of note 16 §1; (K1), (K4). New: counting third visits |

**Differences from the PR.**
- The PR fixes one large t. It uses primes up to 2^{400t} and primes between 2^{400t} + 1 and 2^{600t}, with at least 2·2^{398t} and
  2·2^{598t} primes in the two sets, and the four times U = 2^{700t}, 2^{900t}, 2^{1100t}, 2^{1300t}. With T = 2^{100t} these are our
  exponents 4, 6 and 7, 9, 11, 13.
- The PR has fixed losses in the exponents, for example 45 in `available_products`, which is 0.45 in the exponent of T. They do not
  become o(1) under T = 2^{100t}. Our o(1) comes from the proofs above, which use the prime counting function more sharply. (This point was corrected after the
  referee report.)
- The constants in Lemma 1 and in (1) differ slightly.
- The table was made by reading the statements and proofs as text. It is not a formal correspondence, and it lists ingredients, not
  all dependencies. For example, Lemmas 3 and 5 also use Lemma 1 and (0.7).

## 7. Where an error would matter most

For a referee, these are the places that we consider the most delicate.
1. The end of (0.5) and the shift by one position: a delivery is at a position ≤ N, but an output of a visit t ≤ N can be at N + 1. (0.6) allows for
   this.
2. Lemma 3, case s = 3, and Lemma 5, case k ≥ 2: the visits that output 8, 10 or 11 must be at positions ≤ N, where the bound on C_N(q) applies.
3. Lemma 4: the bound (1) uses the contrary hypothesis (no prime with exactly four visits), and the proof uses Lemma 3 but not Lemma 5.
4. Lemma 7: neither prime has *any* visit in (n, n′] unless it is its fourth. This needs C_n(p), C_n(q) ≥ 3 at the beginning of the interval, that is, b < x.
5. Proposition 6: the inequalities between exponents, 7 < 2·4 < 9, 9 < 4 + 6 < 11, 11 < 2·6 < 13, and 4 < 7, 6 < 9, 6 < 11.
6. §5: 14 is not prime and its divisor 7 is finite only by F_7.
