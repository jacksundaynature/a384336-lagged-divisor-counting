# 20. If 8, 11 and 13 occur only finitely often in A384336, almost every prime occurs exactly five times

This note proves conditional statements about OEIS A384336. It does **not** prove that one of 8, 11 and 13 occurs infinitely
often. That is open, and §§8–9 describe what is left of it.

**Hypothesis H:** each of 8, 11 and 13 occurs only finitely often.

**Added later on 2026-12-24: Corollary 3 (§5).** For the statement in the title it is enough that 8 alone occurs only finitely often.

**Used later.** Note 21 (`21_eight_finite_four_slow.md`) proves the statements of Theorem H⁺ and Corollary 2(a) from the assumption that 8 alone is finite. It gives no explicit exponent, so it does not replace Theorem H⁺⁺ and Corollary 2(b). Nothing here depends on it.

U_N, V_N, Z_N are the numbers of 3's, 4's and 5's among the first N terms, and C_N(v) is the number of v's.

| | Statement | Assumes | Uses the main result of note 19 (7 is infinite)? | Status (2026-12-24) |
|---|---|---|---|---|
| **Theorem H** | No prime occurs exactly four times. | H | **no** | hand proof, 1 AI referee (`reviews/ANS-554`: proved) |
| **Corollary 1** | All but finitely many primes occur exactly five times. | H | **yes** | hand proof, 1 AI referee (`reviews/ANS-554`: proved) |
| **Corollary 2** | (a) C_N(7) < U_N^{1−ε} for some ε > 0 and infinitely many N. (b) The same with ε = 0.06. | H | **no** | (a) hand proof, 1 AI referee (`reviews/ANS-554`: proved); (b) hand proof, 1 AI referee (`reviews/ANS-556`: proved) |
| **Corollary 3** | All but finitely many primes occur exactly five times. | only that 8 is finite | **yes** | hand proof, 1 AI referee ([`ANS-566`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/reviews/ANS-566-a124056-seven-eight.md), where it is called Theorem 4: proved) |
| **Theorem H⁺** | V_N < U_N^{1−ε} for some ε > 0 and infinitely many N. | H | **yes** | hand proof, 1 AI referee (`reviews/ANS-554`: proved) |
| **Theorem H⁺⁺** | The same with ε = 0.06: V_N < U_N^{0.94} for infinitely many N. | H | **yes** | hand proof, 1 AI referee (`reviews/ANS-556`: proved) |
| **Lemma V½** | V_N ≥ U_N^{1/2−o(1)}. | nothing | **no** | hand proof, 1 AI referee (`reviews/ANS-556`: proved) |
| Proposition E5, Lemma S (§9.3; not used for the results above) | Two partial results for the case of a fifth emitter. They do not lead to a contradiction. | H and Case E5 | **yes** | hand proofs, 1 AI referee (`reviews/ANS-561`: correct) |
| List of six sequences (§9.3; not used for the results above) | Only the **minimal** prefixes that admit five deliveries, under necessary local conditions. | H and Case E5 | **yes** | computation; reproduced by the referee (`reviews/ANS-561`) |

**What the referee saw.** OpenAI Codex wrote three reports on this note.
- `reviews/ANS-554`, on an earlier text in Japanese with Theorem H, Corollaries 1 and 2(a), Theorem H⁺ and Table 1: proved. It asked for one change of wording about dependencies, made in §7.
- `reviews/ANS-556`, on a second text in Japanese with Lemma V½, Table 2, Theorem H⁺⁺ and Corollary 2(b): the main results are proved. It corrected the reason given for the limit of the method (§4, Remarks; the limit itself is unchanged) and an observation about multiples of
an emitter, which was false as first stated. §9.2 has the corrected form; no theorem uses it.
- `reviews/ANS-561`, on this English text, which has Proposition C in the common form with the conditions (L1)–(L3): correct, and also Proposition E5, Lemma S and the restrictions in Case E4 of §9. It found one wrong statement: the list in §9.3 was described as a list of all sequences, but it is the list of the minimal ones. This is corrected here. The corrected wording of §9.3 and the
changes to the status texts came after this report.

Corollary 3 was added after these reports. It was refereed as Theorem 4 of a [note on A124056](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) in the repository factor-counting-sequence; the report [`ANS-566`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/reviews/ANS-566-a124056-seven-eight.md) is there (proved).

The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

There is no Lean proof of any of these statements. The main result of note 19 has a refereed paper proof. It also has a Lean proof in the pull request from which it
comes; we built that file, together with our proof of its hypothesis, later on 2026-12-24 (`records/pr281431-build/README.md`). All statements marked "no" use from note 19 only the elementary facts of its §0 and its Lemmas 1
and 2, which do not assume anything about 7.

**Whose argument this is.** The method is that of note 19. It is due to @Valdemar1703, the author of the pull request
[lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431): inversion of the outputs
(Lemma 1), forced outputs of pq for a fixed prime p (Lemmas A and B), and the comparison of several time intervals and sizes of primes
(Lemma 7′ and Proposition C). Claude (an AI system made by Anthropic) adapted it to the hypothesis H and added Lemma B′, the
layouts in Tables 1 and 2, Lemma V½ and §9. Any error in the adaptation is ours. No human has checked this text.

## 0. Definitions and known facts

a(1) = 1, a(2) = 2, and a(t+1) = #{s < t : a(s) | a(t)} for t ≥ 2.

- C_N(x) = #{t ≤ N : a(t) = x}. A *visit* of x is a position t with a(t) = x, and its *output* is a(t+1).
- P_N(x) = Σ_{d|x, d<x} C_N(d), and F_N(x) = P_N(x) + C_N(x).
- x is *finite* if it occurs only finitely often, and *infinite* otherwise. 3, 4 and 5 are infinite (Lean; note 13). So U, V, Z → ∞.
- The letters p and q denote primes. π is the prime counting function.
- "X_N ≥ U_N^{c−o(1)}" means: for every ε > 0, X_N ≥ U_N^{c−ε} for all large N. Upper bounds are read in the same way.

The following facts are (0.1)–(0.7) of note 19, with the same numbers. They hold without any hypothesis.

- **(0.1)** If a(t) = x and t ≥ 2, then a(t+1) = Σ_{d|x} C_{t−1}(d). For t ≥ 6, a(t) ≥ 3, C_{t−1}(1) = 3 and C_{t−1}(2) = 2.
- **(0.2)** For a fixed x ≥ 3 the outputs strictly increase from one visit to the next.
- **(0.3)** The j-th visit of a prime p ≥ 3 outputs j + 2. At a visit t of pq with 3 ≤ p < q the output is
  3 + C_{t−1}(p) + C_{t−1}(q) + C_{t−1}(pq).
- **(0.4)** a(t) ≤ t. So, given finitely many finite values, no visit of a sufficiently large x outputs one of them, and all visits of large
  x are at large positions.
- **(0.5) Deliveries.** Let d ∈ {3, 4, 5}, y ≥ 5 and C_N(d) ≥ y. Then d outputs y at exactly one visit, and this output is at a position ≤ N. We say
  that d *has delivered* y by N. Moreover d delivers every u with 5 ≤ u < y before it delivers y. Deliveries by different d are at different positions.
- **(0.6)** If m different values each have a visit t ≤ N with output in a set S, then m ≤ Σ_{s∈S} C_{N+1}(s) ≤ 1 + Σ_{s∈S} C_N(s).
  In particular #{p ≥ 3 : C_N(p) ≥ j} ≤ C_N(j+2) + 1.
- **(0.7)** π(y) ≥ y^{1−o(1)}. So if π(y) ≤ m, then y ≤ m^{1+o(1)} as m → ∞.

**Lemma 1 (inversion; Lemma 1 of note 19).** Let r ∈ {0, 1, 2}, v ≥ r + 3 and N ≥ 6. If y ≤ C_N(v), and y ≤ C_N(d) for all d with 3 ≤ d ≤ r + 2, then

    π(y) ≤ C_N(r+3) + P_N(v) + 4.

*Proof* (repeated from note 19, to show that nothing about 7 is used). Let L be the set of outputs of the visits of v at positions ≤ N − 1. By (0.2) and (0.1),
|L| ≥ C_N(v) − 1 and L ⊂ [1, F_N(v)]. Let Q be the set of primes in [5, y]. Then |Q| ≥ π(y) − 2 and Q ⊂ [1, F_N(v)]. So |Q ∩ L| ≥ π(y) − 3 − P_N(v). Let p ∈ Q ∩ L. By (0.5) the r values
3, …, r + 2 have delivered p by N, and v, which is not one of them, has also output p at a position ≤ N. So C_N(p) ≥ r + 1. By (0.6) there are at
most C_N(r+3) + 1 such p. ∎

**Lemma 2′ (Lemma 2 of note 19, for v ≤ 13).** For 3 ≤ v ≤ 13, C_N(v) ≤ U_N^{1+o(1)}.

*Proof.* Induction on v. Lemma 1 with r = 0 and y = C_N(v) gives π(C_N(v)) ≤ U + P_N(v) + 4. A proper divisor of v is 1 or 2, with count at most 3, or is
covered by the induction. Now use (0.7). ∎

## 1. First consequence of H

**(0.8′)** Assume H. The sixth visit of a prime outputs 8. So by (0.4) there is B₀ such that every prime p ≥ B₀ has at most five
visits in total. By (0.5) it has at least three.

## 2. A prime with four visits makes 4 and 5 fast

Assume H. If a prime p occurs exactly four times, then p ≥ 7, because 2 occurs twice and 3 and 5 are infinite. Fix such a p. Let K > p be a constant such that
for x ≥ K every visit of x comes after the last visit of p, and no visit of x outputs 8, 11 or 13. K exists by (0.4).

**Lemma A.** V_N ≥ U_N^{1−o(1)}.

*Proof.* Let y = ⌊U/p⌋. Consider the primes q with K ≤ q ≤ y.

(i) If C_N(q) ≥ 2, the second visit of q outputs 4. By (0.6) there are at most V + 1 such q.

(ii) Let C_N(q) ≤ 1. Since pq ≤ U, 3 has delivered pq by N. Let t ≤ N be the position of this visit of pq. Since 3 delivered q before that, C_{t−1}(q) = 1. Let
t₁ ≤ t be the first visit of pq. There C(p) = 4 and C(pq) = 0, so its output is 7 + C_{t₁−1}(q) ∈ {7, 8}. It is not 8, so C_{t₁−1}(q) = 0. Hence t₁ < t, and the output is 7. By (0.6) there are at most C_N(7) + 1 such q.

So π(y) ≤ V + C_N(7) + K + 2. Lemma 1 with r = 1, v = 7 and P_N(7) = 3 gives π(min(C_N(7), U)) ≤ V + 7.
- If C_N(7) ≥ U, then π(U) ≤ V + 7, and (0.7) gives the claim.
- Otherwise C_N(7) ≤ V^{1+o(1)}. So π(⌊U/p⌋) ≤ V^{1+o(1)}, and since p is fixed, (0.7) gives the claim. ∎

**Lemma B.** Z_N ≥ U_N^{1−o(1)}.

*Proof.* Let M = min(U, V), so M ≥ U^{1−o(1)} by Lemma A. Let y = ⌊M/p⌋ and consider the primes q with K ≤ q ≤ y.

(i) If C_N(q) ≥ 3, the third visit of q outputs 5. There are at most Z + 1 such q.

(ii) Let C_N(q) ≤ 2. Since pq ≤ min(U, V), 3 and 4 have both delivered pq by N. Let t ≤ N be the later one of these two visits. Both delivered q
before pq, so C_{t−1}(q) = 2. Let k = C_{t−1}(pq); so k ≥ 1. The i-th visit of pq outputs 6 + C(q) + i, where C(q) is taken just before that visit.
- If k = 1, then t is the second visit, and the output is 6 + 2 + 2 = 10.
- If k ≥ 2, the second visit is before t. Its output 8 + C(q) is not 8, so C(q) ≥ 1 from then on. The third visit is at a position ≤ t, so C(q) ∈ {1, 2} there, and its output 9 + C(q)
  is 10 or 11. It is not 11, so it is 10.

In both cases pq outputs 10 at a visit ≤ N. By (0.6) there are at most C_N(10) + 1 such q. So π(y) ≤ Z + C_N(10) + K + 2. Lemma 1 with r = 2, v = 10 and
P_N(10) = 5 + Z gives π(min(C_N(10), M)) ≤ 2Z + 9. If C_N(10) ≥ M, then π(M) ≤ 2Z + 9. Otherwise C_N(10) ≤ Z^{1+o(1)}, and π(⌊M/p⌋) ≤ Z^{1+o(1)}. In both cases Z ≥ M^{1−o(1)}. ∎

**Lemma B′.** Assume H, and let p₀ ≥ 7 be a prime that occurs exactly five times. Then Z_N ≥ min(U_N, V_N)^{1−o(1)}.

*Proof.* Choose K for p₀ as above. Let M = min(U, V), y = ⌊M/p₀⌋ and K ≤ q ≤ y. Part (i) is as in Lemma B. In (ii), let C_N(q) ≤ 2, and define t as before. So C_{t−1}(q) = 2, and p₀q has at
least two visits ≤ t. The i-th visit of p₀q outputs 7 + C(q) + i. The first visit is before t. Its output 8 + C(q) is not 8, so C(q) ≥ 1 from then on. The second visit is at a position ≤ t, so C(q) ∈ {1, 2} there, and its output
9 + C(q) is not 11. So it is 10. The rest is as in Lemma B; Lemma A is not used. ∎

## 3. Three visits of a new product

Fix α with 0 < α ≤ 1. In §§3–4 we assume H and

**(F_α)** V_N ≥ U_N^{α−o(1)} and Z_N ≥ U_N^{α−o(1)}.

Let T be a large integer. For x > 0, *time x* is the first position n with U_n ≥ T^x. So U_n = ⌈T^x⌉. We use only finitely many
fixed x, and different x give different times when T is large. Since n ≥ U_n ≥ T^x, all times used tend to infinity with T. So by (F_α) and Lemma 2′, for every ε > 0 and all T ≥ T₀(ε), at each of the times used,

    U_n, V_n, Z_n ≥ T^{αx−ε},   and   C_n(v) ≤ T^{x+ε} for 3 ≤ v ≤ 13.                     (2)

Hence, if b < αx is fixed and T is large, then 3, 4 and 5 have delivered every integer in [5, T^b] by time x.

Let B > 13 be a constant such that B ≥ B₀ and no x ≥ B ever outputs 8, 11 or 13. For a position n let A(n) be the set of products pq of primes B ≤ p < q that have a visit
up to n. By (0.8′) the first visit of such a product outputs at most 3 + 5 + 5 = 13. So by (0.6) and (2), at time x

    |A(n)| ≤ 1 + Σ_{v=3}^{13} C_n(v) ≤ T^{x+2ε}.                                          (3)

**Lemma 7′.** Let x < x′, b < αx and c < αx′ be fixed, and let n < n′ be the times x and x′. For T large the following holds. Let B ≤ p < q be primes with q ≤ T^b, pq ≤ T^c
and pq ∉ A(n). Then p or q has a visit in (n, n′].

*Proof.* By time x, 3, 4 and 5 have delivered p and q. So C_n(p), C_n(q) ∈ {3, 4, 5}, by (0.8′). By time x′ they have delivered pq. So pq has at least three visits up to n′, and all its visits up to n′ are in (n, n′]. Let t₁ < t₂ < t₃ be the
first three. Suppose that neither p nor q has a visit in (n, n′]. Then C(p) and C(q) are constant there. Put σ = C_n(p) + C_n(q) ∈ {6, …, 10}. The outputs at t₁, t₂, t₃ are 3 + σ, 4 + σ, 5 + σ:

| σ | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|
| outputs | 9, 10, **11** | 10, **11**, 12 | **11**, 12, **13** | 12, **13**, 14 | **13**, 14, 15 |

One of them is 11 or 13, a contradiction. ∎

## 4. Sizes, intervals and sums

A **layout for α** consists of sizes 0 < b₁ < … < b_m, times x₁ < x₂ < … < x_{R+1}, and for each k = 1, …, R a pair (i, j) = (i_k, j_k) with i ≤ j, such that, with
s_k = b_i + b_j,

- **(L1)** b_m < α·x₁;
- **(L2)** x_k < s_k < α·x_{k+1} for k = 1, …, R;
- **(L3)** R > 2m.

**Proposition C.** If there is a layout for α, then H and (F_α) are not both true.

*Proof.* Assume both. Let δ > 0 be the smallest of the numbers αx₁ − b_m, s_k − x_k and αx_{k+1} − s_k, and let ε = δ/20. Let T be large; there are finitely many conditions on T.
Let n_k be time x_k and I_k = (n_k, n_{k+1}]. The intervals I₁, …, I_R are disjoint. Let 𝒫₁ be the set of primes in [B, T^{b₁}], and 𝒫_i the set of primes in (T^{b_{i−1}}, T^{b_i}] for i ≥ 2. By (0.7), |𝒫_i| ≥ T^{b_i−ε}.

For an interval I_k and i ∈ {i_k, j_k}, let 𝒩_i(k) be the set of p ∈ 𝒫_i that have **no** visit in I_k.

*Step 1.* Let (i, j) be the pair of I_k, and let p ∈ 𝒩_i(k) and q ∈ 𝒩_j(k) be different. The larger one is at most T^{b_j}, with b_j ≤ b_m < αx₁ ≤ αx_k, and pq ≤ T^{s_k}, with s_k < αx_{k+1}. So Lemma 7′ gives pq ∈ A(n_k).

*Step 2: each interval is charged to one size.* We show that at least one i ∈ {i_k, j_k} satisfies |𝒩_i(k)| < |𝒫_i|/3. We choose such an i and say that I_k is *charged to* i.
- *i < j.* Different pairs (p, q) give different products. So by (3), |𝒩_i(k)|·|𝒩_j(k)| ≤ T^{x_k+2ε}, while |𝒫_i|·|𝒫_j| ≥ T^{s_k−2ε}. The product of the two proportions |𝒩|/|𝒫| is at most T^{−δ+4ε} = T^{−4δ/5}. So one of
  them is at most T^{−2δ/5} < 1/3.
- *i = j.* Now |𝒩_i(k)|·(|𝒩_i(k)| − 1)/2 ≤ T^{x_k+2ε}, so |𝒩_i(k)| ≤ 3T^{x_k/2+ε}. Since |𝒫_i| ≥ T^{s_k/2−ε}, the proportion is at most 3T^{−δ/2+2ε} = 3T^{−2δ/5} < 1/3.

*Step 3.* There are R > 2m intervals and m sizes. So some size i is charged by three different intervals. The three sets 𝒩_i(k) together have fewer than |𝒫_i| elements. So some p ∈ 𝒫_i is in none of them, which means that p has a visit in each of these three intervals.

*Step 4.* By (L1), 3, 4 and 5 have delivered p by n₁, so C_{n₁}(p) ≥ 3. The three intervals are disjoint and come after n₁. So p has at least six visits. This contradicts (0.8′). ∎

**Table 1: a layout for α = 1.** m = 4, R = 10, so 10 > 4·2 = 8. Sizes b = (1, 1.1, 1.21, 1.331). All ten pairs are used.

| k | x_k | x_{k+1} | pair (i, j) | s_k = b_i + b_j | s_k − x_k | x_{k+1} − s_k | may be charged to |
|---|---|---|---|---|---|---|---|
| 1 | 1.5 | 2.05 | (1, 1) | 2 | 0.5 | 0.05 | 1 |
| 2 | 2.05 | 2.15 | (1, 2) | 2.1 | 0.05 | 0.05 | 1 or 2 |
| 3 | 2.15 | 2.205 | (2, 2) | 2.2 | 0.05 | 0.005 | 2 |
| 4 | 2.205 | 2.25 | (1, 3) | 2.21 | 0.005 | 0.04 | 1 or 3 |
| 5 | 2.25 | 2.32 | (2, 3) | 2.31 | 0.06 | 0.01 | 2 or 3 |
| 6 | 2.32 | 2.4 | (1, 4) | 2.331 | 0.011 | 0.069 | 1 or 4 |
| 7 | 2.4 | 2.425 | (3, 3) | 2.42 | 0.02 | 0.005 | 3 |
| 8 | 2.425 | 2.5 | (2, 4) | 2.431 | 0.006 | 0.069 | 2 or 4 |
| 9 | 2.5 | 2.6 | (3, 4) | 2.541 | 0.041 | 0.059 | 3 or 4 |
| 10 | 2.6 | 2.7 | (4, 4) | 2.662 | 0.062 | 0.038 | 4 |

(L1) holds because 1.331 < 1.5. Here δ = 0.005.

**Table 2: a layout for α = 0.9399.** m = 4, R = 9, so 9 > 8. Sizes b = (1, 1.18, 1.63, 1.87). The pair (1, 4) is not used.

| k | x_k | x_{k+1} | pair (i, j) | s_k = b_i + b_j | s_k − x_k | αx_{k+1} − s_k (rounded down) | may be charged to |
|---|---|---|---|---|---|---|---|
| 1 | 1.995 | 2.154 | (1, 1) | 2 | 0.005 | 0.0245 | 1 |
| 2 | 2.154 | 2.34 | (1, 2) | 2.18 | 0.026 | 0.0193 | 1 or 2 |
| 3 | 2.34 | 2.57 | (2, 2) | 2.36 | 0.02 | 0.0555 | 2 |
| 4 | 2.57 | 2.804 | (1, 3) | 2.63 | 0.06 | 0.0054 | 1 or 3 |
| 5 | 2.804 | 3.02 | (2, 3) | 2.81 | 0.006 | 0.0284 | 2 or 3 |
| 6 | 3.02 | 3.253 | (2, 4) | 3.05 | 0.03 | 0.0074 | 2 or 4 |
| 7 | 3.253 | 3.484 | (3, 3) | 3.26 | 0.007 | 0.0146 | 3 |
| 8 | 3.484 | 3.732 | (3, 4) | 3.5 | 0.016 | 0.0077 | 3 or 4 |
| 9 | 3.732 | 3.989 | (4, 4) | 3.74 | 0.008 | 0.0092 | 4 |

(L1) holds because αx₁ = 1.8751005 > 1.87. Here δ = 0.005.

The program `programs/check_note20.py` checks both tables with exact fractions.

*Remarks.*
- Why four sizes: at time x₁ a large prime already has three visits, and it has at most five. So it can have a visit in at most two of the intervals. With m sizes there are m(m+1)/2 pairs, and m(m+1)/2 > 2m needs m ≥ 4. By (L2) no pair can be used twice.
- Limit of this method: every layout, with any number of sizes and any choice of pairs, needs α > 2^{−1/9} ≈ 0.926. By (L2), s_{k+1} > x_{k+1} > s_k/α, so s_R/s₁ > α^{−(R−1)}. By (L1) and (L2), b_m < αx₁ < αs₁, so s_R ≤ 2b_m < 2αs₁. Hence α^R > 1/2, and R ≥ 2m + 1 ≥ 9.
  (If the pair (1, 1) is used, then also b_m < 2αb₁. Without it this can fail: for α = 0.99 and b = (1, 1.5, 1.8, 2.2) the other nine pairs give a layout. So the argument must use s₁ and not 2b₁.) This is a necessary condition only. We do not claim that there are layouts for all α above this value.
- Table 2 also gives a layout for α = 1, so Table 1 is not needed logically. We keep it because its numbers are simpler, and because Theorem H, Corollary 1 and Theorem H⁺ need only α = 1.

## 5. Theorem H and its consequences

**Theorem H.** Assume H. Then no prime occurs exactly four times.

*Proof.* If there is such a prime, Lemmas A and B give (F_1). This contradicts Proposition C with Table 1. ∎

**Corollary 1 (uses note 19).** Assume H. Then all but finitely many primes occur exactly five times.

*Proof.* By note 19, 7 is infinite. By (0.3) its j-th visit outputs j + 2, so it outputs every integer ≥ 5 exactly once. So a large prime has at least four visits, which come after visits of 3, 4, 5 and 7. By (0.8′) it has at most five, and by Theorem H not
exactly four. ∎

**Corollary 2.** Assume H. Then C_N(7) < U_N^{0.94} for infinitely many N. In particular C_N(7) ≥ U_N^{1−o(1)} is false.

*Proof.* Suppose that C_N(7) ≥ U_N^{0.94} for all large N. Lemma 1 with v = 7 and r = 1 gives π(min(C_N(7), U)) ≤ V + 7, so V ≥ U^{0.94−o(1)}. With r = 2 it gives π(min(C_N(7), U, V)) ≤ Z + 7, so Z ≥ U^{0.94−o(1)}. So (F_α) holds for α = 0.9399. This contradicts Proposition C with Table 2. The second statement alone needs only α = 1 and Table 1. ∎

**Theorem H⁺ and Theorem H⁺⁺ (use note 19).** Assume H. Then V_N < U_N^{0.94} for infinitely many N. In particular there is ε > 0 with V_N < U_N^{1−ε} for infinitely many N (Theorem H⁺).

*Proof.* By Corollary 1 some prime p₀ ≥ 7 occurs exactly five times. Suppose that V_N ≥ U_N^{0.94} for all large N. Lemma B′ gives Z ≥ min(U, V)^{1−o(1)} ≥ U^{0.94−o(1)}. So (F_α) holds for α = 0.9399, a contradiction to Table 2.
Theorem H⁺ alone needs only Table 1: if it fails, then V ≥ U^{1−o(1)}, so (F_1) holds. ∎

**Corollary 3 (uses note 19; added later on 2026-12-24).** Assume only that 8 is finite. Then all but finitely many primes occur exactly five times.

*Proof.* By note 19, 7 is infinite. So 3, 4, 5 and 7 deliver every large prime. By (0.8′), which uses only that 8 is finite, large primes have at most five visits. So every large prime has four or five visits. If 11 or 13 is infinite, it also outputs every large integer exactly once, so every large prime has a fifth visit. If 11 and 13
are both finite, then H holds, and by Theorem H no prime has exactly four visits. ∎

So Corollary 1 holds without the assumptions on 11 and 13. In other words: 8 occurs infinitely often, or all but finitely many primes occur exactly five times. Corollary 3 does not show which of the two is true.

## 6. An unconditional lower bound for the count of 4

**Lemma V½.** V_N ≥ U_N^{1/2−o(1)}. (No hypothesis.)

*Proof.* Suppose that for some η with 0 < η < 1/2 there are infinitely many N with V ≤ U^{1/2−η}. We consider such N, and N → ∞.

*(a)* Lemma 1 with r = 1 and v = 5 gives π(min(Z, U)) ≤ V + 7. If Z ≥ U, this gives V ≥ U^{1−o(1)}, which is false. So Z ≤ V^{1+o(1)}.

*(b)* By (0.6) at most V + 1 primes q ≥ 3 have C_N(q) ≥ 2.

*(c)* Put P₀ = V^{1+η/2} and P = V^{1+η}. Then P ≤ U^{(1/2−η)(1+η)} ≤ U^{1/2−η/2}. Let ℛ be the set of primes p in (P₀, P] with C_N(p) ≤ 1, and 𝒬 the set of primes q in (P, U/P] with C_N(q) ≤ 1. By (0.7) and (b), |ℛ| ≥ P^{1−o(1)} and |𝒬| ≥ (U/P)^{1−o(1)}, because V and P₀ are
smaller than P by a power of V, and V and P are smaller than U/P by a power of U.

*(d)* Let p ∈ ℛ and q ∈ 𝒬. Since p < q < pq ≤ U, 3 has delivered pq by N. So the first visit s of pq is at a position ≤ N. There C(p), C(q) ≤ 1, so the output is 3, 4 or 5.
- The output is 4 or 5 for at most V + Z + 1 products, by (0.6).
- If it is 3, then C_{s−1}(p) = 0. So s comes before the delivery of p by 3, which follows the (p − 2)-th visit of 3. Since a(s+1) = 3, position s + 1 is one of the first p − 2 ≤ P visits of 3. Different products have different s. So there are at most P such products.

A product determines p and q. So |ℛ|·|𝒬| ≤ V + Z + P + 1. The left side is at least U^{1−o(1)}, and the right side is at most U^{1/2−η/2+o(1)}. This is a contradiction. ∎

*Why the method stops at 1/2.* The bound (b) allows V + 1 primes q with two or more visits. For such q the first output of pq can be 6, and we have no bound for C_N(6) that is much smaller than U. If V is larger than U^{1/2}, the bound (b) does not even show that 𝒬 is nonempty.

## 7. Correspondence with notes 16, 17 and 19

(K1)–(K4) are the inputs of note 16 §0. The names in the third column are lemmas of the pull request, taken from the table in note 19 §6.

| Here | Note 19 | Pull request | Notes 16, 17 | What is different here |
|---|---|---|---|---|
| (0.1)–(0.3) | same numbers | `outcome`, `out_strict`, `prime_out`, `pair_out` | (K4) | – |
| (0.4) | (0.4) | `beyond_indices`, `after_last` | note 16 §1 | – |
| (0.5) | (0.5) | `list_hit`, `sources`, `lists_count`, `lists_all`, `earlier_in_list` | (K1) | – |
| (0.6), (0.7) | same numbers | `through`, `sum_next_le`; `pi_scale`, `reduce_count` | counting as in note 16 §4(b) | – |
| (0.8′) | (0.8) | `prime_cap` | note 17 §1 | 8 is finite instead of 7, so five visits instead of four |
| Lemma 1 | Lemma 1 | `common_gaps` | r = 0: (K3); r = 1, v = 5: (K2) | – |
| Lemma 2′ | Lemma 2 | `fixed_upper` | (K3) | v ≤ 13 instead of v ≤ 11 |
| Lemma A | Lemma 3, case s = 4 | `no_lag`, `fourth_fast` | (K1), (K4) | the forced output is 7 instead of 8 |
| Lemma B | Lemma 5 | `no_lag`, `three_fast` | (K1), (K4) | 7 is allowed, so the second and third visits are used; 11 is excluded |
| Lemma B′ | – | – | (K1), (K4) | new here; the same method for a prime with five visits |
| (2), (3) | §3 | `available_products`, `single_cost`, `prime_pool`, `clock_exact` | (K3), (K4) | the first output is at most 13 instead of 11 |
| Lemma 7′ | Lemma 7 | `fourth_between`, `prime_interval` | (K1), (K4) | σ from 6 to 10; uses 11 and 13; "a visit" instead of "the fourth visit" |
| Proposition C | Proposition 6 | `fresh_product`, `large_class`, `fresh_cross`, `eleven_unavoidable` | – | four sizes and nine or ten intervals instead of two sizes and three intervals |
| Corollaries 1 and 3, Theorems H⁺, H⁺⁺ | main theorem | `seven_recurs` | note 17 §1 (7 as an emitter) | – |
| Lemma V½ | §§0, 1 | – | (K2); pair counting as in note 16 §4(b) | pairs of primes with at most one visit |

The third column names the source of the method. The lemmas `no_lag`, `fourth_fast` and `three_fast` of the pull request assume that 7 is finite, so they do not apply under H; the proofs above replace them.

**Direct and indirect dependence on note 19.** Theorem H, Corollary 2 and Lemma V½ do not use Lemma 4 or §5 of note 19, directly or indirectly. Corollaries 1 and 3 and Theorems H⁺ and H⁺⁺ use the main theorem of note 19, and therefore depend
indirectly on its whole proof, including Lemma 4 and §5.

Not used at all: Theorems A and B and Corollary C of note 16, Theorem D of note 17, and note 18. Theorem D says that if 8 and 12 are
finite, then infinitely many primes occur exactly five times. Its hypothesis is different (12 instead of 11 and 13). Corollary 3 has a weaker hypothesis and a stronger conclusion than Theorem D, so it implies it. But Theorem D has a Lean proof, which does not depend on note 19; Corollary 3 has only a paper proof, which does.

## 8. What is not proved

"At least one of 8, 11 and 13 occurs infinitely often" is open. By the results above, if it is false, then
- all but finitely many primes occur exactly five times (Corollary 1; for this it is enough that 8 is finite, Corollary 3), and
- V_N ≥ U_N^{1/2−o(1)} always, but V_N < U_N^{0.94} for infinitely many N.

At the positions N of the second item 7 is slow too, with a slightly larger exponent: C_N(7) < U_N^{0.95} if N is large. Indeed π(min(C_N(7), U)) ≤ V + 7 by Lemma 1. So C_N(7) ≥ U is impossible for large such N, and C_N(7) ≤ V^{1+o(1)}.
Our arguments do not exclude this situation.

So, given note 19, it would be enough to prove V_N ≥ U_N^{0.94} for all large N under H. The proof of Lemma A does not give this for a prime p₀ with five visits: while C(q) ≤ 1, the first output of p₀q is 8 + C(q), so it is forced to be 9.
We have no bound for the count of 9 that is much smaller than U, so nothing follows about V.

## 9. Attempts that fail

We record why three natural attempts do not lead to a contradiction. Nothing in this section is used in §§1–6. One AI referee found the following correct: the observation in §9.2 (`reviews/ANS-556`), the restrictions in Case E4, and Proposition E5 and Lemma S in §9.3 (`reviews/ANS-561`).
The other arguments of this section, in particular §9.1, have not been refereed. The list of sequences in §9.3 is a computation.

### 9.1. Forcing primes through 6

Assume H, and let N be a large position with V_N < U_N^{0.94}.

**Slow values.** For every fixed v ≥ 4 that is not divisible by 3, C_N(v) ≤ V_N^{1+o(1)}. This follows from Lemma 1 with r = 1, by induction on v: the proper divisors of v that are ≥ 3 are again ≥ 4 and not divisible by 3, and C_N(v) ≥ U_N would give U_N ≤ V_N^{1+o(1)}. So only multiples of 3 can have
larger counts.

**The chain 3 → 2q → 6 → y.** The i-th visit of 2q outputs 4 + C(q) + i. For all primes q ≤ U_N/2 except at most V_N^{1+o(1)}, the delivery of 2q by 3 is the first visit of 2q, and it outputs 6. *Proof.* Omit the at most V + 1 primes q with C_N(q) ≥ 2, and finitely many small q. Then C(q) = 1 at the
delivery. If the delivery is the second visit, it outputs 7. It cannot be the third visit, which would output 8. If there are at least three visits before it, the third visit outputs 7 + C(q) ∈ {7, 8}, hence 7. So every further exception produces a 7, and C_N(7) ≤ V_N^{1+o(1)}. ∎

Let s be the position of this visit of 2q. Then U_s = 2q − 2, a(s+1) = 6, and

    a(s+2) = y(q) := 3 + 2 + (2q − 2) + C_s(6) = 2q + 3 + C_s(6).

3 has not yet delivered y(q). So if y(q) is prime, the later delivery of y(q) by 3 is at least its second visit, and the second visit of a prime outputs 4. By (0.6), at most V_N + 1 primes ≤ U_N are of the form y(q) in this way. If one could show that more than V_N + 1 of the numbers y(q) ≤ U_N are primes, this would be a
contradiction.

**Why this fails.** The number C_s(6) also counts the 6's that come from other sources, and we do not control these. The conditions above can be met by a pattern in which every output of 6 is a multiple of 3, hence never a prime. The program contains such a pattern for the 1034 primes 10007 ≤ q ≤ 20011: one visit of 6 for each q at
U = 2q − 2, and 1140 further visits of 6 at suitable intermediate values of U. This is a pattern for the counts of 3 and 6 only. It is not a sequence that satisfies the recurrence, and it does not show that H is consistent with a small V. It shows only that the conditions listed in §9.1 do not give a contradiction by themselves.

### 9.2. Where the fifth visit comes from

Assume H, and use note 19. An *emitter* is an infinite value ≥ 3 that has no infinite proper divisor ≥ 3. From some position on, the output of an emitter d is C(d) plus a constant, so d delivers every large integer exactly once. 3, 4, 5 and 7 are emitters. Every infinite value ≥ 3 is a multiple of an emitter.
A large prime has exactly five visits (Corollary 1), so there are at most five emitters. There are two cases.
- **Case E5:** there is a fifth emitter e. Then all visits of large primes are deliveries by the five emitters. See §9.3.
- **Case E4:** 3, 4, 5 and 7 are the only emitters. Then every large prime q has exactly one visit that is not a delivery by an emitter. We call it the *extra visit* of q.

*Observation.* Let d ≥ 2 divide x, and let s < t be visits of d and x. Then a(t+1) > a(s+1). Indeed s ≥ 2, so a(t+1) = Σ_{c|x} C_{t−1}(c) ≥ Σ_{c|d} C_{t−1}(c) ≥ Σ_{c|d} C_{s−1}(c) + 1 = a(s+1) + 1, because the visit s of d is counted in C_{t−1}(d) but not in C_{s−1}(d). For d = 1 this is false: take s = 1 and t = 2, where a(2) = 2 and a(3) = 1.

In Case E4 this restricts the value x whose visit outputs the extra q.
- If x is a multiple of d ∈ {3, 4, 5, 7}, then the extra visit comes before the delivery of q by d.
- A large prime q ≤ U_N whose extra visit is at a position ≤ N has also been delivered by 3, so C_N(q) ≥ 2. By (0.6) there are at most V_N + 1 such primes. If V_N < U_N^{0.94}, then for most primes q ≤ U_N the extra visit comes after N, and by the previous item x is not a multiple of 3.
- If x is not a multiple of 3, 4, 5 or 7, then x is finite, and x = m or x = 2m, where all prime factors of m are at least 11.

*Why this fails.* Theorem H⁺⁺ gives infinitely many N with small V_N, but it does not say that V stays small after N. If V_t passes U_N at a later position t, multiples of 4 can output these primes q. Even if V were small at all large positions, values x with many divisors, none of them a multiple of 3, would remain as possible sources. We have no upper bound for the number of
their visits in terms of V: the induction used for the slow values in §9.1 is for a fixed v, and its loss is not uniform in v.

### 9.3. A fifth emitter

Assume H and Case E5. The fifth emitter e is not a multiple of 3, 4, 5 or 7, and it is not 8, 11 or 13. So e ≥ 17.

**Proposition E5.** Let α > 1/2 and 0 < β < α/2. Then it is not true that V_N, Z_N ≥ U_N^α and C_N(7), C_N(e) ≤ U_N^β for all large N.

*Proof.* Suppose it is true. By Lemma 2′ we have α ≤ 1. Let η > 0 be small, and put x = 1, b = α − η, x′ = 2b/α + η and a = βx′ + η. For small η we have 1/2 < b and a < b, because 2β < α. Let n and n′ be the times x and x′ of §3, and let 𝒫 be the set of primes in (T^a, T^b], with T large.
By time x, 3, 4 and 5 have delivered every p ∈ 𝒫. By time x′, 7 and e have delivered none of them, because their counts are at most about T^{βx′}. So C(p) = 3 throughout (n, n′]. Let p < q be in 𝒫 with pq ∉ A(n). Since pq ≤ T^{2b} and 2b < αx′, 3, 4 and 5 have delivered pq by time x′. So the first three visits of pq are in (n, n′], and by (0.3) their
outputs are 9, 10 and 11. But 11 is excluded. So pq ∈ A(n) for all pairs in 𝒫. There are T^{2b−o(1)} pairs, and |A(n)| ≤ T^{1+o(1)} by (3), whose proof needs only H and Lemma 2′. Since 2b > 1, this is a contradiction. ∎

*What is missing.* For V we have only the exponent 1/2 − o(1) of Lemma V½, and the proposition needs more than 1/2, for V and for Z. We also have no proof that 7 and e are as slow as U^β with β near 1/4.

**An attempt to show that 7 or e is slow.** One step works.

**Lemma S.** In Case E5 there is a constant c₀ such that π(F_N(x)) ≤ P_N(x) + c₀ for all N and all x ≥ 3 that are not emitters.

*Proof.* Let B be such that all visits of primes ≥ B are deliveries by emitters. Then x never outputs a prime ≥ B. By (0.2) and (0.1), the visits of x at positions ≤ N − 1 have at least C_N(x) − 1 different outputs in [1, F_N(x)], and none of them is a prime ≥ B. So C_N(x) − 1 ≤ F_N(x) − π(F_N(x)) + B, and F_N(x) = P_N(x) + C_N(x). ∎

So, for example, C_N(14) is at most C_N(7) times about a logarithm. This suggests the following plan. Let p be a prime with all its five visits completed, and let q be a much larger prime. Every visit of pq makes an output. If, for every such pair, some output before the last visit of q were divisible by the slowest emitter and by no other emitter, then Lemma S would bound the number of pairs, and the slowest emitter would be
very slow.

*Where it stops.* While C(p) = 5, the j-th visit of pq outputs 7 + c_j + j, where c_j is the value of C(q) just before it. The numbers c_j do not decrease and are at most 5. Outputs that are finite values do not occur for large q, so every output is a multiple of an emitter and is not 8, 11 or 13. An emitter delivers q before pq, so c_j ≥ i at the i-th delivery of pq.
We enumerated the *minimal prefixes*: the sequences (c_j) that satisfy these conditions and admit indices j₁ < … < j₅ with c_{j_i} ≥ i, while no proper prefix admits such indices. For e ≥ 22 there are six, and the largest output in them is 20:

| c_j | outputs |
|---|---|
| 1, 1, 2, 3, 3, 3, 4, 5 | 9, 10, 12, 14, 15, 16, 18, 20 |
| 1, 1, 2, 3, 4, 5 | 9, 10, 12, 14, 16, 18 |
| **1, 1, 2, 4, 4, 5** | **9, 10, 12, 15, 16, 18** |
| 1, 1, 4, 4, 4, 5 | 9, 10, 14, 15, 16, 18 |
| 1, 3, 4, 4, 4, 5 | 9, 12, 14, 15, 16, 18 |
| 2, 3, 4, 4, 4, 5 | 10, 12, 14, 15, 16, 18 |

These are not all histories up to the actual fifth delivery. A visit that could be a delivery by the count need not be one, so a history can continue after its minimal prefix. For example, (1, 1, 2, 3, 3, 3, 4, 5, 5) with outputs 9, 10, 12, 14, 15, 16, 18, 20, 21 also satisfies the conditions, with the deliveries at the indices 1, 3, 4, 7, 9 (example of the referee).
The number of histories that end at a chosen fifth delivery is 8 for e = 22 and 7 for each e with 23 ≤ e < 200 (computation; the referee found the same numbers). This does not matter for the plan. A minimal prefix ends with c_j = 5, so everything after it comes after the last visit of q, and the plan needs an output before that visit.

- The third minimal prefix has no output divisible by 7. All its outputs are multiples of 3, 4 or 5. It is also possible for e = 17 and e = 19. So the plan does not work for 7.
- For e ≥ 22 no output in these minimal prefixes is a multiple of e, so the plan does not work for e either.

These are necessary local conditions only. We do not claim that these prefixes occur in the actual sequence, and we have no example with actual positions, because we do not know whether H holds. The list shows only that this plan needs a further idea, at least to exclude the third prefix.

### 9.4. Numerical values

These values are not used in any proof. The referee reproduced the first two rows with a separate program; the last two rows come only from `programs/check_note20.py`. Counts in the first N terms:

| N | 3 | 4 | 5 | 6 | 7 | 8 | 11 | 13 |
|---|---|---|---|---|---|---|---|---|
| 10³ | 33 | 27 | 26 | 25 | 25 | 23 | 21 | 15 |
| 10⁴ | 147 | 123 | 111 | 111 | 104 | 94 | 89 | 73 |
| 10⁵ | 669 | 548 | 498 | 484 | 469 | 449 | 408 | 374 |
| 10⁶ | 3455 | 2805 | 2546 | 2419 | 2327 | 2217 | 1999 | 1863 |

In this range 8, 11 and 13 keep occurring. This proves nothing about their number in the whole sequence.

## 10. Where an error would matter most

1. Proposition C, Steps 2 and 3: the charging depends on T, but for each large T it is defined for all R intervals at the same time. For a pair with i = j there is no choice.
2. Lemma 7′: the interval begins when both primes already have three visits, which needs b < αx. So visits in (n, n′] are fourth or fifth visits.
3. Lemma A: the visit with output 7 is strictly before the delivery by 3. Lemmas B and B′: the visit with output 10 is at a position ≤ N, where C_N(q) ≤ 2 applies.
4. Where the three values are used. 8: (0.8′) and Lemmas A, B, B′. 11: Lemmas B, B′ and 7′. 13: only Lemma 7′.
5. Remarks in §4: the limit of the method is proved with the smallest sum s₁, whether or not the pair (1, 1) is used.
6. Lemma V½ (d): an output 3 at the first visit of pq must come before the delivery of the *smaller* prime p by 3.
7. Which statements use note 19's main result: only Corollaries 1 and 3 and Theorems H⁺ and H⁺⁺ (and §§9.2 and 9.3, except the observation).
