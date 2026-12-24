# 21. If 8 occurs only finitely often in A384336, then 4 is slow at almost every scale

This note proves a conditional statement about OEIS A384336. It does **not** prove that 8 occurs infinitely often. That is open; §6 says what is left.

**Hypothesis:** 8 occurs only finitely often. (Weaker than hypothesis H of note 20, which also assumes that 11 and 13 are finite.)

| | Statement | Assumes | Status (2026-12-24) |
|---|---|---|---|
| **Theorem S** | In every limit of §1, D(s) = {3} at every good point s. In particular 4 is slow at almost every s. | 8 is finite | hand proof, 1 AI referee (`reviews/ANS-584`: proved after one repair in §2, made here) |
| **Corollary S1** | There is ε > 0 with V_N < U_N^{1−ε} for infinitely many N. The same holds for C_N(v), for every fixed v ≥ 4 that is not a multiple of 3. | 8 is finite | the same |
| **Corollary S2** | If V_N ≥ U_N^{1−o(1)}, then 8 occurs infinitely often. | nothing | the same |
| **Remark S3** | The same argument proves again that 8 occurs infinitely often in A124056. | nothing | hand proof, 1 AI referee (`reviews/ANS-584`: proved; it asked for a clearer wording, made here) |

U_N, V_N, Z_N are the numbers of 3's, 4's and 5's among the first N terms, and C_N(v) is the number of v's.

Corollary S1 is Theorem H⁺ of note 20, and the statement about 7 is Corollary 2(a) of note 20, both without the assumption that 11 and 13 are finite. It does not give the explicit exponent 0.94 of Theorem H⁺⁺ and Corollary 2(b) of note 20.

There is no Lean proof of these statements. They use the main result of note 19 (7 occurs infinitely often), which has a refereed paper proof and a Lean proof from the pull request named below (`records/pr281431-build/README.md`). It is used only in Lemma K.

**What the referee saw.** OpenAI Codex read this text (`reviews/ANS-584-eight-finite-four-slow.md`). It found one gap, which it repaired: the first version of §2 asked that the windows W_i lie in (0, t), which is impossible for a single prime (k = 1), the case that Lemma K uses. The condition is now asked only for k = 2. With this repair it found Theorem S and Corollaries S1 and S2 proved.
It also found that Remark S3 did not say clearly that the recurrence of A124056 is different; the remark is rewritten. The repair of §2 and the new wording of Remark S3 follow the report; no independent reader has seen them in this form. The words "with an ε that may depend on v" in Corollary S1, the status texts and the references were also changed after the report; the rest of the proof was not.
The pull request named below gives the same family of models for its own proof, so the referee may not be independent of the source of the method.

**Whose argument this is.** The method is that of [`notes/11_nine.md`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/11_nine.md) of the repository factor-counting-sequence, which proves that 9 occurs infinitely often in A124056. There, limit functions, fast values and random products (Claude, an AI system made by Anthropic) are added to the argument of **@Valdemar1703**, the author of the pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431): the comparison of time intervals and sizes of primes, and the forced consecutive outputs of a product of primes. Claude transferred the method to A384336 and found Lemmas F, P and K and the case list of §4. Any error is ours. No human has checked this text.

## 0. Facts used

a(1) = 1, a(2) = 2, and a(t+1) = #{s < t : a(s) | a(t)} for t ≥ 2. We use the notation of note 20 §0: visits, outputs, P_N(x), F_N(x), finite and infinite values, the facts (0.1)–(0.7), and Lemma 1 (inversion). The letters p, q denote primes.

- By (0.3), the j-th visit of a prime p ≥ 3 outputs j + 2, and a visit t of pq with 3 ≤ p < q outputs 3 + C_{t−1}(p) + C_{t−1}(q) + C_{t−1}(pq).
- **(0.8′)** The sixth visit of a prime outputs 8. So, as 8 is finite, there is B₀ such that every prime p ≥ B₀ has at most five visits in total.
- **Lemma 2′ for every fixed v.** For every fixed v ≥ 3, C_N(v) ≤ U_N^{1+o(1)}. The proof of note 20 (induction on v, using Lemma 1 with r = 0 and (0.7)) does not use v ≤ 13.
- **Emitters.** An *emitter* is an infinite value d ≥ 3 that has no infinite proper divisor ≥ 3. By (0.1), from some position on the output of a visit of d is C(d) plus a constant, where C(d) is the count before the visit. So the outputs of d increase by 1 from visit to visit, and d outputs every large integer exactly once. 3, 4 and 5 are emitters (they are infinite: note 13), 7 is an emitter (note 19), and every infinite prime is an emitter. If an emitter d has C_N(d) ≥ y + K_d, for a constant K_d, then d has output every integer in [K_d, y] at a position ≤ N. We say that d *has delivered* these integers by N. Different values output a given integer at different positions.

## 1. Limit functions and fast values

This section is §2 of `notes/11_nine.md`, with 100 in place of 400 and without the facts there about 4 and 5.

For T > 1 and x ∈ (0, 4], *time x* is the first position n with U_n ≥ T^x; so U_n = ⌈T^x⌉. For 3 ≤ v ≤ 100 let φ_v^T(x) = log max(1, C_n(v)) / log T at n = time x. These functions are nondecreasing in x. By Helly's selection theorem every sequence T → ∞ has a subsequence along which φ_v^T(x) → φ_v(x) for every v ≤ 100 and all x outside a countable set, with φ_v nondecreasing. Such a subsequence with its functions φ_v is a *limit*. We fix a limit; all T below are in it. φ_3(x) = x, and φ_v(x) ≤ x by Lemma 2′.

At a point t, v is *fast* if φ_v(t) = t and *slow* if φ_v(t) < t. Let **D(t)** be the set of fast v ≤ 100 that have no fast proper divisor ≥ 3, and r(t) = |D(t)|. Every fast v ≤ 100 is a multiple of an element of D(t). A fast v is infinite. In particular, a fast prime is an emitter, and a fast emitter is in D(t), because its proper divisors ≥ 3 are finite, hence slow.

Call t ∈ (0, 4) *good* if φ_v^T(t) → φ_v(t) for all v ≤ 100, all φ_v are continuous at t, and t is a density point of {u : D(u) = D(t)}. Almost every t is good. For a good t there is c > 0 such that for every κ ∈ (0, 1) and all sufficiently small ρ > 0, on [t − ρ, t + ρ]:

    φ_v(u) ≤ t − c for all v ≤ 100 that are slow at t,    φ_v(u) ≥ u − κρ for all v ∈ D(t).                          (1)

The proof is that of (1) in `notes/11_nine.md` §2: the first part by continuity at t, the second because [u − κρ, u] meets {u₀ : D(u₀) = D(t)}, where φ_v(u₀) = u₀ for v ∈ D(t).

## 2. Random products

This section is §3 of `notes/11_nine.md` for products of one or two primes. We write the proof out, because some details differ.

Let t be good, k ∈ {1, 2}, and b₁, …, b_k > 0 different numbers with sum t. For small ρ choose independent random primes p₁, …, p_k: p_i has log p_i / log T in W_i = (b_i − ρ/6, b_i + ρ/6), and is chosen with probability proportional to 1/p. We take ρ so small that the windows are disjoint and contain only positive numbers, and, if k = 2, that they lie in (0, t). (For k = 1 the only window is (t − ρ/6, t + ρ/6), around t itself.) By Mertens' theorem,
- the probability that log p_i / log T is in a given subinterval of W_i of length ℓ is at most 6ℓ/ρ + o(1);
- a given product P = p₁⋯p_k has probability at most K/P, where K does not depend on T.

Let P = T^S; so |S − t| < ρ/2. Let η = 4κρ. Take a grid of points x_j with spacing η at which all φ_v^T converge. If x_j ≤ S < x_{j+1}, let J = J(P) be the set of positions n with time x_{j−1} < n ≤ time x_{j+2}. For small κ, the positions in J are between time t − ρ and time t + ρ.

**Lemma 7.** Except for an event of probability O(κ) + o(1) as T → ∞, where O(κ) does not depend on ρ:
- (a) P has no visit up to time x_{j−1};
- (b) every v ∈ D(t) outputs P at a position in J, so P has at least r(t) visits in J;
- (c) if k = 2, no prime factor of P has a visit in J;
- (d) every output ≤ 100 of a visit of P in J is a multiple of an element of D(t), and it is not 8.

*Proof.* (a) The first output of P is 3 if k = 1, and at most 3 + 5 + 5 = 13 if k = 2. By (0.6) and Lemma 2′, at most T^{x_{j−1}+o(1)} values P have a visit up to time x_{j−1}. Each P in question has probability at most K·T^{−x_j}. The sum is T^{−η+o(1)}, and there are finitely many j.

(b) Let v ∈ D(t) and N = time x_{j+2}. By (1), C_N(v) ≥ T^{x_{j+2}−2κρ+o(1)} = T^{x_{j+1}+2κρ+o(1)}, which exceeds P by a power of T. From one visit of v to the next the output grows by 1 plus the number of visits of proper divisors of v in between. So all integers up to C_N(v) − 1, except at most P_N(v) + O(1), are outputs of v at positions ≤ N. The proper divisors ≥ 3 of v are slow, so by (1) P_N(v) ≤ T^{t−c+o(1)}. Since P ≥ T^{t−ρ}, the probability that P is an exception is at most T^{ρ−c+o(1)} → 0 for ρ < c. By (a) the position is in J. Different v give different positions.

(c) Let k = 2 and fix one prime factor p_i. It has at most five visits. So there are at most 15 values of j for which J contains a visit of p_i, and S must lie in one of these cells of length η. The other prime is still random, so this has probability at most 15·6η/ρ + o(1) = 360κ + o(1).

(d) If v ≤ 100 is slow at t, at most C_N(v) + 1 ≤ T^{t−c+o(1)} values P output v at a position ≤ N = time x_{j+2}. As in (b) this has probability o(1). So the output is fast, hence a multiple of an element of D(t). By (0.4), large values do not output 8. ∎

*Consequence for pairs.* Let k = 2, P = pq, and suppose (a)–(d) hold. By (a) and (c), during J the counts of p and q are constant and the count of pq starts at 0. So by (0.3) the first r(t) visits of pq in J have the consecutive outputs

    y, y + 1, …, y + r(t) − 1,   y = 3 + σ,   σ = C_n(p) + C_n(q),   n = time x_{j−1}.                                (2)

Here σ ≤ 10 by (0.8′), so y + r(t) − 1 ≤ 100 once we know r(t) ≤ 5 (Lemma K). Then all these numbers are multiples of elements of D(t), and none is 8.

## 3. Three lemmas

Let s be a good point of the fixed limit.

**Lemma F (the three cases).**
- (i) If 4 is slow at s, then D(s) = {3}.
- (ii) If 4 is fast and 5 is slow at s, then D(s) = {3, 4}.
- (iii) If 4 and 5 are fast at s, then 3, 4, 5 ∈ D(s), and the other elements of D(s) are not multiples of 3, 4 or 5.

*Proof.* (i) Suppose v ∈ D(s) with v ≠ 3. Then v ≥ 4, and v ≠ 4 since 4 is slow. Let N = time s. As s is good, C_N(v) ≥ T^{s−o(1)}, U_N ≥ T^s, C_N(4) ≤ T^{φ₄(s)+o(1)}, and P_N(v) ≤ 5 + T^{s−c+o(1)}, because the proper divisors ≥ 3 of v are slow. Lemma 1 with r = 1 and y = min(C_N(v), U_N) gives π(y) ≤ C_N(4) + P_N(v) + 4. The left side is T^{s−o(1)} by (0.7), and the right side is at most T^{max(φ₄(s), s−c)+o(1)}. This is false for large T.
(ii) 3 and 4 are in D(s): their proper divisors are 1 and 2. Suppose v ∈ D(s) with v ∉ {3, 4}; so v ≥ 5 and v ≠ 5. Lemma 1 with r = 2 and y = min(C_N(v), U_N, V_N) gives π(y) ≤ C_N(5) + P_N(v) + 4, which is false in the same way.
(iii) 5 is fast and has no proper divisor ≥ 3. An element of D(s) other than 3, 4, 5 has no fast proper divisor ≥ 3, so it is not a proper multiple of 3, 4 or 5. ∎

**Lemma P (lower bound for σ).** Let b ∈ (0, s), let d ∈ D(s) be an emitter, and let κ and ρ be small. For large T, d has delivered every prime p ≤ T^{b+ρ/6} before J, that is, at a position ≤ time x_{j−1}. In particular, for the pairs of (2) at s, σ ≥ 2k(s), where k(s) is the number of emitters in D(s).

*Proof.* Let z be a grid point in [s − ρ, s − 3ρ/4]. Since x_{j−1} > S − 2η > s − ρ/2 − 8κρ, we have z < x_{j−1} if κ < 1/32. By (1), φ_d(z) ≥ z − κρ, so at n = time z, C_n(d) ≥ T^{z−κρ−o(1)} ≥ T^{s−2ρ−o(1)}. For ρ < (s − b)/3 this exceeds T^{b+ρ/6} + K_d when T is large. So d has delivered p at a position ≤ time z. Different emitters deliver at different positions. In (2) both primes are at most T^{b+ρ/6} with b = b₂ = max(b₁, b₂) < s, so each has at least k(s) visits up to time x_{j−1}. ∎

**Lemma K (at most five).** r(s) ≤ 5. If 7 is slow at s, then r(s) ≤ 4.

*Proof.* Apply Lemma 7 at s with k = 1. With positive probability there is a prime p ≥ B₀ with at least r(s) visits in J. By (0.8′), r(s) ≤ 5. Suppose 7 is slow at s. By (1), φ₇(u) ≤ s − c for u near s. So at time x_{j+2} ≤ s + ρ, C(7) ≤ T^{s−c+o(1)}, which is smaller than p by a power of T for ρ < c/2. So 7 has not output p by the end of J. By note 19, 7 is infinite, so it is an emitter and outputs p later. Hence p has at least r(s) + 1 visits, and r(s) ≤ 4. ∎

## 4. Proof of Theorem S

**Theorem S.** Assume that 8 is finite. In every limit, D(s) = {3} at every good point s. In particular, 4, and every v ≤ 100 with v ≥ 4 that is not a multiple of 3, is slow at almost every s.

*Proof.* Let s be good with D(s) ≠ {3}. By Lemma F, 4 is fast at s. Choose b₁ ∈ (0, s/2), b₂ = s − b₁, and apply Lemma 7 at s with k = 2. For small κ, then small ρ, then large T, (a)–(d) hold with positive probability. So there is a pair pq with (2) at s. Then:
- the r = r(s) numbers y, …, y + r − 1 are consecutive, each is a multiple of an element of D(s), and none is 8;
- y = 3 + σ with 2k(s) ≤ σ ≤ 10 (Lemma P and (0.8′));
- r ≤ 5, and r ≤ 4 if 7 ∉ D(s) (Lemma K; 7 is fast if and only if 7 ∈ D(s), as 7 has no proper divisor ≥ 3).

3, 4 and 5 are emitters, and so is every prime element of D(s).

- **D(s) = {3, 4}** (Lemma F (ii)). k = 2, so σ ≥ 4 and 7 ≤ y ≤ 13. The multiples of 3 or 4 in [7, 14] other than 8 are 9 and 12. No two of them are consecutive.
- **D(s) = {3, 4, 5}.** k ≥ 3, so 9 ≤ y ≤ 13 and the three numbers lie in [9, 15]. In this range, 11, 13 and 14 are not multiples of 3, 4 or 5. Every three consecutive numbers starting in [9, 13] contain one of them.
- **D(s) = {3, 4, 5, g}.** Here g is not a multiple of 3, 4 or 5. k ≥ 3, so 9 ≤ y ≤ 13 and the four numbers lie in [9, 16]. Each of 11, 13 and 14 needs g as a divisor, and no g ≥ 2 divides two of them. Four consecutive numbers starting at 10, 11, 12 or 13 contain two of 11, 13, 14. So y = 9, the numbers are 9, 10, 11, 12, and g = 11. But then 11 is a fast prime, so k = 4, σ ≥ 8 and y ≥ 11, a contradiction.
- **D(s) = {3, 4, 5, g, h}.** By Lemma K, 7 ∈ D(s); say g = 7. So k ≥ 4, 11 ≤ y ≤ 13, and the five numbers lie in [11, 17]. Of these, 11, 13 and 17 are not multiples of 3, 4, 5 or 7, so each of them needs h. The run starting at 11 contains 11 and 13; the run starting at 13 contains 13 and 17. So y = 12 and h = 13. But then 13 is a fast prime, so k = 5, σ ≥ 10 and y = 13, a contradiction.
- By Lemma K there are no other cases.

So D(s) = {3}. Then every fast v ≤ 100 is a multiple of 3; in particular 4 is slow. Almost every s is good. ∎

The program `programs/check_note21.py` (§7) repeats this case list by enumeration.

## 5. Consequences

**Corollary S1.** Assume that 8 is finite. Then there is ε > 0 such that V_N < U_N^{1−ε} for infinitely many N. The same holds with C_N(v) in place of V_N, for every fixed v ≥ 4 that is not a multiple of 3 (with an ε that may depend on v).

*Proof.* Take any limit (one exists by Helly's theorem) and a good point s; enlarge the bound 100 in §1 if v > 100. By Theorem S, φ_v(s) < s. Put ε = (s − φ_v(s))/(2s). As s is good, at n = time s we have C_n(v) ≤ T^{φ_v(s)+o(1)} < (T^s)^{1−ε} ≤ U_n^{1−ε} for large T. Since n ≥ U_n ≥ T^s, these positions n tend to infinity. ∎

**Corollary S2.** If V_N ≥ U_N^{1−o(1)}, then 8 occurs infinitely often. More generally, the same holds if C_N(v) ≥ U_N^{1−o(1)} for one fixed v ≥ 4 that is not a multiple of 3.

*Proof.* This is Corollary S1 read backwards. ∎

So the question "is 8 infinite in A384336?" is reduced to a lower bound for the count of 4. Unconditionally we know only V_N ≥ U_N^{1/2−o(1)} (Lemma V½ of note 20).

**Remark S3 (A124056).** In A124056, Lemma 3 of [`notes/09_seven_eight.md`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) gives V_N ≥ U_N^{1−o(1)} without any hypothesis, and Theorem 1 there gives that 7 is infinite. The recurrence of A124056 is not (0.1): there the current term is counted, so a(t+1) = 1 + Σ_{d|a(t)} C_{t−1}(d), and the numbers of 1's and 2's are different. But everything that the proof of Theorem S uses holds in A124056:
- the outputs of primes and of products of two odd primes are the same, so (0.8′) holds;
- for every fixed v ≥ 3, also for composite and even v, the outputs strictly increase, they are at most F_N(v) for visits before N, and from one visit to the next they grow by 1 plus the number of visits of proper divisors in between. This is what Lemma 1, Lemma 2′, Lemma 7 (b) and the statements about emitters need. Only bounded constants change: for example, the j-th visit of 4 outputs j + 3 and not j + 4;
- 3, 4, 5 and 7 are infinite.

(See `notes/09_seven_eight.md` §§1–2, and `notes/11_nine.md` §§2–3 for the limits and Lemma 7.) So if 8 were finite in A124056, 4 would be fast at every point and slow at almost every point. This is a second proof of Theorem 2 of `notes/09_seven_eight.md`. It does not use Proposition C of note 20 or §§4–5 of `notes/09_seven_eight.md`.

## 6. What is not proved

"8 occurs infinitely often in A384336" is open. By Theorem S, if it is false, then in every limit D(s) = {3} almost everywhere: every fixed value that is not a multiple of 3 is slow, at almost every scale.

At such a point s, Lemma 7 says only that the first visit of a random pair outputs a multiple of 3, that is, σ ∈ {3, 6, 9}. This single condition can be met. For example, let 11 or some other prime e ≥ 11 be a fifth emitter, and suppose that at the relevant time a prime of size T^b has count 5 if b < as, count 2 if as < b < s/2, and count 1 if b > s/2, for some a < 1/2. (These are the counts if φ₄(s) = s/2 and φ₅(s) = φ₇(s) = φ_e(s) = as.) Then σ = 6 if b₁ < as and σ = 3 otherwise. This checks one condition only; it is not a model of the sequence, and we do not claim that the sequence behaves like this.

The proof of Lemma 3 of `notes/09_seven_eight.md` does not transfer to A384336: there the first visit of 2q outputs 4 or 5, but in A384336 it outputs 5 or 6, and 6 is a multiple of 3, so it may be fast. This is the same obstacle as in note 20 §6 ("why the method stops at 1/2").

## 7. Computation (not used in the proof)

`python3 programs/check_note21.py` (well under a second) enumerates the sets D allowed by Lemmas F and K, with further elements up to 100, and for each the values of σ with 2k ≤ σ ≤ 10 for which the r numbers 3 + σ, …, 2 + σ + r are all multiples of elements of D and different from 8. A prime element is counted as an emitter; a composite element is not, which only enlarges the range of σ. It prints only D = {3}, with σ ∈ {3, 6, 9}. The referee got the same result with a separate program.

## 8. Where an error would matter most

1. Lemma 7 (b) for a composite v ∈ D(s): the integers skipped by v are bounded by the counts of its slow proper divisors.
2. Lemma P uses only emitters, which skip no large integer. Composite elements of D(s), such as 14 when 7 is slow, are not used for the lower bound of σ.
3. Lemma F uses Lemma 1 with r = 1 and r = 2 at a single good point, where the counts converge.
4. In §4, a fast prime is infinite and so an emitter. This is used twice, for g = 11 and h = 13.
5. Lemma K is the only place where the main result of note 19 is used. Without it, D(s) = {3, 4, 5, 13, 14} with σ = 9 and the outputs 12, …, 16 would remain.
6. The order of choices: first κ, then ρ (depending on s and b₁), then T.
