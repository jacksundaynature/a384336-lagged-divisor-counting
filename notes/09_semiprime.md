# First occurrences of products: a third recurring value, and infinitely many recurring values

> **Provenance.** The ideas and proofs in this note are due to an independent AI model (OpenAI Codex, model
> gpt-6-astra as reported by its CLI). It worked under a blind condition, without reading our other notes; its reports
> are `reviews/ANS-003-blind-a384336.md` (Lemma 2 there is Lemma 1 here) and `reviews/ANS-005-blind-followup.md`.
> The Lean formalizations and the referee report `reviews/ANS-006-claude-referee-of-ANS-005.md` are by Claude
> (Anthropic). Neither is a human referee.

Date: 2026-12-05. Labels:
- **[Lean]**: machine-checked; no `sorry`; axioms only propext, Classical.choice, Quot.sound (`lean/AxCheck.lean`).
- **[proof; 1 AI referee: correct]**: a paper proof by Codex, checked line by line by Claude (ANS-006), not
  machine-checked.

Setting: a(0) = 1, a(1) = 2, a(i+1) = #{j < i : a(j) | a(i)} for i ≥ 1 (the Left to Solve indexing of A384336).
- μ(x) ∈ ℕ ∪ {∞} is the total number of occurrences of x.
- ℛ = {x ≥ 3 : μ(x) = ∞}.
- 𝓔 = {e ∈ ℛ : no proper divisor d ≥ 3 of e is in ℛ} (the emitters).
- W_r: all but finitely many odd primes p have μ(p) ≤ r.

Known before this note:
- [Lean] some value recurs (H1), 3 and 4 recur, every m ≥ 3 occurs, and the Slot Lemma (05_lean_delta1.md).
- [proof] Theorem E5 of 06_a384336_H2.md: every m ≥ 3 recurs ⟺ 𝓔 is infinite ⟺ no W_r holds.

## 1. The semiprime successor [Lean]

If p ≠ q are odd primes and i is the first occurrence of pq, then

    a(i+1) = 3 + #{j < i : a(j) = p} + #{j < i : a(j) = q}.

The divisors of pq are 1, p, q, pq; 1 has occurred exactly three times (indices 0, 2, 3); pq has not occurred before i.
Lean: `semiprime_successor`.

## 2. Lemma 1 [Lean: `lemma1`]

If infinitely many odd primes occur exactly s times in total, then some value in [s + 3, 2s + 3] recurs.

*Proof.*
- Fix one such prime p, and wait until its s occurrences are over.
- For each other such prime q, the first occurrence of pq is late, and its successor is 3 + s + (occurrences of q so
  far), which lies in [s + 3, 2s + 3].
- Distinct q give distinct positions, so some value of this finite interval recurs (pigeonhole). ∎

## 3. Proposition 2 [Lean: `five_or_six`]

**5 or 6 occurs infinitely often.** No hypothesis is needed.

*Proof.*
- If infinitely many odd primes occur ≥ 3 times, then 5 recurs (R1's `ranked_successor`).
- Otherwise infinitely many odd primes occur exactly twice (R1's `primes_visited_twice`), and Lemma 1 gives 5, 6 or 7.
- If 7 recurs, then 3, 4 and 7 each output every large prime, at three distinct positions. So the large primes occur
  ≥ 3 times, which contradicts the case assumption. ∎

Together with 3 and 4, this gives a third recurring value of A384336.

## 4. The general emitter lemma [Lean: `emitter_general`]

If v ≥ 3 recurs and every proper divisor d ≥ 3 of v occurs only finitely often, then v outputs every sufficiently
large integer. This is Corollary E3(a) of 06_a384336_H2.md, which ANS-005 takes as granted.

## 5. Results in a hypothetical world W_r [proof; 1 AI referee: correct]

- **Lemma 3.** Under W_r:
  - 3, 4 ∈ 𝓔 and 2 ≤ |𝓔| ≤ r;
  - every recurring value is divisible by a member of 𝓔;
  - every sufficiently large integer occurs at least |𝓔| times.
  In particular W_1 is impossible.
- **Lemma 4 (finite capacity).** Let Q be a set of L > B primes ≥ 5 with μ(q) ≤ r, and P = max Q. Let H be a family of
  integers x ≥ 3 with Σ_{d | x, 3 ≤ d < x} μ(d) ≤ B and μ(x) > P. Then |H|(L − B) ≤ rL. With L = (r + 1)B + 1 this
  gives |H| ≤ r.
  - The proof applies the Slot Lemma at the (P + 1)-st occurrence of x. It uses the Lean form of the Slot Lemma, in
    which the targets need only be ≥ 5.
  - Each output of q by x is an occurrence of q, and distinct pairs (x, q) give distinct occurrences.
- **Theorem 5 (uniform bound).** Under W_r there is one finite set F of primes (2, the exceptional primes of W_r, and
  the prime factors of the emitters) such that, for every k, the integers x > 1 with Ω(x) ≤ k and no prime factor in
  F have μ(x) ≤ M_k for a finite M_k.
  - Each such x is first shown to have finite multiplicity, before the induction. The induction on k then uses
    Lemma 4, so it is not circular.
- **Theorem 6.** Under W_r, with h = |𝓔|, there is s ∈ [h, r] such that for every k ≥ 2 some recurring value v_k
  satisfies 3 + (k − 1)s + h(2^{k−1} − k) ≤ v_k ≤ 3 + (2^k − 2)M_{k−1}. In particular v_k ≥ 2^k + 1.
  - The proof uses first occurrences of P·q, where P is a fixed product of k − 1 primes with multiplicity s.
  - Its successor is 3 + Σ_{d | P, d > 1} μ(d) + Σ_{d | P, d < P} C(dq), identity (18) of ANS-005. The finite form of
    (18) was checked numerically on the first 30,000 terms (519 first occurrences, 0 violations).
- **Theorem 7.** **Infinitely many values occur infinitely often** (unconditional). [Lean:
  `infinitely_many_recurring`, `lean/Landing/LInfRec.lean`; see §7.]
  - If some W_r holds, Theorem 6 gives arbitrarily large recurring values.
  - If no W_r holds, then every m ≥ 3 recurs by `ranked_successor`.
- **Consequences of W_2.**
  - 𝓔 = {3, 4} and ℛ ⊆ 3ℕ ∪ 4ℕ.
  - 6 ∈ ℛ, because 5 and 7 cannot recur and Proposition 2 applies.
  - Every large prime occurs exactly twice.
  - For a fixed prime p with μ(p) = 2, the first occurrence of pq falls between the two occurrences of q, for all but
    finitely many such q.

## 5b. More on the world W_2 for A384336 [proof; 1 AI referee: correct]

These results are from `reviews/ANS-007-blind-W2.md` and `reviews/ANS-008-blind-rate.md` §2–§5 (Codex). Claude checked
them in `reviews/ANS-009-claude-referee-of-ANS-007-008.md` §8–§9 and found them correct, including ANS-008 §5.

Assume W_2: all but finitely many odd primes occur at most twice. Then:
- **Classification for large primes.**
  - μ(2p) ∈ {2, 3}, with outputs 6, 8, and optionally 9.
  - μ(p²) ∈ {2, 4, 5}, with explicit patterns.
  - μ(pq) ∈ {2, 3, 6}; for fixed p and almost all q, μ(pq) ∈ {2, 3}.
  - These were also checked by an exhaustive search over the possible count patterns.
- **6, 8 and 9 occur infinitely often**, in addition to 3 and 4. Unconditionally, therefore: 5 recurs, or 6, 8 and 9
  all recur.
- **The emitter 4 lags:** C_N(4) = O(√C_N(3)). Every large prime first occurs after a 3 and then after a 4. Only
  O(√x) primes p ≤ x have μ(p²) ≠ 2.
- **Rate:** C_N(3) ≤ √N + O(√N / log N) and C_N(4) = O(N^{1/4}). Almost every 3 then follows a "fresh composite",
  a first occurrence with no earlier visited proper divisor > 1.
- **Where the terms go** (ANS-008 §5): for each k, the values with Ω ≤ k have counts O_k(C_N(3) log^{k−1} C_N(3)).
  Those outside 3ℕ ∪ 4ℕ have bounded lifetime multiplicity. So all but o(N) positions carry a multiple of 3 or 4, or
  a value with more than k prime factors.
- (An earlier version of this note reported a misstatement in ANS-008 §2 about a(t) ≤ t − 2. That report was
  ours and was wrong: the bound holds in ANS-008's one-based indexing; see ANS-010 §6.)

- **The two emitter counters are tied together** (ANS-010 §1–§2; proof, 1 AI referee: correct). Under W_2,
  π(C_N(4)) = π(√C_N(3)) + O(C_N(3)^{1/4}), hence C_N(4) ∼ √C_N(3) (the last step uses the prime number theorem).
  - Pairs of primes that have occurred once give first products pq whose successors are 3 or 4 before the primes' first
    visits.
  - Ordinary squares p² output 4 at their first occurrence, which comes before the second occurrence of p.
  - ANS-010 §3–§5 (source profiles of 4, 6, 8, 9; accounting for 4; backward chains) have not been refereed.

None of this contradicts W_2. The parent sequence A124056 behaves differently: there W_2 is impossible
(`10_parent_five.md`).

## 6. What remains open

- **Every m ≥ 3 occurs infinitely often.** Given H1 (proved), this is equivalent to "𝓔 is infinite" and to "no W_r
  holds" (Theorem E5).
- ~~**5 occurs infinitely often**, equivalently: W_2 is impossible.~~ **Solved (2026-12-06):** W_2 is impossible,
  and 5 occurs infinitely often (`13_five_infinite.md`; Lean `five_infinite`). For the parent A124056 this was
  proved earlier; see `10_parent_five.md`.
- Theorem 7 gives infinitely many recurring values, but they could all be multiples of finitely many emitters. The
  set 3ℕ ∪ 4ℕ shows that the order-theoretic step from "infinitely many recurring values" to "infinitely many
  emitters" is invalid; an argument about the dynamics would be needed.

## 7. The Lean proof of Theorem 7 [Lean]

The Lean proof (`LCapacity.lean`, `LInfRec.lean`) follows ANS-005 with one simplification: it uses only products
p^m·q for one fixed prime p, instead of products of k − 1 distinct primes. So only the divisors p^i and p^i·q occur.
- Suppose only values ≤ R₀ recur.
- Then only finitely many odd primes occur more than R₀ times; otherwise R₀ + 3 would recur by `ranked_successor`.
  Let R₁ be beyond them.
- `capacity` is Lemma 4.
- `family_bound`: fix a prime p > R₁. For every j, the integers p^j·q (q prime, q > R₁, q ≠ p) have a multiplicity
  bound independent of q.
  - The proof is by induction on j. It is Theorem 5 restricted to this family.
  - Each p^j·q exceeds R₀, so it has finite multiplicity; this is the pointwise step, which here is immediate.
- `recurring_ge`: at the first occurrence of p^m·q the successor is ≥ m, since p, …, p^m have occurred before. It is
  also ≤ 3 + Σ_{i≤m} μ(p^i) + Σ_{i<m} (bound for p^i·q), a bound independent of q.
  - By pigeonhole some value ≥ m recurs.
  - With m = R₀ + 1 this is a contradiction.
- The simplification does not need the emitters, the exponential lower bound, or Lemma 3. It gives only the linear
  lower bound v ≥ m, which is enough for Theorem 7.
