# The parent sequence A124056: the value 5 occurs infinitely often

> **Provenance.** The argument is due to an independent AI model (OpenAI Codex; `reviews/ANS-008-blind-rate.md` §6).
> The request it worked from was meant to be blind, but the model read a status file of ours. The referee report
> (`reviews/ANS-009-claude-referee-of-ANS-007-008.md`) and the Lean formalization are by Claude (Anthropic).
> Neither AI is a human referee.

Date: 2026-12-05. Status: **[Lean]** `FactorCounting.Parent.five_infinite : {n | F n = 5}.Infinite`, and
`five_infinite_official` for the Left to Solve definition `OMA.S_mo_376929.F`. Both are in `lean/Landing/PFive.lean`
and `PFiveOfficial.lean`; their axioms are only propext, Classical.choice, Quot.sound.

Setting: F(0) = 1, F(n+1) = #{j ≤ n : F(j) | F(n)} (OEIS A124056, 0-indexed). D_n(x) = #{j ≤ n : F(j) = x} counts
the current index. Every positive integer occurs, and 3 occurs infinitely often (machine-checked in
factor-counting-sequence; first proved by the-omega-institute/trureturing). As far as we could find, "5 occurs
infinitely often" is new.

## 1. Successor formulas [Lean: `PBasic`]

F(n+1) = Σ_{d | F(n)} D_n(d), with D_∞(1) = 2 and D_∞(2) = 1. For late n:
- odd prime p: F(n+1) = 2 + D_n(p), so the k-th visit of p outputs k + 2;
- 4: 3 + D_n(4);
- 6: 3 + D_n(3) + D_n(6);
- 2p: 3 + D_n(p) + D_n(2p);
- pq (p ≠ q odd primes): 2 + D_n(p) + D_n(q) + D_n(pq).

So 3 outputs every m ≥ 3, and 4 outputs every m ≥ 4.

## 2. The proof [Lean]

Suppose 5 occurs only finitely often.

1. **W_2.** The third visit of a prime outputs 5. So all but finitely many primes occur at most twice.
2. **4 recurs** (`four_rec`).
   - If infinitely many primes occur twice, their second visits output 4.
   - Otherwise, for one fixed prime p occurring once, the first occurrences of pq output 4 or 5, hence almost always
     4.
3. **Large primes occur exactly twice**, once after 3 and once after 4. **7 occurs finitely often**: otherwise 7
   would give a third occurrence.
4. **The first 2p precedes p** (`first_two_p`). 2p occurs at least twice, and its j-th successor is 3 + j + D(p).
   - D(p) = 1 at the first occurrence would give 5.
   - D(p) = 2 would make the second occurrence output 7.
   - So the first occurrence of 2p has D(p) = 0 and outputs 4.
5. **Counting at a time N**, with U = D_N(3), V = D_N(4), W = D_N(6), and G(x) the number of large primes ≤ x
   (`PCount`):
   - (25) G(U+2) ≤ D_{N+1}(4): one 4 per prime that 3 has emitted, from the first 2p.
   - (26) G(V+3) ≤ D_{N+2}(3): one 3 per prime that 4 has emitted, from the first occurrence of the prime.
   - (27) G(W) ≤ U: 6 never outputs a large prime, and the unit-step counter D_n(6) charges each skipped integer to
     a visit of 3.
   - (29) C(G(min(U+2, V+3)), 2) ≤ D_{N+1}(3) + D_{N+1}(4) + D_{N+1}(6): for two completed primes, the first pq
     comes before their completion (else it outputs 7) and outputs 3, 4 or 6.
6. **Contradiction** (`PFive`).
   - Chebyshev's bound π(x) ≥ x^{9/10} for large x is derived from Mathlib's `Chebyshev.pi_ge`.
   - With it, (25)–(27) bound U, V and W polynomially by each other, and (29) then bounds G(min(U, V)).
   - But G(min(U, V)) → ∞, because 3 and 4 recur.

So 5 occurs infinitely often.

The Lean proof follows ANS-008 §6, with three differences:
- it assumes only "5 is finite";
- it uses π(x) ≥ x^{9/10} instead of x/log x;
- it proves (27) with the unit steps of D_n(6).

## 3. Why this does not transfer to A384336 [proof; ANS-009 §7]

- In A384336 the first 2p outputs 6, not 4: its successor is 5 + C(p) + C(2p), because the two 2s count.
- Under W_2 for A384336 the emitter 4 provably lags: C_N(4) = O(√C_N(3)) (ANS-007, Theorem 8). The parent's (25)
  has no analogue there.
- The only per-prime source of 4 left is the second occurrence of p², which fires for only O(√x) primes up to x.
- So the same counting cannot rule out W_2 for A384336. A transfer would need a family of values whose first
  occurrences are forced to output 3 or 4 once per prime emitted by 3. 2p, 4p, p², p³ and pq do not work.

## 3b. Consequences [Lean]

- **4 occurs infinitely often** in A124056 (`Parent.four_infinite`, `PFour.lean`). The primes 3 and 5 recur and each
  outputs every integer ≥ 3, so every large prime occurs twice, and its second visit outputs 4.
- The argument does not reach W_3 ("6 occurs infinitely often"). The all-completed output of pq would be
  3 + 3 + 3 = 9, which W_3 does not exclude (ANS-009 §11).

## 4. Open

- A384336: does 5 occur infinitely often? Equivalently, is W_2 impossible?
- Both sequences: does every value m ≥ 3 occur infinitely often? (In A124056, 1 and 2 occur twice and once.)
