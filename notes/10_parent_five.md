# The parent sequence A124056: the values 4, 5 and 6 occur infinitely often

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
- Per prime, 4 is output at the second occurrence of p, and at the first occurrence of an ordinary p² (ANS-007).
  The p² source fires only when 3 reaches p², so it gives V ≳ π(√U), consistent with V ∼ √U (ANS-010), not the
  parent's V ≳ π(U). [Corrected after an independent referee report, ANS-010 §6: the first version said that only
  second square visits supply 4.]
- So the same counting cannot rule out W_2 for A384336. A transfer would need a family of values whose first
  occurrences are forced to output 3 or 4 once per prime emitted by 3. 2p, 4p, p², p³ and pq do not work.

## 3b. Consequences [Lean]

- **4 occurs infinitely often** in A124056 (`Parent.four_infinite`, `PFour.lean`). The primes 3 and 5 recur and each
  outputs every integer ≥ 3, so every large prime occurs twice, and its second visit outputs 4.
- The argument for 5 alone does not reach 6: there the all-completed output of pq at its first occurrence is
  3 + 3 + 3 = 9, which is not excluded (ANS-009 §11). ANS-011 repaired this using the third occurrence of pq (§3c).

## 3c. The value 6 occurs infinitely often [Lean]

> **Provenance.** The argument is due to OpenAI Codex (`reviews/ANS-011-parent-W3.md`), in reply to our analysis of
> why the 5-argument did not reach 6 (ANS-009 §11). It was checked by Claude (`reviews/ANS-012-claude-referee-of-ANS-011.md`)
> and formalized in Lean: `FactorCounting.Parent.six_infinite`, and `six_infinite_official` for
> `OMA.S_mo_376929.F` (`lean/Landing/P6W3.lean`, `P6Count.lean`, `P6Final.lean`).

Suppose 6 occurs only finitely often.
1. **Saturation.** The fourth visit of a prime outputs 6, so large primes occur at most three times. The emitters 3,
   4 and 5 each output every large prime, so large primes occur exactly three times, once after each. Any other
   recurring prime would be a fourth source; hence 7 and 11 occur finitely often.
2. **One 5 per prime (Lemmas 1–2).** At an emitter's occurrence of 2p, the prime p has already occurred.
   - If p has occurred three times, its third visit output 5.
   - Otherwise one of the first two occurrences of 2p outputs 5, since 6 and 7 are excluded.
   - The predecessor of this 5 is p or 2p, so different primes give different occurrences of 5.
3. **The emitter counts are comparable.** With U, V, Z the counts of 3, 4, 5 and M their maximum: U ≥ π(M) − O(1),
   Z ≥ π(M/2) − O(1) (from step 2), and V ≥ π(min(U, Z)) − O(1) (second visits of primes).
4. **The third occurrence of pq.**
   - pq occurs at least three times (once from each emitter). If both primes were complete at the third occurrence,
     it would output 2 + 3 + 6 = 11, which is excluded.
   - So the first occurrence of pq comes before both primes are complete, and outputs 3, 4, 5 or 8.
   - Counting pairs of completed primes gives C(R, 2) ≤ U + V + Z + D(8) + O(1).
5. **The count of 8.** 8 never outputs a large prime. Through the unit steps of the counter of the divisors of 8,
   this gives π(D(8)) ≤ V + O(1).
6. **Contradiction.** With π(x) ≥ x^{9/10}, these inequalities form a four-link exponent chain that bounds R, while
   R → ∞.

So **3, 4, 5 and 6 all occur infinitely often in A124056.**

**Outlook for 7** (ANS-012 §9, sharpened by ANS-013). (Added on 2026-12-24: 7 and 8 are now proved on paper to occur infinitely often in A124056, by a
different method, which is due to @Valdemar1703; see [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) in factor-counting-sequence. Added later on the same day: 7 is now also proved in Lean, `Parent.seven_infinite` in `lean/Landing/P7Final.lean`, by a transfer of the Lean proof of @Valdemar1703 for A384336, and 8 also, `Parent.eight_infinite` in `lean/Landing/P8Final.lean`, 9 also, `Parent.nine_infinite` in `lean/Landing/P9Final.lean`, and 10 also, `Parent.ten_infinite` in `lean/Landing/P10Final.lean`. What follows is the earlier status.)
- Under "7 finite", W_4 holds, and the emitters are {3, 4, 5} or {3, 4, 5, e} with e ≥ 11 not divisible by 3, 4 or
  5 (e = 14 or 49 is not excluded).
- In every saturated case a forbidden value exists: 13 if e = 11, and 11 otherwise.
- The remaining obstacles are quantitative:
  - in the saturated case, a lower bound D_N(e) ≫ D_N(3)^{1/2+ε} for the fourth emitter;
  - in the unsaturated case, more than O(√D_N(3) log D_N(3)) completed primes.
- Neither is proved (ANS-013 §4–§6; proof, 1 AI referee: correct).

## 3d. Unconditional by-products for A124056 (ANS-013 §2, §8)

- **Prime crossings** [Lean: `Parent.prime_crossing`, `lean/Landing/PCross.lean`]. For every x and N, with
  A_N(x) = #{j ≤ N : F(j) | x}:
  π(A_N(x)) ≤ #{j ≤ N : F(j) is a proper divisor of x} + D_{N+2}(3).
  - Each prime reached by the counter A(x) is charged either to a visit of a proper divisor of x, or, if reached at a
    visit of x itself (which then outputs that prime), to the 3 that follows the prime's first occurrence.
  - Numerically checked for x ≤ 60 and N < 20,000.
- **Counts of fixed values** [proof; 1 AI referee: correct]. Every fixed value x satisfies
  D_N(x) = O_x(D_N(3) · log^{k_x} D_N(3)). For example D_N(4), …, D_N(7), D_N(9) are O(U log U), and D_N(8),
  D_N(10) are O(U log² U), where U = D_N(3).
- **Structure** [proof; 1 AI referee: correct].
  - Every recurring value is divisible by an emitter.
  - Full recurrence (every m ≥ 3 occurs infinitely often) is equivalent to each of: every odd prime recurs;
    infinitely many odd primes recur; there are infinitely many emitters; no W_r holds; the set of recurring values
    has upper density 1.
  - If 7 occurs only finitely often, the recurring values have upper density at most 7/11.

## 4. Open

- A384336: does 5 occur infinitely often? Equivalently, is W_2 impossible?
- A124056: does every value m ≥ 3 occur infinitely often? (1 and 2 occur twice and once.) (Changed on 2026-12-24: this item also asked about 7. For 7 and 8
  there is now a paper proof with 1 AI referee, [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) in factor-counting-sequence, for 9 also, [notes/11_nine.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/11_nine.md), for 10, [notes/12_ten.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/12_ten.md), for 11, [notes/13_eleven.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/13_eleven.md), and for 12, [notes/14_twelve.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/14_twelve.md). For 7, 8, 9 and 10 there are now also Lean proofs, `Parent.seven_infinite` in `lean/Landing/P7Final.lean`, `Parent.eight_infinite` in `lean/Landing/P8Final.lean`, `Parent.nine_infinite` in `lean/Landing/P9Final.lean` and `Parent.ten_infinite` in `lean/Landing/P10Final.lean`.)
- A384336: does every value m ≥ 3 occur infinitely often?
