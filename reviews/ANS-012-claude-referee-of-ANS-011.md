> **Public-export note.** This report was written by Claude (an AI system made by Anthropic), not a human. File
> names refer to this folder.

# Referee report on ANS-011 (A124056: 6 occurs infinitely often)

Referee: Claude (Anthropic). Date: 2026-12-05.

Labels:
- **CORRECT**: every step re-derived.
- **GAP**: a step not justified as written.
- **WRONG**: false as written.
- **Lean**: machine-checked; the status is at the end of this file.

Conventions: F(0) = 1, F(n+1) = #{j ≤ n : F(j) | F(n)}, and D_n(x) = #{j ≤ n : F(j) = x}, which counts the current
index.

## Summary

| Item | Verdict |
|---|---|
| §1–§2: setup, consequences of μ(6) < ∞ | **CORRECT** (minor: (2) is unproved as stated; F(n) ≤ n + 1 suffices) |
| §3, Lemma 1 (2p with D(p) ∈ {1, 2} forces an earlier 5) | **CORRECT** |
| §3, Lemma 2 and injectivity | **CORRECT** |
| §4, (10)–(13) | **CORRECT** |
| §5, Lemma 3 (third occurrence of pq) and (14), (17) | **CORRECT** |
| §6, Lemma 4 (count of 8) | **CORRECT** |
| §7, the contradiction | **CORRECT** |
| §9.1–§9.3 | **CORRECT** |
| §9.4 | agreed; my outlook for 7 is in §9 below |

## 1. Formulas (re-derived from (1), checked numerically)

For late n, with D_∞(1) = 2 and D_∞(2) = 1:
- an odd prime p (including 3 and 5): F(n+1) = 2 + D_n(p), so the k-th visit of 3 or 5 outputs k + 2;
- 4: F(n+1) = 3 + D_n(4), so the k-th visit outputs k + 3;
- 8: F(n+1) = 3 + D_n(4) + D_n(8);
- 2p: F(n+1) = 3 + D_n(p) + D_n(2p);
- pq (p ≠ q odd primes): F(n+1) = 2 + D_n(p) + D_n(q) + D_n(pq). At the j-th occurrence this is 2 + j + s_j, with
  s_j = D(p) + D(q).

**Numerical check (mine, first 50,000 terms), 0 violations:**
- 327 visits of 5, 294 visits of 8, and 8,977 visits of odd semiprimes, against the formulas above;
- 49,997 indices against the identity A_N = D_N(1) + D_N(2) + D_N(4) + D_N(8) = 3 + D_N(4) + D_N(8).

The successor formulas for primes, 4 and 2p were checked earlier (ANS-009 §1).

## 2. §2 — CORRECT

- The fourth visit of an odd prime outputs 6. So under μ(6) < ∞, every large prime occurs at most three times.
- 3, 4 and 5 recur. Each outputs every large integer, at distinct positions, so every large prime occurs exactly
  three times, once after each of 3, 4 and 5 (5).
- A recurring prime other than 3 and 5 would be a fourth emitter, so μ(7), μ(11) < ∞.
- The claim about 49 and (8) are right, though not used later.
- **Minor.** (2), F(n) ≤ n for n ≥ 1, is stated without proof. The Lean library proves F(n) ≤ n + 1 (`F_le`),
  which is all that is used: it puts the occurrences of large values late.

## 3. Lemma 1 and Lemma 2 — CORRECT

**Lemma 1.**
- At the j-th occurrence of 2p the output is 3 + j + c_j, with c_j = D(p) ∈ [0, 3] nondecreasing.
- The first output is 4 + c_1. Since 6 and 7 are forbidden, c_1 ∈ {0, 1}, and c_1 = 1 outputs 5.
- If c_1 = 0 and some c_j ∈ {1, 2}, then j ≥ 2 and c_2 ≤ 2, so the second output 5 + c_2 must be 5.
- Lateness: the occurrences of 2p are at times ≥ 2p − 1, beyond the last 6 and 7.

**Lemma 2.**
- An emitter outputs p before 2p, because its outputs increase with its count. So at the emitter's occurrence of 2p,
  D(p) ≥ 1.
- If D(p) = 3, the third visit of p has output 5.
- Otherwise Lemma 1 applies.
- The occurrence of 5 found this way has predecessor p or 2p, so different primes give different occurrences.

## 4. §4 — CORRECT

- **(10).** The emitter with the largest count has output every large prime p ≤ M_N by time N + 1. Each such prime's
  first occurrence outputs 3 by time N + 2, and D_{N+2}(3) ≤ D_N(3) + 2.
- **(11).** The same emitter has output 2p for every p ≤ M_N/2 by time N + 1. Lemma 2 then gives distinct 5s by time
  N + 2.
- **(12).** Primes p ≤ min(U, Z) have been output by both 3 and 5 by time N + 1. Their second occurrence outputs 4 by
  time N + 2.
- **(13).** U, Z ≫ M/log M, and V ≫ π(min(U, Z)) ≫ M/log² M.

The "two-step shift" (the indices N + 1, N + 2) is absorbed correctly: each count grows by at most 1 per step.

## 5. Lemma 3 and the pair count — CORRECT

- pq occurs at least three times (once from each emitter).
- If both primes are complete at the third occurrence t_3, the output is 2 + 3 + 6 = 11, which is forbidden at late
  times. Hence s_3 ≤ 5 and t_3 precedes joint completion.
- Since s_1 ≤ s_3 ≤ 5, the first output 3 + s_1 lies in {3, …, 8} \ {6, 7} = {3, 4, 5, 8}.
- For primes ≤ L_N, which are complete by time N + 1, the first occurrence of each product is before N + 1. So
  C(R, 2) ≤ D_{N+1}(3) + D_{N+1}(4) + D_{N+1}(5) + D_{N+1}(8), which is (17).
- This is the right repair of my claim in ANS-009 §11: I looked only at the first visit, and the mandatory third visit
  closes the gap.

## 6. Lemma 4 — CORRECT

- A_N = D_N(8 as a divisor counter) moves by unit steps exactly at terms dividing 8.
- At a late step the term is 4 or 8. If it is 8, the next term equals the new value of A, which therefore cannot be a
  large prime: large primes follow only 3, 4 or 5.
- So each large prime in the range of A is charged to a distinct visit of 4, giving π(A_N) ≤ V_N + O(1), and
  D_N(8) ≤ A_N.
- This is the same argument as my (27) in ANS-009 §5, with 8 in place of 6.

## 7. §7 — CORRECT

- R ≫ L/log L ≫ M/log³ M.
- (17) and (20) give M²/log⁶ M ≪ M log M, which is impossible for large M.
- Chebyshev's lower bound π(x) ≫ x/log x suffices. In the Lean proof I use π(x) ≥ x^{9/10} for large x. Then the
  exponents close because 2·(0.9)⁴ = 1.31 > 1.

## 8. §9.1–§9.3 — CORRECT

- **§9.1.** h emitters ⇒ every large prime occurs h times, so 3, …, h + 2 recur.
- **§9.2.** The equivalences are correct. "Odd" matters, because 2 occurs once.
- **§9.3.** Assume saturated W_r with r emitters, a nonrecurring b = 2 + 2r + j (1 ≤ j ≤ r), and
  L ≫ M/(log M)^A.
  - The j-th occurrence of pq after joint completion would output b, so the first occurrence precedes completion and
    outputs ≤ 2r + 2.
  - (26) holds for a nonemitter x: a crossing of a large prime by x itself would output it, and under saturation only
    emitters output large primes.
  - (27) follows by induction over divisors, with emitter counts ≤ M.
  - (28) contradicts (24).
  - The instance for 6 is r = 3, j = 3, b = 11, A = 2.

## 9. Outlook for 7 (W_4)

Assume 7 occurs finitely often. Then W_4 holds: the fifth visit of a prime outputs 7. The known emitters are 3, 4 and
5; 6 recurs but is not an emitter, since 3 divides it.

Two cases:
- **11 recurs.** Then 11 is a fourth emitter, W_4 is saturated by {3, 4, 5, 11}, and b = 2 + 8 + 3 = 13 is
  nonrecurring: a recurring 13 would be a fifth emitter. So §9.3 applies once (24) is shown, i.e. once the four
  emitter counts are comparable up to log powers.
  - For 3, 4 and 5 the arguments (10), (12) carry over.
  - The new difficulty is a lower bound for D(11) in terms of the others. This needs a family whose forced output is
    11, analogous to Lemma 1. The local admissibility example of §9.4 shows that 2p alone does not give it.
- **11 does not recur.** Then W_4 may still be saturated by another fourth emitter, such as 14 or 49. [Corrected
  after ANS-013 §3, Proposition 3 and §9: my first version said that W_4 is then unsaturated.] If there is no fourth
  emitter, W_4 is not saturated, a non-emitter may supply the fourth occurrence of large primes, and (26) fails.
  ANS-013 Theorem 4 shows that this case also reduces to a lower bound on completed primes.
  - One would first have to show that a fourth emitter exists, or that the unsaturated case is impossible.
  - With only 7 forbidden, nothing in the present toolkit does this.

My estimate: "7 occurs infinitely often" needs one genuinely new lemma in each case.
- In the saturated case, a lower bound for the count of the fourth emitter.
- In the unsaturated case, control of non-emitter prime outputs.

The second looks harder.

## 10. Lean status: machine-checked

`FactorCounting.Parent.six_infinite : {n | F n = 6}.Infinite`, and `six_infinite_official` for
`OMA.S_mo_376929.F`. Axioms: propext, Classical.choice, Quot.sound. Modules:
- `P6W3`: under "6 finite":
  - `occ_le_three`;
  - `no_fourth_source`, which says a large prime follows only 3, 4 or 5;
  - `prime_bound`, which makes 7 and 11 finite;
  - `two_p_five`, which is Lemmas 1–2;
  - `pq_first6`, which is Lemma 3.
- `P6Count`, the inequalities (10), (11), (12), (17), (18), each with explicit index shifts. (10) and (11) are proved
  for each of the three emitters separately, which avoids choosing the maximal one.
- `P6Final`:
  - Chebyshev in the form x^9 ≤ π(x)^10 (from `PFive`);
  - a four-link exponent chain s² ≤ CY, Y^9 ≤ C M^10, M^9 ≤ C K^10, K^9 ≤ C L^10, L^9 ≤ C s^10, which gives s ≤ C^10000;
  - here M = max(U, V, Z), K = min(U, Z), L = min(U, V, Z), and s counts the large primes up to the smallest emitter
    frontier.
  - The chain closes because 2 · 9⁴ = 13122 > 10⁴.
- Inputs: `five_infinite` and `four_infinite` (5 and 4 recur).

No mathematical error was found during the formalization.
