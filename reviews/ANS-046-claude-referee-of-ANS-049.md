# Referee report on ANS-049 ("6 occurs infinitely often in A384336")

Referee: Claude (Anthropic), an AI system. The report refereed here was written by OpenAI Codex, also an AI system.
No human has checked this review. Date: 2026-12-06 (JST). Labels: CORRECT / GAP / WRONG, with section numbers of ANS-049. Each step was derived
independently before I compared it with the text.
Program: `programs/check_ans046.py`, written from the definition only.

Notation: 1-based indexing. U, V, Z are the counts of 3, 4, 5 up to N. F_6 = "6 occurs finitely often".
A_e(x) is the delivery of x by the emitter e ∈ {3, 4, 5}.

## Verdict

**CORRECT. No GAP, no WRONG.** ANS-049 §§1–7 form a complete, elementary paper proof that 6 occurs infinitely often.
It uses only the following inputs:
- the frozen counts C(1) = 3 and C(2) = 2;
- the recurrence of 3, 4 and 5 (5 is now a Lean theorem, `five_infinite`);
- the event/pre-value structure of a counter (note 13, 1.4);
- Chebyshev's bounds.

§8 (exact accounting), §9 (audit of ANS-047) and §10 (enumerations) are not needed for the proof. §8 was checked
lightly; §§9–10 were not refereed.

| Step (ANS-049) | Verdict |
|---|---|
| §1 prime visits output j + 2; streams j + 2, j + 4, j + 2; (3), (4) | CORRECT |
| §2 clock inequalities (5), consequences (6), (7) | CORRECT (horizon bookkeeping checked below) |
| §3 exactly three visits; (8); 7, 11, 13 finite; cutoff T | CORRECT |
| §4 C(8) ≪ (V+1) log(V+2) | CORRECT |
| §5 first visit of pq before completion; outputs {3,4,5,8}; (13); (11) | CORRECT |
| §6 history (15) of pq; table (17) of 2q; (18), (19) | CORRECT (every case checked) |
| §7 contradiction | CORRECT |

## 1. The facts behind §1

- At a visit of an odd prime p at position t ≥ 6: F_t(p) = C_t(1) + C_t(p) = 3 + j at the j-th visit, so the output
  is j + 2.
- At the j-th visit of 5: F = C(1) + C(5) = 3 + j, so the output is j + 2.
- At the j-th visit of 4: F = C(1) + C(2) + C(4) = 5 + j, so the output is j + 4.

These hold without assumptions. "5 delivers every sufficiently large integer" needs 5 to recur. That is now Lean
(`five_infinite`); ANS-049 lists it as an accepted input.

## 2. The clock inequalities (5) — the horizon bookkeeping

By horizon N − 2, the e-stream has made C_{N−2}(e) visits. Their outputs lie at positions ≤ N − 1 and cover
- [3, C_{N−2}(3) + 2] for e = 3;
- [5, C_{N−2}(4) + 4] for e = 4;
- [3, C_{N−2}(5) + 2] for e = 5.

Since C_N(e) ≤ C_{N−2}(e) + 2, every value ≤ C_N(e) with value ≥ 5 is delivered by the e-stream by position N − 1.
A prime p ≥ 7 with p ≤ the k-th largest of (U, V, Z) has therefore been delivered by at least k different streams.
These are k different visits, at positions ≤ N − 1. Its k-th visit (by whatever source) outputs k + 2 at a position
≤ N. Distinct primes give distinct positions. The primes 2, 3 and 5 are the "−3".

The 4-stream frontier is C + 4, two more than needed. The argument uses only "frontier ≥ count", which holds for all
three streams. **CORRECT.**

(7) holds because the median of three numbers is ≥ the minimum of any two of them. (6) is the inversion of
U ≥ π(D) − 3. **CORRECT.**

Numerical: (5) and (7) hold at every horizon 7 ≤ N ≤ 10⁶ (3,999,976 checks, `check_ans046.py`).

## 3. Consequences of F_6

- **Fourth visits.** A fourth visit of a prime outputs 6, and distinct primes give distinct positions. So only
  finitely many primes have four visits. Every large prime receives three compulsory deliveries, from 3, 4 and 5,
  at three distinct positions. Hence large primes have exactly three visits.
- **(8).** Any other source outputting a large prime would add a fourth arrival, including arrivals before the
  compulsory ones. **CORRECT.**
- **7, 11, 13.** These are primes. If one of them recurred, its j-th visit would output j + 2, so it would deliver
  every large prime: a fourth arrival from a fourth source. So the direct argument suffices and the
  minimal-recurring-divisor argument is not needed for them. **CORRECT.**

## 4. C(8)

The counter of 8 has proper-divisor events C(1) + C(2) + C(4) = 5 + V. Its prime outputs are distinct and, by (8),
below P₀. The inversion (4) and C(8) ≤ F(8) finish the bound. **CORRECT.**

## 5. The smallest clock

Take p, q ≥ P distinct.
- pq is eventually visited, because three compulsory deliveries exist.
- If the first visit of pq came after both p and q had completed their three visits, then visits 1, 2, 3 of pq
  would output 9, 10, 11 (C(p) = C(q) = 3 stays frozen). A third visit exists, and 11 is forbidden.
- pq exceeds every value through T, so all of its visits come after T.
- So the first visit comes earlier. There C(p) + C(q) ≤ 5, and the output 3 + C(p) + C(q) ∉ {6, 7} lies in
  {3, 4, 5, 8}.

The horizon: all three frontiers are ≥ L_N, so every prime p ≤ L_N has its three visits by N − 1. Hence the first
visit of pq comes before N − 1 and its successor is counted by N. Products of distinct primes are distinct.
- (13) gives C(B, 2) ≤ U + V + Z + C(8) ≤ 3D + O(D log D) = O(U (log U)²), using (6).
- With B ≫ L/log L and log L = O(log U), this gives (11).

**CORRECT.** The lead's question, "does the first visit of pq precede the completion of both primes?", is answered
exactly as above.

## 6. The histories

**pq, with p fixed and q large.** All visits of pq follow the last visit of p, because a(t) ≤ t − 2 places pq late.
At visit j the output is 3 + 3 + c_j + j − 1 = 5 + j + c_j, and c is nondecreasing.
- c₁ ∈ {0, 1} gives 6 or 7 (forbidden). c₁ = 3 gives 9, 10, 11 with a third visit present. So c₁ = 2 (output 8).
- c₂ = 3 forces 11 at visit 3, so c₂ = 2 (output 9).
- c₃ = 3 gives 11, so c₃ = 2 (output 10).
- While c = 2, only two emitters have delivered q. Each emitter delivers q before pq, so at most two of visits 1–3
  are compulsory, and a fourth visit is needed.
- c₄ = 2 gives 11, so c₄ = 3 (output 12). A fifth visit would output 13.

So the history is exactly (8, 9, 10, 12). Two compulsory arrivals of pq (from A and B) lie before τ₃(q).
**CORRECT.**

**2q.** Output 4 + j + c_j.
- Stream order gives A_A(2q) < A_A(pq) and A_B(2q) < A_B(pq), so 2q has two compulsory arrivals before τ₃(q).
- c₁ ∈ {1, 2} gives 6 or 7 (forbidden).
- c₁ = 3 gives outputs 8, 9, 10 and at most three visits, all after τ₃(q). This contradicts the two arrivals before
  τ₃(q).
- So c₁ = 0 (output 5), at a time before τ₁(q). This visit is additional, because no emitter has delivered q yet, so
  none has delivered 2q. Hence at least four visits.
- c₂ ∈ {0, 1} gives 6 or 7. c₂ = 3 gives 9, 10, 11 within four visits. So c₂ = 2 (output 8).
- c₃ = 3 gives 10, then 11 at visit 4. So c₃ = 2 (output 9).
- c₄ = 3 gives 11, so c₄ = 2 (output 10).
- At most two of visits 2–4 are compulsory and visit 1 is additional, so a fifth visit is needed: c₅ = 3 (output 12).
  A sixth would output 13.

Table (17) is complete. **CORRECT.**

**(18).** Every prime Q ≤ q ≤ U + 2 has τ₁(q) ≤ N + 1, through the 3-stream frontier at horizon N. The first visit
of 2q is at s < τ₁(q). Its successor (value 5 ≠ q) is at s + 1 < τ₁(q), so it is ≤ N. **CORRECT.**

## 7. The contradiction

- U and Z are both ≫ U/log U, which exceeds √U (log U)² for large U. So by (11) the minimum is V, and
  V ≪ √U (log U)².
- By (7), V ≥ π(min(U, Z)) − 3 ≫ U/(log U)².
- Together these give √U ≤ O((log U)⁴), impossible as U → ∞ (`three_emits`).

**CORRECT.**

## 8. Remarks for the formalization

- Every step is finite and elementary except:
  - Chebyshev's two bounds: Mathlib `pi_ge`, and `le_of_primeCounting_le` in `LNumA`;
  - the final comparison √U vs (log U)⁴.
- The Lean statement can follow ANS-049 directly. Stage (c), the histories, is the longest, but it uses the same
  counter-state technique as `LAdjoin`/`LSquare`.


*Added after the review:* the theorem was formalized in Lean as `six_infinite` (`lean/Landing/LSix.lean`); see `notes/14_six_infinite.md`.
