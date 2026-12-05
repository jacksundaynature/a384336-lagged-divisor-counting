> **Public-export note.** This report was written by Claude (an AI system made by Anthropic), not a human. File
> names refer to this folder.

# Referee report on ANS-008 §6 (A124056: W_2 is impossible), with notes on ANS-007 and ANS-008 §2–§5

Referee: Claude (Anthropic). Date: 2026-12-05.

Labels:
- **CORRECT**: every step re-derived.
- **GAP**: a step not justified as written.
- **WRONG**: false as written.
- **Lean**: machine-checked, with no `sorry` and axioms only propext, Classical.choice, Quot.sound.

Conventions for A124056:
- F(0) = 1 and F(n+1) = #{j ≤ n : F(j) | F(n)}.
- D_n(x) = #{j ≤ n : F(j) = x} counts the current index. This is `FactorCounting.occ n x` in the factor-counting
  Lean library, where F(n+1) = Σ_{d | F(n)} occ n d is `F_succ_sum`.

## Summary

| Item | Verdict |
|---|---|
| (22), (23): divisor identity and successor formulas | **CORRECT** (also numerically checked) |
| §6.1: 3 and 4 recur | **CORRECT** |
| §6.2: consequences of W_2 | **CORRECT** (one remark) |
| §6.3: the first occurrence of 2p precedes that of p; (25) | **CORRECT** (the timing condition must be explicit) |
| §6.4: (26), (27), (29) and the final contradiction | **CORRECT** (index shifts of O(1); (27) has a cleaner proof) |
| (30), (31): W_2 is impossible for A124056; 5 occurs infinitely often | **CORRECT; Lean** (`five_infinite`, `five_infinite_official`) |
| ANS-007 (all numbered results) | **CORRECT** (§8) |
| ANS-008 §2–§5 (A384336 under W_2) | **CORRECT** (§9, §10) |

Note on blindness: ANS-008 says that its author read a status file of ours. That file describes the A384336 state;
it does not contain this argument for the parent sequence.

## 1. The formulas (22), (23) — CORRECT

From the definition, F(n+1) = Σ_{d | F(n)} D_n(d), and the current index is counted in D_n(F(n)). The sequence starts
1, 1, 2, 3, …, and F(n) ≥ 3 for n ≥ 3, so D_∞(1) = 2 and D_∞(2) = 1. These are in Lean: `three_le_F`, `occ_one`,
`occ_two`. Hence, at late n:
- p an odd prime: F(n+1) = 2 + D_n(p). So the k-th visit of p outputs k + 2.
- 4: F(n+1) = 2 + 1 + D_n(4) = 3 + D_n(4).
- 6: F(n+1) = 3 + D_n(3) + D_n(6).
- 2p (p an odd prime): F(n+1) = 3 + D_n(p) + D_n(2p).
- pq (p ≠ q odd primes): F(n+1) = 2 + D_n(p) + D_n(q) + D_n(pq). At the first occurrence of pq this is
  3 + D_n(p) + D_n(q), the same as for A384336.

Numerical check (mine, independent code, first 50,000 terms), all with 0 violations:

| formula | cases checked |
|---|---|
| odd prime | 9,697 |
| 4 | 361 |
| 6 | 329 |
| 2p | 5,284 |
| odd pq (all occurrences) | 8,977 |

The program also confirmed that 1 occurs exactly twice and 2 exactly once.

Compared with A384336, every formula gains +1 from the current term, and the count of 1 drops from 3 to 2. These
two shifts cancel for odd primes and for first occurrences of odd semiprimes. They do not cancel for 4, 6 and 2p.

## 2. §6.1 — CORRECT

**3 recurs.** Every positive integer occurs: this is the Lean theorem `FactorCounting.main_L`. So infinitely many
odd primes occur, and each first occurrence outputs 3. The Lean library also has `threeRecurs_of_main`.

**3 and 4 as emitters.** The k-th visit of 3 outputs k + 2, so 3 outputs every m ≥ 3. The k-th visit of 4 outputs
k + 3, so 4 outputs every m ≥ 4.

**4 recurs.**
- If infinitely many primes occur at least twice, their second visits output 4.
- Otherwise W_1 holds: all but finitely many primes occur exactly once.
  - Fix such a prime p. For the other such q, the first occurrence of pq comes after p's only occurrence. This holds
    for all but finitely many q, because F(n) ≤ n + 1 (`F_le`) puts the occurrences of pq late.
  - Its successor is 3 + 1 + D(q) ∈ {4, 5}.
  - If 4 recurs, we are done.
  - If 5 recurs, then 5 (a prime) outputs every m ≥ 3, so every large prime has a second occurrence. This
    contradicts W_1.

## 3. §6.2 — CORRECT

Assume W_2.
- 3 and 4 each output every large prime, at distinct positions. So every large prime occurs exactly twice, once
  after a 3 and once after a 4.
- If 5 or 7 recurred, it would also output every large prime. That would be a third occurrence. So 5 and 7 occur
  finitely often.
- "Every recurring value is divisible by 3 or 4" also holds, by the minimal-recurring-divisor argument. §6.3–§6.4 do
  not use it.

**Remark.** For the final conclusion (31) one only needs "5 occurs finitely often ⇒ contradiction". Under that
assumption W_2 is immediate: the third visit of a prime outputs 5, so only finitely many primes occur three times.
This is the form used in the Lean proof.

## 4. §6.3 — CORRECT

- Let p be a large prime. The value 2p occurs at least twice: 3 outputs it and 4 outputs it.
- At the j-th occurrence of 2p, its successor is 3 + c_j + j, where c_j = D_n(p) ∈ {0, 1, 2} is nondecreasing in j.
- **Timing (should be explicit).** The occurrences of 2p are at times ≥ 2p − 1 (`F_le`). For p large these times are
  beyond the last occurrences of 5 and 7. ANS-008 says this ("choose p sufficiently large…"), and it is what makes the
  outputs 5 and 7 impossible.
- If c_1 = 1, the output is 5. If c_1 = 2, then c_2 = 2 and the second occurrence outputs 7. So c_1 = 0: the first
  occurrence of 2p precedes the first occurrence of p, and it outputs 4.
- (25): let U = D_N(3). The visits of 3 up to time N output 3, …, U + 2 by time N + 1, so every prime p ≤ U + 2 has
  occurred by then. Each large such p gives an occurrence of 4 right after the first 2p, by time N + 1, and these
  positions are distinct. So D_{N+1}(4) ≥ π(U + 2) − O(1). This is (25) up to an index shift of 1.

## 5. §6.4 — CORRECT

- **(26).** The visits of 4 up to N output 4, …, V + 3 by time N + 1. Each large prime in that range has had its
  first occurrence by N + 1, and that first occurrence outputs 3 by N + 2. So D_{N+2}(3) ≥ π(V + 3) − O(1).
- **(27).** ANS-008's skip argument is right. Here is a cleaner equivalent, via the unit-step counter D_n(6).
  - Every integer y ∈ (D_3(6), D_N(6)] is the value D_t(6) at a unique time t ≤ N with F(t) | 6.
  - If F(t) = 6, then y = F(t + 1) is an output of 6.
  - Otherwise F(t) = 3, since t > 3 rules out 1 and 2.
  - So the non-outputs of 6 in (4, D_N(6)] number at most U. Every large prime is a non-output (its two occurrences
    come from 3 and 4), and D_N(6) ≥ W. Hence π(W) ≤ U + O(1).
- **(29).** Let p, q be large primes ≤ L = min(U + 2, V + 3). Both are completed (two occurrences each) by time N + 1.
  - If the first occurrence of pq came after both completions, it would output 2 + 2 + 2 + 1 = 7. Its time is
    ≥ pq − 1, which is late, so this is impossible.
  - So the first occurrence of pq is at a time ≤ N + 1, and its successor is in {3, …, 7} \ {5, 7} = {3, 4, 6}.
  - Distinct pairs give distinct positions, so C(R, 2) ≤ D_{N+2}(3) + D_{N+2}(4) + D_{N+2}(6).
- **The contradiction.** Only a lower bound π(x) ≥ x^α for some α > 0.8 is needed; Chebyshev gives every α < 1.
  - If U ≤ V: (26) gives V ≤ U^{1/α + o(1)} and (27) gives W ≤ U^{1/α + o(1)}, while R ≥ U^{α − o(1)}.
  - If V < U: (25) gives U ≤ V^{1/α + o(1)}, and W ≤ V^{1/α² + o(1)}, while R ≥ V^{α − o(1)}.
  - Either way R² outgrows U + V + W, since 2α > 1/α². ANS-008's version with log factors is a sharper form of the
    same estimate.
- U → ∞ because 3 recurs, and V → ∞ because 4 recurs.

## 6. Lean status: (31) is machine-checked

The value 5 occurs infinitely often in A124056 is now a Lean theorem: `FactorCounting.Parent.five_infinite :
{n | F n = 5}.Infinite`, and `five_infinite_official` for the Left to Solve definition `OMA.S_mo_376929.F`. Axioms:
propext, Classical.choice, Quot.sound. Modules (in `lean/Landing/`):
- `PBasic`: successor formulas for primes, 4, 2p and pq, ranked visits, emitters with time bounds, three-position
  counts, and unit-step hitting for D.
- `PW2`, under "5 occurs finitely often":
  - every prime p > T5 + 1 occurs at most twice;
  - 4 recurs;
  - 7 occurs finitely often;
  - `first_two_p`: the first 2p precedes every p and outputs 4;
  - `six_no_prime`;
  - `pq_first`.
- `PCount`: the four inequalities, with explicit index shifts.
  - `count_A`: G(U+2) ≤ occ_{N+1}(4).
  - `count_B`: G(V+3) ≤ occ_{N+2}(3).
  - `count_C`: G(W) ≤ U.
  - `count_D`: C(G(min(U+2, V+3)), 2) ≤ occ_{N+1}(3) + occ_{N+1}(4) + occ_{N+1}(6).
  - Here G(x) counts the primes p ≤ x with p > T5 + T7 + 10.
- `PFive`:
  - Chebyshev's bound n^9 ≤ π(n)^10 for n ≥ 40^20, from Mathlib's `Chebyshev.pi_ge`;
  - an integer exponent chain (s² ≤ CY, Y^9 ≤ C Z1^10, Z1^9 ≤ C Z2^10, Z2^9 ≤ C s^10 ⇒ s ≤ C^1000);
  - the assembly.

The proof follows ANS-008 §6, with these differences:
- It assumes only "5 is finite", which gives W_2 directly.
- It uses π(x) ≥ x^{9/10} instead of x/log x.
- It replaces the skip argument of (27) by the unit steps of D_n(6).

No mathematical error was found in the course of the formalization.

## 7. Why the parent sequence allows this and A384336 does not (so far)

The contradiction uses the even values. In A124056 the value 2p has successor 3 + D(p) + D(2p). Since 2p is output
by both emitters, the constraint "no 5 and no 7" pins its first occurrence before p's (c_1 = 0). That gives one
occurrence of 4 per prime, which is (25). The emitter 4 then cannot run ahead of 3 (26), and 6 cannot run ahead of 3
(27). The semiprime count (29) needs, for every pair of completed primes, a forbidden output 7, which is
3 + 2 + 2 in the parent.

In A384336:
- The count of 1 is 3 and the current term is not counted. The 2p successor there is 3 + 2 + C(p) + C(2p) (the two 2s
  count), so the first occurrence of 2p outputs 5 + C(p) ∈ {5, 6, 7}.
- Under W_2 for A384336, 5 and 7 do not recur, so almost every first 2p outputs 6 with C(p) = 1. This places 2p
  *between* the two occurrences of p, not before both.
- More importantly, the A384336 emitter 4 outputs 5 + k at its k-th visit (`four_successor`). Its prime stream starts
  at 5, and the pair counts land on 5 + C(p) + C(q) ∈ {5, 6, 7, 8, 9}. That leaves room (6, 8, 9 are allowed under W_2;
  ANS-007 finds exactly these recur).

The parent's argument works because its forbidden set {5, 7} covers the "all completed" outputs (7 for pq, 7 for the
second 2p). In A384336 the analogous all-completed output of pq is 3 + 2 + 2 = 7 as well. That part does transfer: in
W_2, the first occurrence of pq precedes the joint completion of p and q. But the lower bound (25) on the emitter 4
(one 4 per prime) does not: in A384336 the first 2p outputs 6, not 4. So the cross-bounds between U, V and W must come
from elsewhere. A transfer would need a family of values whose first occurrence is forced (by "no 5, no 7") to output
3 or 4 once per prime. [Corrected after ANS-010 §6: my first version said that 2p, 4p, p² all have successors ≥ 5
at first occurrence. This is wrong for p²: under W_2 an ordinary square outputs 4 at its first occurrence (pattern
(1, 2) of ANS-007, Proposition 2). But that occurrence comes when 3 emits p², so it gives one 4 per prime p with
p² ≤ U, i.e. V ≥ π(√U) − O(1). This is consistent with V ∼ √U (ANS-010, Theorem 3), and much weaker than the
parent's V ≥ π(U).]

**Summary of the difference.**
- In the parent, (25) says that the emitter 4 cannot lag: one 4 per prime emitted by 3, so V ≥ π(U). Together with
  the semiprime count this is contradictory.
- In A384336 under W_2 the opposite holds, and is proved: V = O(√U) (ANS-007, Theorem 8). The emitter 4 lags
  quadratically, and the semiprime count (20) is satisfied with room to spare, since L = V.
- The parent's source of 4s (the first 2p) becomes a source of 6s in A384336. The per-prime sources of 4 left are the
  second occurrence of p and the first occurrence of an ordinary p² (the second for an exceptional p²). The p² source
  fires only when 3 reaches p², so it gives V ≳ π(√U), not V ≳ π(U). [Corrected after ANS-010 §6: my first version
  said that only second square visits supply 4.]
- So the parent's contradiction does not transfer by substitution. In A384336, a W_2 world with V ≈ √U is consistent
  with every counting inequality derived so far.
- A transfer would need a new family of values whose first occurrences are forced to output 3 or 4 once per prime
  that 3 emits. I tried 2p, 4p, p², p³, pq and found none.

## 8. ANS-007 (A384336 under W_2) — CORRECT

I re-derived every numbered result. The table of successors (2) agrees with the definition: with C_t counting the
current index, a(t+1) = Σ_{d | a(t)} C_t(d) − 1. The forbidden set (4) = {5, 7, 10, 11, 13, 14} consists of the values
below 15 outside 3ℕ ∪ 4ℕ, which occur finitely often under W_2.
- **Proposition 1** (μ(2p) ∈ {2, 3}; outputs 6, 8, optionally 9; so 8 recurs): CORRECT.
- **Proposition 2** (μ(p²) ∈ {2, 4, 5} with the listed patterns): CORRECT. The key input is that each emitter outputs
  p before p².
- **Lemma 3, Corollaries 4 and 5** (μ(pq) ∈ {2, 3, 6}; for fixed p and almost all q, μ(pq) ∈ {2, 3} with outputs 6, 8,
  optionally 9): CORRECT.
- **Lemma 6**: CORRECT.
- **Brute-force check (mine)** of Lemma 3, Lemma 6 and the arrays of Propositions 1 and 2: all nondecreasing arrays,
  up to length 12–14, avoiding the forbidden outputs. It reproduces exactly the arrays of Lemma 3
  ((3,4), (0,2,4), (0,4,4), (1,2,4), (1,4,4), (3,4,4), (0,0,1,2,2,4); only (3,4) when 9 is also forbidden), finds no
  counterexample to Lemma 6, and gives exactly the patterns of Propositions 1 and 2.
- **Theorem 7** (9 recurs under W_2): CORRECT.
  - If μ(p²) = 4, the emitter occurrences of p³ have s ≥ 4, and the later one has s = 6, which contradicts Lemma 6.
  - So μ(p²) = 2. Then Lemma 3 forces μ(p³) = 2 with C(p) = 2, C(p²) = 1 at the first p³.
  - Then p⁴ again contradicts Lemma 6.
  - All occurrences are late if p is large.
- **Theorem 8** (C_N(4) = O(√C_N(3)), and (15)): CORRECT.
  - Steps 1–2 are the A384336 versions of (26), (27), (29); the semiprime all-completed output is 3 + 2 + 2 = 7.
  - Step 3: a prime p ∈ (δV, V] with μ(p²) = 2 has its first p² before its second p. That first p² must come from 3,
    because 4's p² follows 4's p, which is the second p. Hence U + 2 ≥ p² > δ²V².
- The unconditional corollary "5 ∈ ℛ or {6, 8, 9} ⊆ ℛ" follows.

## 9. ANS-008 §2–§4 (A384336 rate bounds under W_2) — CORRECT

- **Proposition 1** (a late successor 3 ⟺ a first visit with no earlier visited proper divisor > 1; the predecessor
  is odd): CORRECT.
- **Proposition 2** (at a late fresh-composite time, a(t) > (U_t + 2)²): CORRECT.
- **(6).** "a(t) ≤ t − 2 for t ≥ 3" is CORRECT in ANS-008's one-based indexing: a(t) counts indices k ≤ t − 2.
  [Corrected after ANS-010 §6: my first version tested the claim in the zero-based indexing and wrongly called it
  false at t = 5, 6.]
- **(7)–(12)** (U_N = P_N + F_N + O(1), F_N ≤ √N + O(1), and under W_2 U_N ≤ √N + O(√N/log N), V_N = O(N^{1/4})):
  CORRECT. They use Theorem 8 of ANS-007 to show that large primes first occur after 3.
- **§4** (general W_r: (14), and the limitation): CORRECT as stated. It claims nothing beyond (14).
- **§5**: see §10.

## 10. ANS-008 §5 (W_2: where the remaining terms go) — CORRECT

- **Proposition 3** (max_{Ω(x)≤k} C_N(x) = O_k(U log^{k−1} U)): CORRECT.
  - (17): under W_2, a source x ∉ {3, 4} never outputs a large prime. At its last visit by N its successor is
    ≥ C_N(x). By the Slot Lemma (Lean form: targets ≥ 5 suffice), the large primes up to C_N(x) number at most B_N(x).
  - (18) follows from Chebyshev's lower bound.
  - The induction is valid because the divisors 3 and 4 have counts U and V = O(√U) ≤ U.
- **Proposition 4** (Ω of the predecessors of fresh composites → ∞): CORRECT.
  - With Ω(y) ≤ k, Proposition 3 bounds the successor by O_k(U log^{k−1} U).
  - This contradicts a(t) > (U_t + 2)² for large U.
- **Proposition 5** (values outside 3ℕ ∪ 4ℕ with Ω ≤ k have uniformly bounded lifetime multiplicity) and (21):
  CORRECT. Divisors of such values are again outside 3ℕ ∪ 4ℕ, and the base case uses W_2 for the primes ≠ 3. The
  density-zero argument with z^{ω_F(n) − k} is standard and correct.
- **§5.4**:
  - The table agrees with Propositions 1–2 and Lemma 3 of ANS-007.
  - The successor formulas for 3p and 4p are right: 2 + U + C(p) + C(3p), and 4 + V + C(p) + C(2p) + C(4p).
  - The remark that a late term larger than U_t + 2 is composite and not emitted is right, because large primes are
    first emitted by 3.
  - The final aggregate estimate is a remark, not a claim.

## 11. Does the parent argument reach W_3 (i.e. "6 occurs infinitely often")? — not directly

**Consequence now in Lean.** Since 3 and 5 recur and both are primes, every large prime occurs twice, and its second
visit outputs 4. So **4 occurs infinitely often in A124056** (`FactorCounting.Parent.four_infinite`,
`lean/Landing/PFour.lean`).

**Assume 6 occurs finitely often.** The fourth visit of a prime outputs 6, so W_3 holds. The emitters 3, 4 and 5 each
output every large prime, so every large prime occurs exactly three times, and 7 occurs finitely often.

The pieces then behave as follows:
- The j-th occurrence of 2p outputs 3 + j + c_j with c_j ∈ [0, 3]. Excluding 6 and 7 forces c_1 ∈ {0, 1} (output 4
  or 5) and c_2 ∈ {0, 3}. So the first 2p no longer has to precede p.
- More importantly, the semiprime step (29) breaks. The first occurrence of pq after both primes are complete outputs
  3 + 3 + 3 = 9, and 9 = 3² is not excluded by W_3. So the first pq need not precede completion.
- The counting (25)–(29) therefore has no analogue unless one also proves that 9 occurs finitely often under W_3, or
  finds another all-completed product whose output is forbidden. Neither follows from the present tools.

For W_2 the all-completed output was 7, which is a prime and hence an emitter if it recurs. For W_3 it is 9, which
need not be an emitter. Whether the all-completed value is a prime is the obstacle.
