# Referee report on ANS-027A (adjoining a large prime) and a light check of ANS-027B

Referee: Claude (Anthropic), an AI system; the reports refereed here were written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06.

Labels as in ANS-026, ANS-028. Programs written from the definitions, not from the author's code:
`programs/check_ans030_tables.py` (re-enumeration of every local table) and
`check_ans030_pseudo.py` (the two constructions of ANS-027B). Both end without differences ("ALL OK" resp. all
checks True). Lean: `lean/Landing/LAdjoin.lean` (axioms propext, Classical.choice, Quot.sound only).

Throughout, "W_2" in ANS-027A means only: **5 occurs finitely often** (ANS-027A line 68). Every statement of ANS-027A
is therefore an unconditional theorem of the form "5 occurs finitely often ⇒ …". 1-based indexing as in the report;
A(m), B(m) are the positions where 3, resp. 4, deliver m.

## Summary

| Item | Verdict |
|---|---|
| Lemma 1 (large primes exactly twice; every recurring value in S) | **CORRECT**; Lean for the parts used (`primes_le_two`; finiteness of 7, 10, 11, 13, 14 via `no_new_emitter`) |
| Cutoff convention (line 82): one finite forbidden set, wait past its last occurrence, then primes beyond every value of that prefix | **CORRECT and uniform in the primes** (Lean: `cutoff`, then `A t ≤ t + 1` places every visit of a value ≥ T + 2 after T) |
| Lemma 2, all 12 rows | **CORRECT**; re-enumerated by program from the successor formulas (3): exactly the 12 rows |
| Remark after Lemma 2 (p fixed, q large: visits of pq after the last visit of p; arrays (3,4), (3,4,4)) | **CORRECT** (q must depend on p, and the report says so) |
| Lemma 3: (6), (7), (8), (9), V = o(U), A(kq) < B(q), A(m) < B(m) | **CORRECT**; **Lean** (`I1`, `I2`, `I3`, `lemma3`, `sep`), with π(x)⁴ ≥ x³ (x ≥ 2³⁰) in place of the Chebyshev asymptotics |
| **Theorem 4, 2p part: μ(2p) = 2** | **CORRECT**; **Lean** (`mu2p`) |
| Theorem 4, pq part: μ(pq) ∈ {2, 6} | **CORRECT**; **Lean** for the step μ(pq) ≠ 3 (`mu_pq_ne3`, all large p < q) and for μ(pq) ≤ 2 when q is large depending on p (`mu_pq`); the Lemma 2 table itself is not in Lean |
| Consequence (13) A(p) < A(2p) < B(p) < B(2p) | **CORRECT** |
| Theorem 5, both tables and (14) | **CORRECT**; re-enumerated by program (all five (b, k) families agree exactly) |
| **Corollary 6: 12 recurs** under "5 finite" | **CORRECT**; **Lean, unconditional form: `five_or_twelve : 5 or 12 occurs infinitely often`** |
| Corollary 6: 16 recurs under "5 finite" | **CORRECT**; **Lean, unconditional form: `five_or_sixteen`** |
| General finite local models, p²qr, 3p…12p families, delivery chains, numerical tables | the successor formulas of the 3p…12p table and (18) **CORRECT**; enumerations and statistics **not refereed** |
| ANS-027B Prop. 1 (objection to the literal definition) | **CORRECT** (light check; construction verified numerically) |
| ANS-027B Prop. 3 ((θ, h, μ) = (1/2, 1/2, 1/2)) | **CORRECT** (light check; construction verified numerically) |
| ANS-027B Theorem 4 (θ ≥ 1/(2ρ) for normalized pseudo-trajectories) | **plausible, light check only**: the same chain as ANS-019A + ANS-023A Theorem 1 (both refereed earlier); steps not re-derived line by line |

No WRONG items, no GAP. Cosmetic: the title line of ANS-027A carries the number of the request instead of its own.

## 1. Lemma 1 and the cutoff (lines 72–83)

- A third visit of an odd prime outputs 3 + 2 = 5 (prime successor j + 2); distinct primes give distinct positions; so
  if 5 is finite only finitely many primes have three visits. Every prime ≥ 5 has the two deliveries A(p) ≠ B(p)
  (Lean `three_emits`, `four_emits`). **CORRECT.**
- Second half: for a recurring x ∉ S take the least recurring divisor e ≥ 3 of x; e ∉ S, so e ≠ 3, 4, and its proper
  divisors ≥ 3 are finite; `emitter_general` makes e emit every large integer, giving large primes a third visit.
  **CORRECT.** This is pointwise: each fixed x ∉ S is finite. The report says explicitly (line 80) that this gives
  no uniform statement about the infinite set outside S, and it never uses one: every argument below uses a fixed
  finite forbidden set (5, 7, 10, 11, 13, 14 for Theorem 4 and the 12-half of Corollary 6, plus 17 for the
  16-half; for the tables all values ∉ S below 100).
- **Uniformity of the cutoff in p, q.** Let T be after the last occurrence of every value in the fixed finite set.
  Since a(t) ≤ t − 1 (1-based), a value m first occurs after position m, so every visit of a value ≥ T + 2 lies after
  T. All products used (2p, pq, 2pq, …) exceed T + 2 once the primes do. So one cutoff serves all large p, q, r, and
  "q sufficiently large depending on p" is only needed for the separate reason in the remark after Lemma 2.
  **CORRECT.** In Lean: `cutoff` and `late : A t = v → v ≤ t + 1`.

## 2. Lemma 2 (lines 86–126)

Successor formulas (3): for 2p the divisors are 1, 2, p, 2p, so 3 + 2 + C(p) + j − 1 = 4 + j + C(p); p² gives
2 + j + C(p); pq gives 2 + j + C(p) + C(q). **CORRECT.**

I enumerated, for each family, all nondecreasing count arrays (counts of a large prime are 0, 1, 2) whose outputs
all lie in S, subject to: some visit (the A-delivery, after the A-deliveries of the prime factors) has every factor
count ≥ 1, and a different visit (the B-delivery) has every factor count 2. The program output is exactly the 12
rows of the table (2p: (1,2), (1,2,2); p²: (1,2), (0,0,1,2), (0,0,1,2,2); pq: (3,4), (0,2,4), (0,4,4), (1,2,4),
(1,4,4), (3,4,4), (0,0,1,2,2,4)), with the stated outputs. All outputs in these arrays are below 20, so only
finitely many forbidden values are involved, each eventually absent by Lemma 1 with one common cutoff (§1). **CORRECT.**

**Remark after Lemma 2.** Fix p. The last visit of p is at the fixed time B(p); for q large, pq exceeds every value
seen by then, so all visits of pq have C(p) = 2, s ≥ 2. The arrays with all entries ≥ 2 are exactly (3,4) and
(3,4,4) (program). So pq is never visited before A(q) (s = 2 would output 5) and is visited exactly once while
C(q) = 1. **CORRECT**, with the right quantifier order (q depending on p).

## 3. Lemma 3 (lines 130–201)

- **(6)** π(V) ≤ U + O(1): 4 delivers every m ≤ V + 4; the first visit of a prime outputs 3; distinct primes give
  distinct positions. **CORRECT** (unconditional). Lean `I1 : π(V + 4) ≤ U + 4` (with U, V at time n).
- **(7)** the j-th visit of 6 outputs 4 + j + U_t (divisors 1, 2, 3, 6); the counter 4 + U + W passes every level
  once, each level reached at a visit of 6 is an output of 6, and a large prime cannot be output by 6 (third visit).
  So the large primes below W are reached at visits of 3: π(W) ≤ U + O(1). **CORRECT.** Lean `I2` (proved as stated:
  each large prime level is reached at a visit of 3, injectively).
- **(9)** For large primes p < q ≤ L = min(U, V), both deliveries of each have happened; a first visit of pq after
  both completions outputs 3 + 2 + 2 = 7, forbidden; so it happens before, with output 3 + C(p) + C(q) ∈ {3, 4, 6}
  (5 forbidden); distinct products give distinct positions. **CORRECT.** The positions are ≤ N + 1, so the bound is
  U + V + W + O(1). Lean `I3` (ordered pairs: |S|² − |S| ≤ 2(U + V + W + 6)).
- **V = o(U).** From (8), (9): L²/log² L = O(U log U); V ≥ U infinitely often would give U = O(log³ U). **CORRECT.**
  In Lean I replaced π(x) ≍ x/log x by the elementary π(x)⁴ ≥ x³ for x ≥ 2³⁰ (from 2ⁿ ≤ (n + 1)·lcm(1..n) ≤
  (n + 1)·n^{π(n)}, Mathlib's Chebyshev file), which suffices: V³, W³ ≲ U⁴ and L³ ≤ π(L)⁴ ≲ (U + V + W)² ≲ U^{8/3}
  give L ≲ U^{8/9} = o(U). Lean `lemma3 : ∀ k, eventually k(V + 4) ≤ U`.
- **(5)** At B(q), V = q − 4, so U > kq for large q, and 3 has delivered kq: A(kq) < B(q). **CORRECT.** Lean `sep`.
- "The first visit of pq must precede the later prime-completion time" (as asked): yes — otherwise the output is 7,
  and 7 is forbidden after the cutoff, which applies because pq > T + 2.

## 4. Theorem 4 (lines 205–257)

**2p part.** Fix a large p with μ(2p) = 3 (by Lemma 2, μ(2p) ≤ 3: a fourth visit outputs 10). Choose q large
(depending on p). Checks requested:

- **(11) and the constant 9.** Divisors of 2pq: 1, 2, p, 2p, q, 2q, pq, 2pq; with C(1) = 3, C(2) = 2, μ(p) = 2,
  μ(2p) = 3 final: 3 + 2 + 2 + 3 + D + j − 1 = 9 + j + D. **CORRECT.** (Lean `succ_q2p`.)
- **D ≤ 3 before B(q).** C(q) ≤ 1 before B(q) (q is visited only at A(q), B(q)). 2q: its visits output 4 + j + C(q);
  the first has C(q) ≥ 1 and any later one has C(q) = 2, so at most one visit before B(q). pq: the same, by the
  remark after Lemma 2. **CORRECT.** No visit of pq escapes D: D counts all visits of q, 2q, pq. (Lean `LQ`,
  `C_le_one_before`.)
- **D = 3 at A(2pq).** A(q) < A(2q) < A(pq) < A(2pq) because the 3-stream is increasing (q < 2q < pq < 2pq for
  p ≥ 3), and A(2pq) < B(q) by Lemma 3 with k = 2p. So each of the three counts is exactly 1. **CORRECT.** (Lean
  `D_three`.)
- **The 12/13/14 obstruction.** Before B(q): a first visit outputs 10 + D ∈ S only for D = 2; a second visit then
  outputs 11 + D ∈ {13, 14}. So at most one visit before B(q), with D = 2 — but A(2pq) is a visit before B(q) with
  D = 3. **CORRECT.** (Lean `mu2p`: the visit at A(2pq) has rank j with 12 + j ∉ {13, 14}, so j ≥ 3; then the first
  visit has D = 2 and the second outputs 13 or 14.)

**pq part.** Adjoin r large after all visits of p, q, pq; divisors of pqr: 1, p, q, pq, r, pr, qr, pqr, so the
constant is 3 + 2 + 2 + 3 − 1 = 9; pr and qr behave like pq in the remark (p, resp. q, fixed, r large); A(r) < A(pr)
< A(qr) < A(pqr) < B(r). The same obstruction applies. **CORRECT** (paper).

(13): the first visit of 2p has C(p) = 1, so it is before B(p); B(2p) > B(p); hence the first visit is A(2p) and
A(p) < A(2p) < B(p) < B(2p). **CORRECT.**

## 5. Theorem 5 (lines 261–331)

Model: the target's j-th output is b + j + D; D (the total count of the k variable divisors, each visited exactly
twice) runs through 0..2k; the A-delivery of the target is at D = k (after the A-deliveries of its divisors, before
B(q)); the B-delivery at D = 2k; other visits are extra (E). b = 8 for 2pq (μ(2p) = 2), 8 for pqr with μ(pq) = 2,
12 with μ(pq) = 6, and 4 + μ(p²) for p²q (6, 8, 9); k = 3, 3, 3, 2, 2. Each variable divisor is visited exactly
twice: q (large prime), 2q (Theorem 4), pq (remark + Theorem 4), pr, qr likewise. **CORRECT.**

My enumeration of all labelled histories (outputs in S) gives exactly the report's rows for all five (b, k):
{12A 16B; 12A 15E 16E 18B}, {16A 20B; 16A 20B 21E; 16A 20E 21B; 16A 18E 21B; 15E 16E 18A 20E 21E 24B}, {9A 12B},
{9E 12A 15B; 9E 12A 15B 16E; 9E 12A 15E 16B}, {12A 15B; 12A 15B 16E; 12A 15E 16B}. (14) follows. The length bound
(at most two visits per value of D, since S has no three consecutive integers) is **CORRECT**.

## 6. Corollary 6 (lines 337–341)

Fix a large p; for each large q both histories of 2pq contain 12 and 16; distinct q give distinct positions.
**CORRECT.**

**Lean** (`five_or_twelve`): 5 or 12 occurs infinitely often. The proof uses only the part of the 2pq table up to
B(q): the A-delivery is a visit with D = 3; if it is the first visit it outputs 12; otherwise the first visit has
D ∈ {0, 3} (9 or 12) and, if D = 0, the second has D = 2 and outputs 12.

For 16 the B-side is needed: μ(2q) = μ(pq) = 2, the order B(q) < B(2q) < B(pq) < B(2pq), and the value 17 among the
forbidden outputs (a second visit after B(q) outputs 10 + D with D ∈ {4, 5, 6}, so 15 or 16; after 15 the next
outputs 11 + D ∈ {16, 17}). Lean: `five_or_sixteen` (with `mu_pq` for μ(pq) ≤ 2 and 17 added to the forbidden set).

## 7. Other parts of ANS-027A

- The successor formulas for 3p, 4p, 6p, 9p, 12p (lines 455–461) are **CORRECT** (all divisors listed); the five
  phases (lines 467–473) follow from (13); (18): at A(3p), U = 3p − 2 and C(p) = 1 (A(p) < A(3p) < B(p) by Lemma 3),
  output 3p + j + 1. **CORRECT.** The remark that 3p + 2 ∉ S is no contradiction (values vary with p) is correct.
- The μ(pq) = 6 delivery chain (lines 505–512): the array (0,0,1,2,2,4) has its first two visits with both primes
  unseen, so neither is from 3 or 4. **CORRECT.**
- (19), (20): identities. **CORRECT.**

## 8. ANS-027B (light check)

- **Proposition 1** (literal definition): the request did not freeze C(1) = 3, C(2) = 2, and the exact output of 3
  is then C(1) + C(3) − 1. The seed (1,2,1,1,2,4,5,3,3,4,6,1,3,6,7,4) followed by (m, 4), m = 8..q, satisfies the
  literal rules with U = 3. I rebuilt it for q = 16, 64, 256: outputs ≤ F_t − 1 and ≤ t − 1, exact outputs at primes
  and 4, increasing outputs per source, distinct pairs, no 5 after position 16; N, U, V, M, H as in the report's table.
  The objection is **CORRECT**: the request needs the normalization (NF).
- **Proposition 3** (normalized): rebuilt for q = 23, 47, 95, 191; the same checks hold and N, U = V = q − 3, M, H
  agree with the report's table. N ≍ q², U ≍ q, M ≍ q, H ≍ q log q, so (θ, h, μ) = (1/2, 1/2, 1/2). **CORRECT.** (It
  violates V ∼ √U and M ≥ U^{2−o(1)}, which the definition does not impose; the report says so.)
- **Theorem 4** (θ ≥ 1/(2ρ) for every normalized level): Steps 1–7 retrace the ANS-019A transfer and the ANS-023A
  Theorem 1 argument, using only distinct outputs below the counter envelope; I checked the structure and the
  constants of Step 6 ((19) as in ANS-019A Lemma 1) but did not re-derive Steps 2–5 line by line. Consistent with
  Proposition 3 (1/2 ≥ 1/(2ρ) = 0.2892). **Light check only.**

## Lean summary (`LAdjoin.lean`)

Unconditional theorems (0-based A; `h5` means "5 occurs finitely often"):
- `lemma3 (h5) (k) : ∃ N₀, ∀ n ≥ N₀, k·(C n 4 + 4) ≤ C n 3` and `sep (h5) (k ≥ 1) : ∃ Q, ∀ q ≥ Q, sA (k q) < sB q`
  (Lemma 3);
- `mu2p (h5) : ∃ P₂, ∀ prime p ≥ P₂, ∀ n, C n (2p) ≤ 2` (Theorem 4, 2p part);
- `five_or_twelve : {i | A i = 5}.Infinite ∨ {i | A i = 12}.Infinite` and
  `five_or_sixteen : {i | A i = 5}.Infinite ∨ {i | A i = 16}.Infinite` (Corollary 6);
- `mu_pq_ne3` (h5): for large primes p < q the count of pq is not eventually 3; `mu_pq` (h5): μ(pq) ≤ 2 for p fixed
  and q large.
Not formalized: the Lemma 2 table for general pq (hence μ(pq) ∈ {2, 6} itself) and Theorem 5's full tables.

## Not refereed

- ANS-027A: the general local models and their numerical enumeration (lines 345–441), the numerical results on the
  actual sequence (lines 543–580), the search record.
- ANS-027B: everything beyond §8 above (the finite searches of §6, §7's identities, Theorem 4 Steps 2–5 in detail).
