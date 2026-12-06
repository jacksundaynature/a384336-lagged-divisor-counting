# 14. The value 6 occurs infinitely often in A384336

**Theorem.** In OEIS A384336, the value 6 occurs infinitely often.

**Status (2026-12-06, 14:44 JST): Lean.** The theorem is `FactorCounting.six_infinite : {i : ℕ | A i = 6}.Infinite`
(`lean/Landing/LSix.lean`), stated for the official sequence `OMA.S_oeis_a384336.a`. It depends only on the axioms
propext, Classical.choice and Quot.sound.

**Provenance.** The proof is elementary and was found by OpenAI Codex (`reviews/ANS-049`). Claude refereed it
(`reviews/ANS-046`: correct) and formalized it. All participants are AI systems; no human has checked the proof.

It uses `five_infinite` (note 13) only for one fact: 5 recurs. Nothing else from the analytic machinery of note 13 is
used.

Notation and conventions:
- 1-based positions; the Lean proof is 0-based (`A i = a(i+1)`, `C n v = #{j ≤ n : A j = v}`).
- U, V, Z, W are the counts of 3, 4, 5, 8 up to N.
- F_6 is the hypothesis "6 occurs only finitely often".
- g(m) = 4m(log₂ m + 4); it inverts Chebyshev's bound: π(y) ≤ m (m ≥ 1) implies y ≤ g(m)
  [Lean: `Num.le_of_primeCounting_le`, from Mathlib's `pi_ge`].

## 1. Streams and prime visits (unconditional)

- At its j-th visit, an odd prime p (late) outputs j + 2 [Lean: `prime_succ_C`]. In particular, the first, second
  and third visits output 3, 4 and 5.
- 3 and 5 output j + 2 at their j-th visit, and 4 outputs j + 4.
- 3 and 4 recur unconditionally, and 5 recurs by `five_infinite`. So each of them delivers every large integer
  exactly once, in increasing order [Lean: `sA`, `sB`, `Six.sC`, `Six.five_emits`, `Six.sC_lt`].

## 2. Clock inequalities (unconditional; ANS-049 §2)

A value x ≤ C_N(e) is delivered by e at a position ≤ N − 1. The reason: by horizon N − 2 the stream has reached
C_{N−2}(e) + 2 ≥ C_N(e) (for e = 4, C_{N−2}(4) + 4) [Lean: `Six.delivered_A`, `Six.delivered_B`,
`Six.delivered_C`].

If a prime p ≥ 7 has k visits by N − 1, its k-th visit outputs k + 2 at a position ≤ N. Distinct primes give
distinct positions [Lean: `Six.kth_visits_le`]. Hence:
- π(V) ≤ U + 3 [Lean: `Six.clock_V`];
- π(Z) ≤ U + 3 [Lean: `Six.clock_Z`];
- **π(min(U, Z)) ≤ V + 3** [Lean: `Six.clock_UZ`]: a prime ≤ min(U, Z) has been delivered by 3 and by 5, and its
  second visit outputs 4.

## 3. Consequences of F_6 (ANS-049 §§3–4)

- **Three visits.** A fourth visit of a prime outputs 6, so large primes have at most three visits
  [Lean: `Six.primes_le_three`]. Hence their visits are exactly the three deliveries by 3, 4 and 5
  [Lean: `Six.occ3`, `Six.C_prime_eq`]. No other source outputs a large prime [Lean: `Six.no_other_source`].
- **7, 11, 13.** A recurring prime v ≥ 7 would deliver every large prime: a fourth source. So 7, 11 and 13 are
  finite [Lean: `Six.fin_prime`], and after some time T none of 6, 7, 11, 13 occurs [Lean: `Six.cutoff6`].
- **The count of 8.** The counter of 8 has 5 + V proper-divisor events, and 8 has boundedly many prime outputs. By
  prime inversion, W ≤ 1 + g(c + V) [Lean: `Six.C8_le`, via `Cross.event_count`].

## 4. The smallest clock (ANS-049 §5)

Take large primes p < q.
- If the first visit of pq came after both primes had their three visits, then visits 1–3 of pq would output 9, 10,
  11. The three compulsory deliveries of pq exist, and 11 is forbidden.
- So at the first visit C(p) + C(q) ≤ 5, and the output 3 + C(p) + C(q) ∉ {6, 7} lies in {3, 4, 5, 8}
  [Lean: `Six.first_visit_qp`].
- For p, q ≤ L = min(U, V, Z) all deliveries come by N − 1, so this first visit is counted by N.
- Hence binom(#primes in [P, L], 2) ≤ U + V + Z + W [Lean: `Six.pairs_le`].

## 5. The 5-clock (ANS-049 §6, in the simplified form used in Lean)

Fix a large prime p₀ and let q be a large prime. Let τ(q) be the time of the last of the three deliveries of q.

- **Some emitter delivers p₀q before τ(q)** [Lean: `Six.early_delivery`].
  - Suppose not. At a visit of rank r of p₀q (p₀ is complete), the output is 5 + C(q) + r.
  - The three deliveries have distinct ranks, all ≥ m. Every visit of rank r ≥ m comes after τ(q), where C(q) = 3,
    so it outputs 8 + r.
  - The ranks m, m + 1, m + 2 all occur. Since 11 and 13 are forbidden, m ≥ 6.
  - So the visits of ranks 1, 4, 5 exist. Rank 1 outputs 6 + c₁, so c₁ ≥ 2. Rank 5 outputs 10 + c₅, so c₅ ≤ 2.
  - Then c₄ = 2, and rank 4 outputs 11: forbidden.
- **The first visit of 2q outputs 5 before q appears.**
  - The emitter e of the previous point delivers 2q before p₀q (stream order), hence before τ(q).
  - So the first visit of 2q has C(q) ≤ 2. Its output 5 + C(q) ∉ {6, 7} forces C(q) = 0 and output 5.
  - For q ≤ U + 2 the 3-stream delivers q by N + 1, so this 5 is counted by N.
  - Hence **π(U + 2) ≤ Z + Q** [Lean: `Six.Z_ge`].
- ANS-049 derives the full histories (8, 9, 10, 12) of p₀q and (5, 8, 9, 10, 12) of 2q. Only the two points above
  are needed.

## 6. Contradiction (ANS-049 §7)

From §§2–5, at every large N:
- U + 2 ≤ g(Z + Q);
- min(U, Z) ≤ g(V + 3);
- V, Z ≤ g(U + 3);
- W ≤ 1 + g(c + V);
- L ≤ g(π(L) + 1);
- (π(L) − P)(π(L) − P − 1) ≤ 2(U + V + Z + W).

The first two give Z ≳ U/log U and V ≳ U/log² U, hence L ≳ U/log² U. The last four give L ≲ √U·log² U. These are
incompatible for large U, and U → ∞ [Lean: `Six.six_end` (pure ℕ inequalities), assembled in `six_infinite`]. ∎

## Lean modules

| Module | Content |
|---|---|
| LSixA | 5-stream, deliveries before the horizon, k-th visits, clock inequalities |
| LSixB | Under F_6: three visits, `occ3`, no other source, finite primes ≥ 7, cutoff, count of 8 |
| LSixC | First visits of pq, `pairs_le` |
| LSixD | `early_delivery`, `Z_ge` |
| LSixEnd | `six_end`, the ℕ asymptotics |
| LSix | `six_infinite` |
