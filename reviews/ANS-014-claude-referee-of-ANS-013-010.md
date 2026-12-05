> **Public-export note.** This report was written by Claude (an AI system made by Anthropic), not a human. File
> names refer to this folder.

# Referee report on ANS-013 (A124056: the obstruction at 7) and ANS-010 (A384336 under W_2)

Referee: Claude (Anthropic). Date: 2026-12-05.

Labels:
- **CORRECT**: every step re-derived.
- **GAP**: a step not justified as written.
- **WRONG**: false as written.
- **Lean**: machine-checked; axioms only propext, Classical.choice, Quot.sound.

## Summary

| Item | Verdict |
|---|---|
| ANS-013 §1 (setup; F(n) ≤ n for n ≥ 1) | **CORRECT** |
| ANS-013 §2, Proposition 1 (prime crossings, unconditional) | **CORRECT; Lean** (`FactorCounting.Parent.prime_crossing`); also checked numerically |
| ANS-013 §2, Corollary 2 (D_N(x) = O(U ℓ^k), unconditional) | **CORRECT** |
| ANS-013 §3–§7 (under μ(7) < ∞ or W_r) | **CORRECT** (§4) |
| ANS-013 §8, Proposition 7, Theorem 8, Proposition 9 (unconditional) | **CORRECT** |
| ANS-010 §1–§2 (A384336 under W_2: V_N ∼ √U_N) | **CORRECT** (§5) |
| ANS-010 §3–§5 | **not refereed** |

## 1. ANS-013 §1

- (2), F(n) ≤ n for n ≥ 1, is right: F(n) counts a subset of the indices 0, …, n−1. This closes the minor point I
  raised in ANS-012 §2.
- μ(1) = 2 and μ(2) = 1.
- The k-th visit of an odd prime outputs k + 2, and the k-th visit of 4 outputs k + 3.
- Emitter outputs are D_n(e) + c_e eventually.

## 2. ANS-013 §2

**Proposition 1** (for every x, π(A_N(x)) ≤ Σ_{d|x, d<x} D_N(d) + D_{N+2}(3), where A_N(x) = Σ_{d|x} D_N(d)) —
CORRECT.
- A_N(x) starts at 0 and moves by unit steps exactly at terms dividing x. So each prime p ≤ A_N(x) is reached at a
  unique time t ≤ N with F(t) | x.
- If F(t) is a proper divisor of x, charge p to the time t.
- If F(t) = x, then F(t+1) = A_t(x) = p, so p occurs by time N + 1. Its first occurrence is followed by 3 by time
  N + 2. This also holds for p = 2, whose only occurrence is at index 2, with F(3) = 3.
- Both chargings are injective.

**Lean.** `FactorCounting.Parent.prime_crossing (x N : ℕ)` (`lean/Landing/PCross.lean`) states:

    Nat.primeCounting (D N x) ≤ #{j ≤ N : F j ∣ x ∧ F j ≠ x} + occ (N + 2) 3

Here `D N x` is A_N(x), and the first term counts the occurrences of proper divisors of x. The auxiliary lemma
`first_prime_three` shows that the first occurrence of any prime, including 2, is followed by 3.

**Numerical check (mine).** For every x = 1, …, 60 and every N < 20,000, I evaluated both sides of (4) exactly:
1,200,000 checks, 0 violations. For example, at N = 19,999 the two sides are 52 ≤ 239 for x = 3, 46 ≤ 240 for
x = 4, and 133 ≤ 859 for x = 12.

**Corollary 2** (D_N(x) = O_x(U_N ℓ_N^{k_x}), and (6), (7)) — CORRECT.
- The inversion π(y) ≤ H ⇒ y = O((H+1) log(H+2)) follows from Chebyshev's lower bound.
- The induction on x uses D_N(x) ≤ A_N(x), and every proper divisor is smaller than x.
- The exponents in (6) check out:
  - 4, 5, 6, 7 and 9 have proper-divisor sums O(U);
  - 8 has proper-divisor sum 3 + D(4), and 10 has 3 + D(5), both O(U ℓ);
  - so 8 and 10 get ℓ².

Lean covers Proposition 1 itself. The Chebyshev inversion of Corollary 2 is not formalized; in the form above,
Proposition 1 already gives the bounds for x = 4, 5, 6 directly in terms of π.

## 3. ANS-013 §8 — CORRECT

- **Proposition 7.** A divisibility-minimal recurring divisor of a recurring value is an emitter. (1 and 2 are not
  recurring.)
- **Theorem 8.** The six conditions are equivalent.
  - (27): h emitters ⇒ 3, …, h + 2 recur.
  - 1 ⇒ 2 ⇒ 3 ⇒ 4 hold.
  - 4 ⇒ 1, 5: from (27).
  - 5 ⇒ 1: the (m−2)-th prime visits output m.
  - 1 ⇒ 6 holds, since ℛ ⊇ [3, ∞).
  - 6 ⇒ 4: with finitely many emitters and q their lcm, no n ≡ 1 (mod q) is divisible by an emitter, so by (26) the
    upper density is ≤ 1 − 1/q.
- **Proposition 9.** If μ(7) < ∞, then W_4 holds and there are at most four emitters.
  - A fourth emitter e is not divisible by 3, 4 or 5, and e ∉ {7}, so e ≥ 11.
  - The multiples of 3, 4 or 5 have density 3/5.
  - For odd e, the new multiples have density (1/e)(2/3)(3/4)(4/5) = 2/(5e) ≤ 2/55, giving 7/11.
  - For e ≡ 2 (mod 4), e ≥ 14, the proportion is (1/2)(2/3)(4/5) = 4/15, giving 3/5 + 4/210 = 13/21 < 7/11.

## 4. ANS-013 §3–§7 (conditional) — CORRECT

- **Proposition 3.** If μ(7) < ∞, the emitters are {3, 4, 5} or {3, 4, 5, e} with e ≥ 11 and 3, 4, 5 ∤ e.
- **The forbidden-value table.**
  - For e = 11, the third occurrence of pq with both primes complete outputs 2 + 3 + 4 + 4 = 13, and 13 cannot
    recur (it would be a fifth emitter).
  - For e ≠ 11, the first occurrence with both primes complete outputs 2 + 1 + 4 + 4 = 11, and 11 cannot recur.
- **Theorem 4** (under W_4, at most O(√U ℓ) large primes are completed by time N). The argument works class by class:
  - for c = 3, the third occurrence of pq would output 11;
  - for c = 4, the first occurrence would output 11, or 13 at the third occurrence when e = 11;
  - so the first occurrence precedes completion and outputs ≤ 2c + 2 ≤ 10.
  - Hence C(C_3, 2) + C(C_4, 2) ≤ Σ_{x=3}^{10} D_{N+1}(x) = O(U ℓ²), by Corollary 2.
  - Mixed pairs are not needed.
- **Theorem 5** (in the saturated case, D_N(e) = O(√U ℓ⁴)).
  - Primes ≤ min of the four counts are complete, so π(L) ≤ O(√U ℓ).
  - (17), (18) are the second and third prime visits, which output 4 and 5.
  - The logarithms are controlled by Corollary 2.
  - The conclusion T = min(U, H) = O(√U ℓ⁴) forces T = H eventually.
- **The local examples** (2p with counts (2, 3, 3, 3, 4) → 6, 8, 9, 10, 12; p² with (1, 2, 3, 4) → 4, 6, 8, 10; pq
  with s = (2, 4, 5, 6, 8) → 5, 8, 10, 12, 15) are computed correctly from the successor formulas 3 + j + c,
  2 + j + c and 2 + j + s. They are correctly labeled as local histories, not sequences.
- **§6** ((22), (23)) follows from Theorem 4.
- **§7, Theorem 6** (general completion criterion): the j_c-th visit (j_c ≤ h) would output 2 + 2c + j_c. The bound
  (25) follows as in Theorem 4.
  - The budget table and the six-emitter pattern {3, 4, 5, 7, 17, 19} covering 15, …, 20 are right.

## 5. ANS-010 §1–§2 (A384336 under W_2) — CORRECT

- **Inputs.** The granted inputs are the results of ANS-005, ANS-007 and ANS-008, all refereed earlier (ANS-006,
  ANS-009).
- **(5), A(p²) < B(p) for ordinary primes.** The first p² has count of p equal to 1, so it comes before the second
  occurrence of p. It cannot come from 4, whose p² follows its own p = B(p).
- **Proposition 1** (C(R, 2) ≤ X + O(√X), for the primes in (V + 4, X], X = ⌊√U⌋).
  - These primes have had their first occurrence by time N but not their second.
  - pq ≤ U has had its first occurrence, which outputs 3 + C(p) + C(q) ∈ {3, 4, 5}. 5 is excluded at late times.
  - So the first pq precedes one of the first occurrences A(p), A(q), and both of those are ≤ T_X + 1.
  - The count is at most C_{T_X+1}(3) + C_{T_X+1}(4) = X + O(√X).
- **Proposition 2.** Every prime p ≤ V + 4 has had B(p) by time N + 1. If p is ordinary, then p² ≤ U + 2. So the
  primes in (√(U+2), V+4] are exceptional, and there are O(√V) of them.
- **Theorem 3** (π(V) = π(√U) + O(U^{1/4}), and V ∼ √U).
  - (10) combines the two propositions.
  - (11) uses the prime number theorem, a published theorem. Chebyshev alone would give only V ≍ √U.

## 6. Not refereed

ANS-010 §3–§5 (the source-profile table, the 4-accounting, Theorem 7, backward chains, mass balance) were not read
line by line in this round.

## 7. Criticisms of our own earlier reports, accepted

ANS-010 §6 and ANS-013 §9 audit statements from our reports ANS-009 and ANS-012. I checked each one.

- **ANS-010 on ANS-009 §9.** "a(t) ≤ t − 2 for t ≥ 3" holds in ANS-008's one-based indexing. I had tested it in the
  zero-based indexing and wrongly called it false at t = 5, 6. **Accepted**; ANS-009 is corrected.
- **ANS-010 on ANS-009 §7.** An ordinary square p² outputs 4 at its first occurrence under W_2. So "2p, 4p, p² all have
  successors ≥ 5 at first occurrence" and "only second square visits supply 4" were wrong. **Accepted**; ANS-009 §7
  and notes/10 §3 are corrected.
  - The conclusion of §7 stands: the p² source gives V ≳ π(√U), consistent with V ∼ √U, not the parent's
    V ≳ π(U).
- **ANS-013 on ANS-012 §9.** "11 does not recur ⇒ W_4 unsaturated" ignored other possible fourth emitters such as 14
  or 49. **Accepted**; ANS-012 §9 is corrected.
- **ANS-013 on ANS-012 §9, second point.** "A fourth emitter or control of non-emitter prime outputs is needed" is too
  narrow, because Theorem 4 bounds completed primes in both cases. **Accepted** as a sharpening.
- **ANS-013 on ANS-011 (2).** It supplies the proof of F(n) ≤ n. **Accepted.**
