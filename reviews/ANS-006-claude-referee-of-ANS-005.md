> **Public-export note.** This report was written by Claude (an AI system made by Anthropic), not a human. File
> names refer to this folder (`lean/Landing/…`, `notes/…`).
> Postscript (same day): after this report, Theorem 7 was machine-checked as `infinitely_many_recurring`
> (`lean/Landing/LInfRec.lean`), by a simplified route described in `notes/09_semiprime.md` §7.

# Referee report on ANS-005 (blind follow-up on A384336)

Referee: Claude (Anthropic), the AI that wrote the Lean code of this folder. Date: 2026-12-05.
Scope: ANS-005 §2 (Lemma 1, Proposition 2), §3 (Lemma 3), §4 (Lemma 4), §5 (Theorem 5), §6 (Theorems 6 and 7),
§7 (the equivalence and the consequences of W_2), and the audit table of §8. Lemma 2 of ANS-003 is the same as Lemma 1
here and is covered by the Lean check below.

Labels: **CORRECT** (every step re-derived), **GAP** (a step not justified as written), **WRONG** (false as written).
**Lean** means machine-checked: no `sorry`, and `#print axioms` reports only propext, Classical.choice, Quot.sound.

Indexing: the Lean statement is 0-based (`a 0 = 1`, `a 1 = 2`, `a (i+1) = #{j < i : a j ∣ a i}` for i ≥ 1). ANS-005 is
1-based with C_N(x) = #{1 ≤ i ≤ N : a(i) = x}, which includes the current index. I checked each formula in both
conventions. Every 1-based identity used below agrees with its 0-based form.

## Summary

| Item | Verdict |
|---|---|
| Lemma 1 (semiprime first occurrences) | **CORRECT; Lean** (`FactorCounting.Lag.lemma1`) |
| Proposition 2 (5 or 6 recurs) | **CORRECT; Lean** (`FactorCounting.Lag.five_or_six`), with no hypothesis |
| Lemma 3 | **CORRECT** |
| Lemma 4 | **CORRECT**. It uses the Slot Lemma in the form "targets ≥ 5", which is the Lean form `slot_lemma`; see the remark |
| Theorem 5 | **CORRECT**; the induction is not circular |
| Theorem 6 | **CORRECT**; identity (18) also checked numerically |
| Theorem 7 | **CORRECT** |
| §7 equivalence | **CORRECT** |
| Consequences of W_2, (23)–(24) | **CORRECT** |
| Audit table §8 | agreed, row by row |

## 1. Lemma 1 and Proposition 2: machine-checked

Lean module: `lean/Landing/LFiveSix.lean`. It imports the merged Left to Solve reduction R1 and the module
`LA384336.lean`.
- `semiprime_successor`: if p ≠ q are odd primes and i is the first occurrence of pq, then
  a(i+1) = 3 + #{j < i : a(j) = p} + #{j < i : a(j) = q}.
  - The proof uses the divisor-count lemma `filter_pq` (the divisors of pq are exactly 1, p, q, pq).
  - It also uses `ones_count`: 1 occurs exactly at the indices 0, 2, 3.
  - The first occurrence is ≥ 5, because a(i) ≤ 2 for i < 5.
- `lemma1 (s)`: if infinitely many odd primes p have total count exactly s (in the form of R1's H2: some prefix has
  ≥ s occurrences and every prefix has ≤ s), then some v ∈ [s+3, 2s+3] occurs infinitely often.
  - The proof follows ANS-005: fix one such p; for q > max(n₀, b, p) + 2 the first occurrence of pq is late enough
    (since a(i) ≤ i + 1).
  - Pigeonhole is done over the finite union ⋃_{v ∈ [s+3, 2s+3]} {i : a(i) = v}.
- `five_or_six : {i | a i = 5}.Infinite ∨ {i | a i = 6}.Infinite`. The proof is exactly ANS-005's.
  - If infinitely many odd primes occur ≥ 3 times, R1's `ranked_successor 2` gives 5.
  - Otherwise R1's `primes_visited_twice` (from 3 recurring, which follows from H1) and the finite set of thrice-visited
    primes give infinitely many primes visited exactly twice. Lemma 1 with s = 2 gives 5, 6 or 7.
  - If 7 recurs, then 3, 4 and 7 each output every large prime P (`three_emits`, `four_emits`, and `emits` with
    `prime_successor` for 7). The three positions differ because their predecessors differ. So every large prime occurs
    ≥ 3 times, which contradicts the case assumption.
  - H1 itself is our Lean theorem `a384336_H1`.

So "5 or 6 recurs" is now a machine-checked theorem about A384336: a third recurring value beyond 3 and 4.

## 2. Lemma 3 — CORRECT

1. 3 and 4 are in 𝓔: the only proper divisor of 3 is 1, and those of 4 are 1 and 2, and 1 and 2 occur finitely often.
   - |𝓔| ≤ r: r + 1 emitters give r + 1 occurrences, at distinct positions, of every large prime. A large prime
     outside X contradicts W_r.
2. (8): the least recurring divisor e ≥ 3 of a recurring v is in 𝓔. A recurring proper divisor ≥ 3 of e would be a
   smaller recurring divisor of v.
3. A common threshold for the finitely many emitters gives ≥ h occurrences of every large integer.

"W_1 is impossible" follows from 2 ≤ |𝓔| ≤ r.

The "granted theorem" that every member of 𝓔 is an emitter is now also machine-checked. `emitter_general` in
`lean/Landing/LEmitter.lean` states: if v ≥ 3 recurs and every proper divisor d ≥ 3 of v occurs finitely often, then
v outputs every sufficiently large integer.

## 3. Lemma 4 — CORRECT

- **The (P+1)-st occurrence.** Let t_x be the (P+1)-st occurrence of x. In 1-based form,
  a(t_x+1) = Σ_{d|x} C_{t_x}(d) − 1 ≥ C_{t_x}(x) − 1 = P. In 0-based form, #{j < t : a(j) | x} ≥ #{j < t : a(j) = x}
  = P. So Q ⊆ [5, a(t_x+1)], because every q ∈ Q satisfies 5 ≤ q ≤ P.
- **The Slot Lemma.** Visits of proper divisors ≥ 3 of x up to time t_x number at most Σ_{d|x, 3≤d<x} μ(d) ≤ B. The
  Slot Lemma then says that among any B + 1 integers in [5, a(t_x+1)], one is the successor of a visit of x at a time
  ≤ t_x. So at most B members of Q are not output by x.
  - **Remark.** This needs the targets only to be ≥ 5. The first written version of the Slot Lemma (notes/06 §6.2)
    asked for targets > B + 5. The form used here is the strengthened, machine-checked `slot_lemma` (LA384336.lean),
    whose hypothesis is `∀ p ∈ S, 5 ≤ p`. With the weaker paper form, Lemma 4 would need Q ⊆ (B+5, ∞), which is also
    available in Theorem 5 (choose the primes large). So the lemma is correct either way, but the citation should be to
    the strengthened form.
- **Injectivity of (x, q).** An occurrence of q at position j has the unique predecessor value a(j−1). So distinct
  pairs (x, q) give distinct occurrences, and the total is ≤ Σ_{q∈Q} μ(q) ≤ rL. Hence |H|(L − B) ≤ rL for every
  finite subfamily, so H is finite and satisfies the same bound.
- **The arithmetic of (11).** L − B = rB + 1, and r((r+1)B + 1) = r(rB + 1) + rB. So rL/(L − B) = r + rB/(rB + 1)
  < r + 1, and therefore |H| ≤ r. L > B holds.

## 4. Theorem 5 — CORRECT (no circularity)

- F = {2} ∪ X ∪ (the prime factors of 𝓔) is finite by Lemma 3.
- **Pointwise finiteness comes before the induction.** Let x > 1 avoid F. Then x is odd, so x ≥ 3. If x recurred,
  (8) would give an emitter e | x, and a prime factor of e (which lies in F) would divide x. So μ(x) < ∞. This
  argument uses neither the induction nor any M_k.
- **Induction.**
  - k = 1: x is an odd prime outside X, so μ(x) ≤ r.
  - Step: every proper divisor d > 1 of x avoids F, so d ≥ 3, and Ω(d) ≤ k − 1, so μ(d) ≤ M_{k−1}. With
    τ(x) ≤ 2^{Ω(x)} this gives (13).
  - Lemma 4 applies to the whole family {x : Ω(x) = k, x avoids F, μ(x) > P_k}. It needs L_k primes ≥ 5 outside X;
    these exist and have μ ≤ r. So the family has at most r members, each of finite multiplicity by the pointwise
    step.
  - M_k in (14) is therefore a finite maximum. Values with Ω < k are covered by M_{k−1}.
- The bound M_k depends on lifetime data, as ANS-005 says. That is enough for the pigeonhole of Theorem 6.

## 5. Theorem 6 — CORRECT

- **Choice of s.** Primes outside F have μ ≤ r (F ⊇ X), and primes above the emitter threshold have μ ≥ h. So some
  s ∈ [h, r] is attained by infinitely many primes outside F.
- **(18).** Pq is odd and squarefree, and q ∉ {p_i}. Its divisors are d and dq for d | P.
  - d = 1 contributes the three 1s, since t_q is late.
  - The divisors d | P with d > 1 contribute their lifetime counts μ(d), because t_q > T.
  - The divisors dq with d < P contribute C_{t_q}(dq).
  - Pq itself contributes 0 at its first occurrence. In the 1-based C_{t_q}, the current index carries the value Pq,
    which is never dq for d < P, so the two conventions agree.
- **Numerical check (mine).** A separate program checked the finite form of (18), with counts before t in place of
  μ, on the first 30,000 terms. It covered every first occurrence of an odd squarefree number with ≥ 2 prime factors:
  519 cases (404 with two primes, 111 with three, 4 with four). There were 0 violations.
- **(19).** Among the 2^{k−1} − 1 nontrivial divisors of P, the k − 1 primes have μ = s. The 2^{k−1} − k composite
  divisors are products of primes above the emitter threshold, so they lie above it and have μ ≥ h (Lemma 3.3).
- **(20).** The 2^k − 2 proper nontrivial divisors of Pq have Ω ≤ k − 1 and avoid F, so each has μ ≤ M_{k−1}. Also
  C_{t_q}(dq) ≤ μ(dq).
- Infinitely many distinct positions t_q + 1 lie in the finite interval (16), so one value in it recurs.
- (17): (k−1)s + h(2^{k−1} − k) ≥ h(2^{k−1} − 1), and h ≥ 2 gives ≥ 2^k + 1.

Inputs: Theorem 6 uses universality (every m ≥ 3 occurs; Lean `a384336_ge_three`) and E3(a) (Lean
`emitter_general`). Both are now machine-checked.

## 6. Theorem 7 — CORRECT

- If some W_r holds, Theorem 6 gives recurring values ≥ 2^k + 1 for every k.
- If no W_r holds, then for every j infinitely many odd primes have more than j visits. `ranked_successor j` makes
  j + 3 recur for every j.
- In both cases ℛ is infinite.

## 7. §7 and W_2 — CORRECT

- **The equivalence** (every m ≥ 3 recurs ⟺ 𝓔 infinite ⟺ no W_r) is the same as Theorem E5 of notes/06, which
  another referee (ANS-002) also found correct.
- **The counterexample S = 3ℕ ∪ 4ℕ** correctly shows that the order-theoretic step (22) is invalid.
- **Under W_2:**
  - 𝓔 = {3, 4}.
  - 5 and 7 are odd primes, so a recurring 5 or 7 would be a third emitter; hence neither recurs. Proposition 2 then
    gives 6 ∈ ℛ.
  - Large primes have μ = 2: ≥ h = 2 from the emitters, and ≤ 2 outside X.
  - (24): a(t_q + 1) = 3 + 2 + C_{t_q}(q) ∈ {5, 6, 7}, and distinct q give distinct positions. So only finitely many
    land on 5 or 7, and C_{t_q}(q) = 1 for all but finitely many q.
  - The remark that the exceptional set depends on p is right.

## 8. Lean status and design for Theorem 7

Done:
- `lemma1`, `five_or_six` (LFiveSix.lean);
- `emitter_general` (LEmitter.lean);
- earlier: `slot_lemma`, `a384336_ge_three`, `a384336_H1` (LA384336.lean).

Not done: Theorem 7 itself. Design, in order:
1. **Lifetime multiplicity.** Use μ(x) ≤ M as "∀ n, count ≤ M", and recurrence as `Set.Infinite`.
2. **Lemma 3.**
   - Distinct emitters give distinct occurrences of each large integer (as in `five_or_six`, for a Finset of
     emitters).
   - |𝓔| ≤ r under W_r.
   - (8) via `Nat.find` on recurring divisors ≥ 3.
3. **Lemma 4.** `slot_lemma` at the (P+1)-st occurrence, then a card bound for the injection (x, q) ↦ (position of
   that output of q). This is the longest piece of finite counting.
4. **Theorem 5.** Induction on k. The pointwise finiteness step uses (8), and Lemma 4 is applied to the
   "Finset-or-infinite" family.
5. **Theorem 6.** The divisor split (18) for squarefree P·q, as a generalization of `filter_pq` to
   `Nat.divisors (P * q) = divisors P ∪ (divisors P).image (· * q)`, then the pigeonhole of `lemma1`.
6. **Theorem 7.** A case split on W_r and `ranked_successor`.

Estimate: 500–800 lines, dominated by 3–5. I stopped after step 1 of the inputs (`emitter_general`).
