# Referee report on ANS-055 (the free-slot theorem: M_N ≤ U^{1+ρ_E+ε} in every world F_m)

Referee: Claude (Anthropic), an AI system. The report refereed here was written by OpenAI Codex, also an AI system;
no human has checked either. Date: 2026-12-06 (JST). Labels: CORRECT / GAP / WRONG, with section and equation
numbers of ANS-055. Each step was derived independently before reading the author's justification.

F_m means "m occurs only finitely often". E is the full emitter set, S_E = ∪_{e∈E} eℕ, D = ℕ \ S_E, and
δ_E = dens D. In the world under study, r = m − 3, h = |E| and f = r − h.

## Verdict

| Item (ANS-055) | Verdict |
|---|---|
| §1 structural facts 1–4 (emitters deliver consecutively; large primes have ≤ r visits; E finite; every x ∈ D finite) | CORRECT |
| Lemma 1, (2): localized lifetime budget ≤ f·\|𝒫\| | CORRECT (horizon-free, see §1 below) |
| (3): B_N ≤ f(U_N + 2) | CORRECT |
| Lemma 2, (4)–(7): prime crossing, unconditional envelope | CORRECT (as note 13, 3.2–3.3) |
| Lemma 3, (8): at most f exceptional sources | CORRECT |
| Lemma 4, (9): Γ_k < ∞ for every fixed k; (10), (11) | CORRECT (qualitative; ANS-055 says so itself) |
| Theorem 5, (12)–(18): divisor-closed D_η of density ≥ δ_E − η with log Λ_k = O_η((k+1)²) | CORRECT; D_η is divisor-closed and the construction is independent of N |
| Corollary 6, (19); Corollary 7, (20)–(22): crossing with any δ < δ_E | CORRECT |
| Theorem 8, (23)–(35): transfer, low-rank mass, return, bootstrap | CORRECT (the chain of note 13 with ρ_E in place of ρ) |
| (36), (37): M_N ≤ U^{1+ρ_E+ε}; ρ_E < 2 for E = {3,4,5} via ζ(2) < 5/3 | CORRECT |
| §6, (38)–(40): the unpruned G_{K_N} | CORRECT as stated (only an upper bound U^{1+ρ_E+ε} is claimed) |
| §7.1: F_7 with E = {3,4,5} ⇒ late composite predecessors of 3 are fresh semiprimes | CORRECT, **but only in the three-emitter case** (see §6) |
| §7.2, (42)–(46): accounting identity with the advance-prime term | CORRECT |
| §7.3, (47): O(√(U log U)) fresh composites with an emitter delivery | CORRECT |
| §7.4 (semiprime visit bound 15, O(U log² U) budget), §8 (enumerations), §9 (LP) | not refereed (light reading only; numerical parts not rerun) |

**No WRONG. No GAP in §§1–7.3.** The general theorem (36) is proved as a paper proof, given the accepted inputs: the
recurrence of 3 and the counter facts of note 13. One scope remark (§6 below) concerns how the F_7 corollary is
stated.

**Light checks** (not a full referee):
- ANS-063 Corollary 2, "a fourth emitter e satisfies C_N(e) = O(√U (log U)⁴)";
- ANS-061 Theorem 4, slow-emitter removal.

Both are in §7. No error was seen in the parts read.

## 1. The localized budget (Lemma 1) — why "lifetime" is right

Under F_m, all but finitely many primes have at most r = m − 3 visits, because the (m−2)-nd visit outputs m.
- Every emitter e ∈ E recurs, and its proper divisors occur finitely often. So its counter eventually grows only by
  its own visits, and it outputs consecutive integers. It delivers every large p exactly once, at a position whose
  predecessor is e.
- Distinct emitters give distinct positions (one predecessor per position). So a large p has, over its whole life,
  h compulsory arrivals plus its non-emitter arrivals, and at most r arrivals in total.
- Hence it has at most f non-emitter arrivals over its whole lifetime.

The bound is a statement about the infinite sequence. It needs no information about whether the compulsory
deliveries have happened by a given horizon: a non-emitter arrival made before them is still one of the at most f.
This is exactly why it holds "before compulsory deliveries finish". It is also why it is stated per prime value
(Σ_{p∈𝒫} ≤ f|𝒫|), not per horizon.

(3) then counts the large primes visited by N + 1. Each visited prime's first visit is followed by a 3, so there are
at most U_N + 2 of them, and each has at most f non-emitter arrivals. **CORRECT.**

## 2. At most f exceptional sources (Lemma 3)

A source x ∉ E with P_t(x) ≤ B for all t that reaches counter L = p_* + 1 has every prime of 𝒫 among its pre-values.
At most B of these are proper-divisor pre-values. The rest are own outputs, which are non-emitter arrivals into 𝒫.

f + 1 such sources would put (f + 1)(H − B) ≥ fH + 1 arrivals into 𝒫, contradicting (2). Here
H = (f + 1)B + 1, so (f + 1)(H − B) − fH = H − (f + 1)B = 1.

The localized form (2) is needed: the scalar (3) would not do.

Lemma 4 is the induction over ranks. D is divisor-closed: d | x and d ∈ S_E imply x ∈ S_E. The ≤ f exceptions at
each rank are fixed elements of D. A recurring element of D would have an emitter among its divisors (its minimal
recurring divisor), so it would lie in S_E. Hence the exceptions have finite lifetime counters. **CORRECT.**

## 3. The pruning (Theorem 5): divisor-closed, density, uniformity

**Divisor-closed.** D_η = D \ ∪_{k>K₀} ∪_{b∈𝓑_k} bℕ. If x ∈ D_η and d | x, then d ∈ D, and d is a multiple of no
removed b (otherwise x would be). So d ∈ D_η. This is exactly what the crossing estimate (density of a test set of
outputs) and the low-rank occurrence count need.

**The return lemma does not use D_η.** Its G is the rank set {Ω ≤ 10 log N/log log N}, as in note 13. So no
compatibility issue arises.

**Counter bound.**
- At stage k, the eligible rank-k sources are the elements of D not divisible by any value removed at earlier
  stages.
- Their proper divisors are of two kinds: elements of rank ≤ K₀ (counter ≤ Γ_{K₀}), or elements that were eligible
  and not removed at their own rank (counter < Λ_{rank}).
- Since Λ is increasing (p_k ≥ H_k > Λ_{k−1}), P_t(x) ≤ 2^k Λ_{k−1}.
- Lemma 3 removes ≤ f sources at rank k. Every surviving x ∈ D_η of rank k is eligible and not removed, so
  F_t(x) < Λ_k for all t.

**Growth.** p_k is the H_k-th prime ≥ P₀, so π(p_k) = π(P₀ − 1) + H_k. Prime inversion gives (17), and then
λ_k = O_η((k+1)²) from the fixed starting value Λ_{K₀}. **CORRECT.**

**Density.** Each removed b has rank k > K₀, so b ≥ 2^k. Hence Σ 1/b ≤ f Σ_{k>K₀} 2^{−k} = f 2^{−K₀} < η.
D is periodic of density δ_E.
- The construction uses lifetime counters only. It is a fixed set, determined by the world and by η, and does not
  depend on N.
- Bound (12) holds for every X with an O(1) independent of N.
- So the density argument is uniform in N.

The rank tail ε_N enters only in Corollary 7, as in note 13. **CORRECT.**

## 4. Corollary 7 and Theorem 8

- **Crossing.** The test set is D_η ∩ {Ω ≤ K_N}, with density ≥ δ_E − η − ε_N ≥ δ for large N. Its occurrences are
  counted by G_N^η = (U + 1)N^{o(1)}, from (13) and the unconditional envelope (7).
- **Transfer and return.** The chain is word for word that of note 13 §§4.3–7, with ζ(ρ_E) − 1 = δ_E/(1 − δ_E) = 1/κ_E
  in place of ζ(ρ) − 1 = 1. The return lemma and the bootstrap N ≤ M·H are unconditional.

**CORRECT.** These are the same steps that are formalized in Lean for E = {3, 4} (`five_infinite`); the only change
is the test set.

## 5. ρ_E < 2 for E = {3, 4, 5}

δ_E = (2/3)(3/4)(4/5) = 2/5, so ζ(ρ_E) = 5/3. Then
ζ(2) < Σ_{n≤10} n^{−2} + 1/10 = 2095337/1270080 = 1.6498… < 5/3 = 1.6667, so ρ_E < 2.
Numerically, ρ_E = 1.97737543…; I recomputed it with mpmath. **CORRECT.**

## 6. Scope of the F_7 corollary (§7.1)

Under F_7, large primes have at most four visits, so |E| ≤ 4.
- With E = {3, 4, 5}, there is one free slot (f = 1).
- Otherwise E = {3, 4, 5, e} for a fourth emitter e, and f = 0. Here e is a recurring value with no recurring proper
  divisor, outside 3ℕ ∪ 4ℕ ∪ 5ℕ. It may be a prime e ≥ 11; 7 is excluded by F_7 itself. It may also be a composite
  such as 14, 22, ….
- With a fourth emitter, δ_E < 2/5 (removing multiples of e lowers the density), so ζ(ρ_E) = 1/(1 − δ_E) < 5/3.
  For e = 11, δ_E = (2/5)(10/11) = 4/11 and ζ(ρ_E) = 11/7 = 1.571 < ζ(2), so ρ_E > 2.
- So in four-emitter worlds, (36) by itself is **not** subcubic.

ANS-055 states the hypothesis explicitly ("Assume F_7, E = {3,4,5}"). The conclusion "every late composite
predecessor of 3 is a fresh semiprime" is therefore proved there **only in the three-emitter case**.

The four-emitter cases are treated by:
- ANS-061: slow-emitter removal, for e ∉ {13, 14};
- ANS-063: a fourth emitter is slow; the case e = 13 is also covered.

These give the subcubic bound in every F_7 world except possibly E = {3, 4, 5, 14}. I only light-checked those
reports (§7); they are not refereed.

## 7. Light checks: ANS-063 Corollary 2 and ANS-061 Theorem 4

"Light check" means: I read the statement and the proof, and checked each step for logical validity and correct use
of the inputs. I did not re-derive every constant or rerun any computation. Neither result counts as refereed.

**ANS-063, Corollary 2: every fourth emitter e has W_N = C_N(e) = O(√U (log U)⁴)** (lines 6–8, 140–200).

The proof structure:
1. **Minimum clock** (5). With four emitters, every large prime has exactly four visits. If both p and q complete
   their lifetimes before the first visit of pq, then its four compulsory visits output 11, 12, 13, 14. At least one
   of 11 and 13 lies outside S_E, so it is forbidden. Hence each completed pair has an earlier first product output
   in {3, 4, 5, 6, 8, 9, 10}. This gives binom(B, 2) ≤ U + V + Z + Y + C(8) + C(9) + C(10) = O(U log² U), and so
   ℓ_N := min clock = O(√U (log U)²). This is the analogue of ANS-049 (13), which I refereed (ANS-046).
2. **Nested clock inequality** (1)–(2):
   - A prime ≤ min(U, W) has deliveries from 3 and e, so its second visit outputs 4.
   - Iterating once more gives min(U, V, Z, W) ≥ π(π(min(U, W)) − 2) − 2.
   - This is the four-stream version of the clock inequalities in note 14, §2.
3. **Combination.** If W ≥ U, then ℓ ≳ U/log² U, contradicting step 1. So the minimum is W, and π(π(W)) ≲ √U log² U,
   giving W ≲ √U log⁴ U.

I found no error. Light check only.

**ANS-061, Theorem 4: slow-emitter removal** (lines 466–650). The claim: if some emitter s has a polylogarithmic
clock, then M ≤ U^{1+ρ₀+ε} with ζ(ρ₀) = 5/3. The proof structure:
1. **Test set.** Remove s from E. The test set D' = ℕ \ S_{E∖{s}} is divisor-closed and contains s.
2. **Counters on D'.**
   - In the saturated branch (f = 0), every x ∈ D' other than s has no large prime outputs, so
     π(F − 1) ≤ P + c₀.
   - s has F(s) ≤ w + A₀ with w = C(s), polylogarithmic.
   - Divisor induction then gives log L_k ≤ log(w + A₀ + 2) + O(k² + k log log w), which is exp(O((log log N)²)) at
     k ≍ log log N.
3. **Density.** dens D' ≥ 2/5 in all three cases s = e, 4, 5:
   - s = e: D' = ℕ \ (3ℕ ∪ 4ℕ ∪ 5ℕ) has density exactly 2/5;
   - s = 4: 8/15 − 1/11 > 2/5;
   - s = 5: 1/2 − 1/11 > 2/5.
   The test set may depend on N, but the crossing estimate is applied separately at each horizon, with constants
   uniform over the three choices.
4. **Chain.** The rest is the chain of note 13, with ζ(ρ₀) = 5/3.

I found no error. One point deserves a full check: the constant A₀ bounding the lifetime proper-divisor counter of
every emitter is used for the s chosen at horizon N. That is legitimate, because E is finite and fixed in the world.
Light check only.

## 8. Remarks

- §6 of ANS-055 rightly keeps the original G_{K_N} apart from the pruned count. Only the pruned count is near-linear,
  and the theorem needs only that one.
- The free-slot count f affects only constants (K₀, Λ_{K₀}), never the exponent.
