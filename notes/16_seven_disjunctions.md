# 16. At least one of 7 and 12 occurs infinitely often in A384336

This note proves three disjunctions about OEIS A384336. None of them settles the value 7 (note 15).

> Note (2026-12-24, added after the first version): an open, unmerged pull request,
> [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431) (by @Valdemar1703, opened on 2026-12-13), has a
> Lean proof that 7 occurs infinitely often. We built the Lean file together with our proof of its hypothesis, and it
> compiles (`records/pr281431-build/README.md`). We also wrote a paper version of its argument
> (note 19), and one AI referee checked it (`reviews/ANS-549`: proved). The three theorems below follow at once from that result, since 7 is
> in each list. Their own proofs, in Lean and on paper, do not depend on it. We did not know of the pull request when we wrote this
> note. Note 17 uses the method of §4.

| | Statement: at least one of these values occurs infinitely often | Status (2026-12-24) |
|---|---|---|
| **Theorem A** | 7, 10, 12 | **Lean**: `FactorCounting.Seven.seven_ten_or_twelve`; the paper proof was refereed by an AI system (`reviews/ANS-513`: correct), and so was the Lean statement (`reviews/ANS-518`: correct) |
| **Theorem B** | 7, 12 | **Lean**: `FactorCounting.Slow.seven_or_twelve` (`reviews/ANS-537`: Lean statement and proof route: correct; the referee did not rebuild the files; for a separate rebuild see "Lean proofs" below). Paper proof: 1 AI referee (`reviews/ANS-514`: proved after two corrections, both made here; `reviews/ANS-516`: the hand proof of §4(a) is correct; `reviews/ANS-520`: the corrected proof is proved) |
| **Corollary C** | 7, 10, 11, 13 | **Lean**: `FactorCounting.Slow.seven_ten_eleven_or_thirteen` (`reviews/ANS-537`: the same). Paper proof: 1 AI referee (`reviews/ANS-520`: proved) |

Theorem B implies Theorem A. Theorem A is kept because it has a short proof that uses only the visits of 2q, and
that proof is formalized. Corollary C does not follow from Theorem B: 12 is not in its list.

**Provenance.** Claude (an AI system made by Anthropic) found the statements and proofs and wrote the Lean code and
this note. OpenAI Codex (a different AI model) refereed all three results and a draft of this note. Codex found a wrong
counter list and a gap in the time range of the pair bound in the first version of Theorem B, and supplied the repair
used in §4(b). The pair bound itself was already in Codex's earlier reports (`reviews/ANS-051`; `reviews/ANS-063`,
inequality (5)). No human has checked any of this.

**Lean proofs of Theorem B and Corollary C (added later on 2026-12-24).** Modules `LSlowEnd`, `LSlowHyp`, `LSlowFourth`,
`LSlowHist`, `LSlowBase`, `LSlowMain` in `lean/Landing/`. Both theorems are stated for the official sequence, without
hypotheses. Axioms: propext, Classical.choice, Quot.sound.
The coordinating Claude instance, separately from the instance that wrote the files, rebuilt the original modules from
scratch against the published build on 2026-12-24 JST; all compiled, and the four main theorems of `LSlowMain` depend only
on these three axioms (see "Building the Lean code" in the README).

The text below is the paper proof. Only the status line at the end of §5 was changed. The Lean proof follows it, with these
differences.
- The common part of §4 (b)–(d) is one theorem, `no_slow_fourth`. It is also used for §5, e = 14, and for note 17.
- The Lean proof does not need the case e ≥ 15 of §3 or the case e ≥ 17 of §5. The arguments for three emitters use only the
  deliveries by 3, 4, 5 and the forbidden values, so they also apply when there is a fourth emitter that is not 11, 13 or 14
  (in §5: not 14).
- (K3), cited here from the paper proof of note 13, is contained in the Lean lemma `inv_G`, without a loss of a factor
  log N.
- §4(d) is replaced by a direct step: when e delivers a large prime q, the counts of 3, 4 and 5 already exceed 2q, so each of
  them has delivered 2q before the fourth visit of q. The proof does not use separately that e delivers q last.

## 0. Notation and inputs

Positions are 1-based: a(1) = 1, a(2) = 2, a(t+1) = #{s < t : a(s) | a(t)}. (The Lean sequence is 0-based:
`A i = a(i+1)`.)

- C_N(x) = #{t ≤ N : a(t) = x}, F_N(x) = Σ_{d|x} C_N(d), P_N(x) = F_N(x) − C_N(x). So a(t+1) = F_t(a(t)) − 1.
- After position 5, C(1) = 3 and C(2) = 2.
- U, V, Z, Y are the counts of 3, 4, 5, 6 up to N.
- F_v is the hypothesis "v occurs only finitely often".

An **emitter** is a value ≥ 3 that occurs infinitely often and has no proper divisor ≥ 3 that occurs infinitely
often. Once its proper divisors have stopped occurring, its outputs increase by 1 at each visit, so it outputs every
large integer exactly once, in increasing order. Such an output is called a **delivery**. For an emitter d let f_d(t)
be its last output from a position ≤ t; for large t, f_d(t) = C_t(d) + b_d with a constant b_d ≥ 2.

Inputs:
- **(K1)** 3, 4 and 5 occur infinitely often, and they are emitters [Lean; for 5, `five_infinite`, note 13]. For an
  emitter d and a large x ≤ C_N(d), d has delivered x by position N − 1: it has at least C_N(d) − 2 visits up to
  N − 2, and b_d ≥ 2 [for d = 3, 4, 5, Lean: `Six.delivered_A`, `Six.delivered_B`, `Six.delivered_C`].
- **(K2)** π(V) ≤ U + 3, π(Z) ≤ U + 3 and π(min(U, Z)) ≤ V + 3, unconditionally [Lean: `Six.clock_V`,
  `Six.clock_Z`, `Six.clock_UZ`; note 14 §2].
- **(K3)** π(F_N(x) − 1) ≤ U + 3 + P_N(x), unconditionally [paper: proof of note 13 §3.2]. Since π(y) ≤ m implies
  y = O(m log m), this gives C_N(x) = O(m log m) with m = U + 3 + P_N(x).
- **(K4)** Let p ≠ q be large primes. Listing divisors gives the output of the j-th visit, with C taken at that visit:
  - p outputs j + 2;
  - 2q outputs 4 + C(q) + j;
  - pq outputs 2 + C(p) + C(q) + j.

Theorem A uses only (K1) and (K4). Corollary C and Theorem B use all four.

## 1. What F_7 forces

This is note 15 §1 (from `reviews/ANS-051` §1), with the details used below. Assume F_7.
- The fifth visit of a prime outputs 7. So every large prime has at most four visits in total.
- Every emitter delivers every large prime. So there are at most four emitters, and the set E of emitters is
  {3, 4, 5} or {3, 4, 5, e}. In the second case e ≥ 11, none of 3, 4, 5 divides e, and every large prime has exactly
  four visits, all of them deliveries.
- Every value ≥ 3 that occurs infinitely often is a multiple of an emitter. So a value that is not a multiple of any
  emitter occurs finitely often. In particular 11, 13 and 14 occur finitely often, except the one equal to e, if any.
  (If 14 occurs infinitely often, then under F_7 it is an emitter.)
- A value is called **forbidden** if it occurs finitely often. Only finitely many forbidden values are used at a time.
  Since a(t) ≤ t, all visits of q, 2q and pq come after the last occurrences of these values, if q is large.
- Every emitter delivers q before 2q and before pq. So at the k-th delivery of 2q or pq, C(q) ≥ k, and the visit has
  number j ≥ k.

For the source 2q, and for the source p₀q after the last visit of p₀ (p₀ a fixed large prime), let c_j be C(q) at the
j-th visit, and y_j the output. Then c_1 ≤ c_2 ≤ …, 0 ≤ c_j ≤ 4, and
**1 ≤ y_{j+1} − y_j = 1 + c_{j+1} − c_j ≤ 5**. (For a general source pq the increment also contains the change of C(p).)

For the source 2q, y_j = 4 + c_j + j. In particular y_1 ≤ 9, the third delivery outputs at least 10, and the fourth
at least 12. One consequence is used repeatedly:

> **(★)** If c_j = 0 for some j ≥ 3, then y_3 = 7. So under F_7, c_j ≥ 1 for every visit j ≥ 3 of 2q.

## 2. Theorem A: 7, 10 or 12

Assume F_7, F_10 and F_12, and consider the visits of 2q.

**11 and 13 finite** (14 may be finite or an emitter). Then 10, 11, 12, 13 are forbidden. The third delivery outputs
at least 10, so some output is ≥ 14. The first such output follows an output ≤ 9, so it is 14, after y_j = 9 with
c_j = 0 and j = 5. This contradicts (★).

**e = 11.** Then 10, 12, 13, 14 are forbidden. The fourth delivery outputs at least 12, so some output is ≥ 15. The
first such output cannot follow an output ≤ 9, so it follows y_j = 11. The increment is at least 4, so c_j ≤ 1, and
j = 7 − c_j ≥ 6. By (★), c_3 = c_5 = 1. Then y_5 = 10, a contradiction.

**e = 13.** Then 10, 11, 12, 14 are forbidden. Let y_j be the first output ≥ 10. It follows an output ≤ 9, so
y_j = 13, that is, c_j = 9 − j. From c_j ≤ 4, j ≥ 5. From y_{j−1} ≤ 9, c_{j−1} ≤ 6 − j, so j ≤ 6. If j = 6, then
c_5 = 0, against (★). So j = 5 and c_5 = 4, and a sixth visit would output 14. Hence only one visit outputs 10 or
more. But the third and the fourth delivery are two such visits, a contradiction. ∎

**Lean.** `seven_ten_or_twelve : {i | A i = 7}.Infinite ∨ {i | A i = 10}.Infinite ∨ {i | A i = 12}.Infinite`, for
the official sequence `OMA.S_oeis_a384336.a`, without hypotheses. Axioms: propext, Classical.choice, Quot.sound.
Modules: `LSevenHist`, `LSevenBase`, `LSeven` in `lean/Landing/`. They were built by Claude. The referee
(`reviews/ANS-518`) checked the statement and the proof route, but did not rebuild the files.

| Step | Lean |
|---|---|
| Emitters output every large integer | `Emits`, `emits_of` |
| Large primes have at most four visits; at most four emitters | `primes_le_four`, `card_le_four` |
| Delivery counts at 2q | `last_delivery` |
| y_j = 4 + c_j + j beyond the cutoff | `hist_of`, `cutoff_of`, `setup` |
| The three cases | `Hist.le_nine`, `Hist.le_eleven`, `Hist.five` |

The proof above follows the Lean route. The first paper version treated e = 14 separately, and closed e = 13 by
counting how many deliveries the outputs (5, 6, 8, 9, 13) can contain.

`LSevenCtl` contains checks of the case "11 and 13 finite". They concern an abstract model: a nondecreasing c ≤ 4, the
forbidden outputs, and one visit j ≥ 3 with c_j ≥ 3. This model has no solution (`no_model`), and it has one as soon as
7, 10 or 12 is allowed. This is a statement about the model only. The model leaves out conditions that hold in the
sequence, so it does not show that Theorem A needs all three values. In fact Theorem B removes 10.

## 3. Theorem B: 7 or 12. Every case except e = 13, 14

Assume F_7 and F_12.

**Three emitters.** Fix a large prime p₀, and let c₀ ∈ {3, 4} be its total number of visits. Let q be much larger than
p₀. Then all visits of p₀q come after the last visit of p₀, so y_j = 2 + c₀ + c_j + j.
- The third delivery has c ≥ 3 and j ≥ 3, so its output is at least 8 + c₀ ≥ 11. The values 11, 12, 13, 14 are
  forbidden, so it is at least 15.
- y_1 = 3 + c₀ + c_1 ≤ 11 and 11 is forbidden, so y_1 ≤ 10.
- So for some j, y_j ≤ 10 and y_{j+1} ≥ 15. This forces y_j = 10 and c_j = 0, hence j = 8 − c₀.
- Then c_1 = … = c_j = 0 and y_{5−c₀} = 7, a contradiction.

**e ≥ 15.** For 2q, the fourth delivery outputs at least 12, and 11, 12, 13, 14 are forbidden. So some output is
≥ 15, and the first one follows y_j = 10 with c_j = 0 and j = 6. This contradicts (★).

**e = 11.** Now 12, 13, 14 and 17 are forbidden, and again some output of 2q is ≥ 15. The first one cannot follow an
output ≤ 10, as before. So it follows y_j = 11, with an increment of at least 4, so c_j ≤ 1. By (★) c_j = 1, hence
j = 6 and c_7 = 4. So c ≥ 2 holds only from visit 7 on. The second, third and fourth deliveries are three different
visits with c ≥ 2, so there is a ninth visit. It outputs 4 + 4 + 9 = 17, a contradiction.

## 4. Theorem B: e = 13 and e = 14

Here 7, 11, 12 are forbidden, and so is the one of 13, 14 that is not e.

**(a) Two facts about 2q.**
- **(i)** c_1 = 0: the first visit of 2q comes before the first visit of q, and outputs 5.
- **(ii)** At least two of the four deliveries of 2q happen when C(q) = 4.

*Proof.* Let j_1 < j_2 < j_3 < j_4 be the visits that are deliveries, so c_{j_k} ≥ k. Let r be the first visit with
y_r ≥ 11. It exists because y_{j_4} ≥ 12, and r ≥ 2 because y_1 ≤ 9. From y_{r−1} ≤ 10 we get c_{r−1} ≤ 7 − r.
If y_r ≥ 15, then y_{r−1} = 10 and c_{r−1} = 0 with r − 1 = 6, against (★). So y_r = e.

*e = 13.* Here c_r = 9 − r.
- r ≤ 4 is impossible, since c_r ≤ 4.
- r ≥ 7 gives r = 7 and c_6 = 0, against (★).
- If r = 5, then c_5 = 4, and a sixth visit would output 14. So there are at most five visits, and j_3 ≤ 4. But
  c_4 ≤ 2 < 3.
- So r = 6 and c_6 = 3. From y_5 ≤ 10, c_j ≤ 1 for j ≤ 5. By (★) c_3 = 1. Since y_2 = 6 + c_2 ≠ 7, c_2 = 0, and so
  c_1 = 0. This is (i).
- c ≥ 2 holds only from visit 6 on, so j_2 ≥ 6 and j_3, j_4 ≥ 7. Since y_7 = 11 + c_7 ≠ 14 and c_7 ≥ 3, c_7 = 4. So
  the third and fourth deliveries have C(q) = 4. This is (ii).

*e = 14.* Here c_r = 10 − r ≤ 4, so r ≥ 6, and c_{r−1} ≤ 7 − r gives r ≤ 7. If r = 7, then c_6 = 0, against (★). So
r = 6 and c_6 = 4. As before c_j ≤ 1 for j ≤ 5, and c_1 = 0. The second, third and fourth deliveries are at visits
≥ 6, where C(q) = 4. ∎

For illustration (not used in the proof): since 17 is also forbidden, the whole history of 2q is determined.

| e | C(q) at the visits of 2q | outputs |
|---|---|---|
| 13 | (0, 0, 1, 1, 1, 3, 4, 4) | (5, 6, 8, 9, 10, 13, 15, 16) |
| 14 | (0, 0, 1, 1, 1, 4, 4, 4) | (5, 6, 8, 9, 10, 14, 15, 16) |

**(b) The smallest count is small.** Let ℓ_N be the minimum of C_N(d) over d ∈ E, and let p < q be large primes
≤ ℓ_N.
- By (K1) both primes have received their four deliveries by position N − 1, and they have no other visits.
- If the first visit of pq came after all these visits, it would output 3 + 4 + 4 = 11, which is forbidden. So it
  comes before the last of them, and its output is at a position ≤ N.
- That output is 3 + C(p) + C(q) ≤ 10, and it is not 7. So it is one of 3, 4, 5, 6, 8, 9, 10. Different pairs {p, q}
  give different positions.

Hence, for a constant K and all large N,

    binom(max(π(ℓ_N) − K, 0), 2) ≤ U + V + Z + Y + C_N(8) + C_N(9) + C_N(10).

By (K2), V and Z are O(U log U). By (K3) with P(6) = 5 + U, P(8) = 5 + V, P(9) = 3 + U and P(10) = 5 + Z, the right
side is O(U log² U). So π(ℓ_N) = O(√U log U), and

    ℓ_N = O(√U log² U).                                                         (1)

(The first version used the smallest last output instead of the smallest count ℓ_N. A last output can sit at position
N + 1, so the claim "by position N − 1" did not follow. The repair with ℓ_N is from `reviews/ANS-514` §5.)

**(c) 3, 4 and 5 are fast, so e is last.** Let q ≤ U_N be a large prime. By (K1), 3 has delivered q by N − 1. By (i)
the first visit of 2q comes before the first visit of q, so its output 5 is at a position ≤ N. Different q give
different positions. So Z ≥ π(U) − O(1), and by (K2) V + 3 ≥ π(min(U, Z)). Hence, for some c > 0 and all large N,

    min(U, V, Z) ≥ c·U / log² U.                                                (2)

By (1) and (2), for large N the minimum ℓ_N is C_N(e), and min(C_N(3), C_N(4), C_N(5)) / C_N(e) → ∞. Since
f_d − C(d) is constant, the same holds for f_3, f_4, f_5 against f_e.

**(d) Contradiction.** Let q be a large prime, and let t be the position with a(t) = e and a(t+1) = q. So f_e(t) = q,
and t → ∞ as q → ∞.
- By (c) at N = t, each of f_3(t), f_4(t), f_5(t) exceeds q. So 3, 4 and 5 have already delivered q, and position
  t + 1 is the fourth and last visit of q. So C(q) = 4 holds only from position t + 1 on.
- By (ii), at least two emitters deliver 2q when C(q) = 4. One of them is some M ∈ {3, 4, 5}. It delivers 2q after
  position t + 1, so f_M(t) < 2q.
- So min(f_3, f_4, f_5)(t) < 2q = 2 f_e(t) = O(√U_t log² U_t) by (1), while by (2) the left side is at least
  c·U_t / log² U_t. Since U_t → ∞, this is a contradiction. ∎

## 5. Corollary C: 7, 10, 11 or 13

Assume F_7, F_10, F_11 and F_13. Then E = {3, 4, 5}, or e = 14, or e ≥ 17. The value 12 is allowed. In each table a
row lists the values of c_j for which y_j is not one of the forbidden values named in that case.

**Three emitters.** Now 14 is forbidden too. A large prime has three or four visits.

*Case 1: infinitely many primes have four visits.* Fix a large one, p₀, and let q be much larger. For p₀q,
y_j = 6 + c_j + j.

| j | allowed c_j (7, 10, 11, 13, 14 forbidden) |
|---|---|
| 1 | 1, 2 |
| 2 | 0, 1, 4 |
| 3 | 0, 3 |
| 4 | 2 |

Since c is nondecreasing and c_1 ≥ 1, a third visit has c_3 = 3, and then there is no fourth visit. With three visits,
c = (1, 1, 3). Three deliveries need c ≥ 2 at two different visits, a contradiction.

*Case 2: only finitely many primes have four visits.* Then large primes have exactly three visits, so c_j ≤ 3. Fix a
large p₀. For p₀q, y_j = 5 + c_j + j.

| j | allowed c_j ≤ 3 (7, 10, 11, 13 forbidden) |
|---|---|
| 1 | 0, 2, 3 |
| 2 | 1, 2 |
| 3 | 0, 1 |
| 4 | 0, 3 |
| 5 | 2 |

With three or more visits, c begins (0, 1, 1), and the longest possibility is (0, 1, 1, 3). Again c ≥ 2 holds at most
once, a contradiction.

**A fourth emitter e ≥ 14.** For 2q, y_j = 4 + c_j + j.

| j | allowed c_j (7, 10, 11, 13 forbidden) | if 14 is also forbidden |
|---|---|---|
| 1 | 0, 1, 3, 4 | same |
| 2 | 0, 2, 3 | same |
| 3 | 1, 2 | same |
| 4 | 0, 1, 4 | same |
| 5 | 0, 3 | same |
| 6 | 2, 4 | 2 |

Four deliveries need at least four visits, with c ≥ 3 at two of them or more. With four or more visits:
- c_3 ≤ 2, so c_2 ∈ {0, 2} and c_1 ∈ {0, 1};
- if c_4 = 4, there is no fifth visit, since c_5 ≤ 3, and c ≥ 3 holds only once;
- so c_4 = 1, and then c_3 = 1, c_2 = 0, c_1 = 0;
- c ≥ 3 must still occur twice, so there is a fifth visit with c_5 = 3 and a sixth with c_6 = 4.

*e ≥ 17.* Then 14 is forbidden, so c_6 = 4 is not allowed, a contradiction.

*e = 14.* So c = (0, 0, 1, 1, 3, 4, …). This gives (i) of §4. For (ii): c ≥ 2 holds only from visit 5 on, so the
third and fourth deliveries are at visits ≥ 6, where C(q) = 4. The rest of §4, (b)–(d), uses only (i), (ii), F_7 and the
fact that 11 is forbidden, and all of these hold here. So it gives the same contradiction. ∎

**Status of Corollary C.** Proved in Lean (see the table at the top). The paper proof above has 1 AI referee (`reviews/ANS-520`: proved). It does not depend on a
computation. In the first version, the case e ≥ 17 rested on a computation (two programs: e ≤ 60 and one large e,
histories up to length 12), and the hand argument for e = 14 left out some histories, such as c = (0, 2, 2, 4). The
argument above covers both cases by hand.

## 6. What is not proved

- This note does not prove that 7 occurs infinitely often, or even "7 or 10". (For 7 see note 19 and the note at the top.) With
  the method of this note, for "7 or 10" the cases e = 11 and e = 13 survive: there are
  histories of 2q that satisfy all the local conditions above and for which (i) or (ii) fails, for example the outputs
  (6, 8, 11, 12) for e = 11. Such histories satisfy our necessary conditions; we do not claim that they occur in the
  sequence.
- The theorems do not say which of the listed values occurs infinitely often.
- We found no earlier statement of Theorems A and B in this repository, nor in limited searches of OEIS and arXiv on
  2026-12-24 (`reviews/ANS-513`, `reviews/ANS-514`). We make no priority claim. These searches did not cover pull requests, so
  they missed the one named at the top. The result for 7 claimed there implies all three theorems.

**Related work on the parent sequence.** H. Ma and W. Zhang, *Della Corte and Sommacal's occurrence question and
arbitrary starts in Quet's divisibility-count sequence* (19 December 2026, Zenodo,
[doi:10.5281/zenodo.25417955](https://doi.org/10.5281/zenodo.25417955)), prove by weights on prime words that every
positive integer occurs in A124056, and extend this to arbitrary positive initial lists (every sufficiently large
integer occurs). They cite our proof of 4 December 2026 for A124056, which uses a different method, and describe it as
a later proof than theirs. For the first proof that we know of, see "Prior work" in the README. Their note does not
treat A384336, and nothing from it is used here.

## 7. Numerical checks (not part of the proofs)

- `programs/check_note16.py` lists all histories allowed by the forbidden values and delivery conditions that §§2–5
  name, up to length 14, and recomputes the three tables of §5. It agrees with every case analysis above. Run it as
  `python3 programs/check_note16.py notes/16_seven_disjunctions.md`; without the path it skips the tables. It prints the
  results of the comparisons, and its exit status is 0 even if one of them fails.
- The formulas (K4) for 2q and pq had no violation in the first 10⁶ terms of the sequence: 75,070 visits of 2q
  (q ≥ 7) and 101,446 visits of pq (counts from `reviews/ANS-514` §8, reproduced in `reviews/ANS-520` §4).
