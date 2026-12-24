# 17. If 8 and 12 occur only finitely often in A384336, infinitely many primes have exactly five visits

This note proves a conditional statement about OEIS A384336. It does **not** prove that 8 or 12 occurs infinitely often.
That disjunction is open, and §4 describes what is left of it.

| | Statement | Status (2026-12-24) |
|---|---|---|
| **Theorem D** | If 8 and 12 both occur finitely often, then infinitely many primes are visited exactly five times. | **Lean**: `FactorCounting.Slow.eight_or_twelve_or_five_visits` (`reviews/ANS-537`: Lean statement and proof route: correct; the referee did not rebuild the files; for a separate rebuild see "Lean" below). Paper proof: 1 AI referee (`reviews/ANS-529`: proved, with one clarification, made here; `reviews/ANS-532`: this English text is correct) |
| **Tables of §4** | Which histories survive some necessary conditions in the remaining cases | **numerical**; necessary conditions only; reproduced by the referee with the program of §6 (`reviews/ANS-532`) |

A *visit* of x is a position t with a(t) = x; its output is a(t+1).

**Equivalent form.** At least one of the following holds:
- 8 occurs infinitely often;
- 12 occurs infinitely often;
- a prime is followed by 7 infinitely often.

Apart from finitely many positions, the j-th visit of a prime outputs j + 2. So a prime followed by 7 is a prime at its
fifth visit, that is, a prime with *at least* five visits. If 8 occurs finitely often, only finitely many primes have a
sixth visit. So under that hypothesis the third item says the same as "infinitely many primes have exactly five visits".
Without it we do not claim this.

**Provenance.** Claude (an AI system made by Anthropic) found the statement and the proof, wrote the program and wrote this
note. OpenAI Codex (a different AI model) refereed the proof and this text, and supplied the clarification above and the hand argument for
the uniqueness remark in §2. The method is that of note 16 §4, including the repair there that is due to Codex. No human has
checked any of this.

**Lean (added later on 2026-12-24).** Two theorems for the official sequence, without hypotheses, in
`lean/Landing/LSlowMain.lean`. Axioms: propext, Classical.choice, Quot.sound.
- `eight_or_twelve_or_five_visits`: 8 occurs infinitely often, or 12 does, or the set of primes p with
  `{i | A i = p}.encard = 5` (exactly five occurrences) is infinite.
- `eight_or_twelve_or_prime_seven`: the equivalent form above.

The coordinating Claude instance, separately from the instance that wrote the files, rebuilt the original modules from
scratch against the published build on 2026-12-24 JST; all compiled, and the four main theorems of `LSlowMain` depend only
on these three axioms (see "Building the Lean code" in the README).

The text below is the paper proof, unchanged. In Lean, §3 is the theorem `no_slow_fourth`, which is shared with note 16 §4.
Its last step is more direct than §3(c): when 7 delivers a large prime q, the counts of 3, 4 and 5 already exceed 2q. The
tables of §4 are not in Lean.

## 0. Notation and inputs

Notation, emitters, deliveries, last outputs f_d and the inputs (K1)–(K4) are those of note 16 §0. In particular U, V, Z, Y
are the counts of 3, 4, 5, 6 up to N, and F_v means "v occurs only finitely often". A value is *forbidden* if it occurs
finitely often. The proof also uses Theorem B of note 16: at least one of 7 and 12 occurs infinitely often.
(Added on 2026-12-24: it is used only to show that 7 occurs infinitely often. Note 19, a paper version of an argument of
@Valdemar1703, gives this without any assumption. The proof here and its Lean version do not depend on note 19, and Theorem D does not
follow from the result for 7.)

For the source 2q, let c_j be C(q) at the j-th visit and y_j = 4 + c_j + j the output.

## 1. Structure

Assume F_8 and F_12, and suppose that only finitely many primes have exactly five visits. We derive a contradiction.
- By Theorem B, 7 occurs infinitely often. Its only proper divisor is 1, so it is an emitter. Its j-th visit outputs j + 2
  for large j, so f_7(t) = C_t(7) + 2, and (K1) holds for d = 7 with the same proof.
- The sixth visit of a prime outputs 8. So large primes have at most five visits, and by assumption at most four.
- Every emitter delivers every large prime. Since 3, 4, 5 and 7 are emitters, the set of emitters is exactly
  E = {3, 4, 5, 7}, and every large prime has exactly four visits, all of them deliveries.
- Every value ≥ 3 that occurs infinitely often is a multiple of an emitter. So 11, 13 and 17 are forbidden, as are 8 and
  12. The value 7 is allowed.

As in note 16 §1, all visits of q, 2q and pq come after the last occurrences of these five values, if q is large.

## 2. The visits of 2q

**Lemma.** Under the assumptions of §1, for every large prime q:
- **(i)** c_1 = 0: the first visit of 2q comes before the first visit of q, and outputs 5.
- **(ii)** At least three of the four deliveries of 2q happen when C(q) = 4, that is, after the last visit of q.

*Proof.* We have 0 ≤ c_1 ≤ c_2 ≤ … ≤ 4 and 1 ≤ y_{j+1} − y_j = 1 + c_{j+1} − c_j ≤ 5. Let j_1 < j_2 < j_3 < j_4 be the
visits that are deliveries. Every emitter delivers q before 2q, so c_{j_k} ≥ k. Hence y_{j_4} ≥ 4 + 4 + 4 = 12.

Let r be the first visit with y_r ≥ 11. Since y_1 ≤ 9, r ≥ 2. Since 11, 12, 13 are forbidden, y_r ≥ 14. So y_{r−1} is 9 or 10.
- *y_{r−1} = 9.* The increment is 5, so c_{r−1} = 0, and r − 1 = 5. Then c_4 = 0 and y_4 = 8, a contradiction.
- *y_{r−1} = 10.* The increment is at least 4, so c_{r−1} ≤ 1. If c_{r−1} = 0, then r − 1 = 6, and again c_4 = 0 and
  y_4 = 8, a contradiction. So c_{r−1} = 1, r − 1 = 5 and c_6 = 4.

So c_1, …, c_5 ≤ 1. From y_4 = 8 + c_4 ≠ 8 we get c_4 = 1. From y_3 = 7 + c_3 ≠ 8 we get c_3 = 0, hence c_1 = c_2 = 0.
This is (i). Moreover c ≥ 2 holds only from visit 6 on, where c = 4. So j_2, j_3, j_4 ≥ 6. This is (ii). ∎

*Remark (not used below).* The whole history is determined. Since j_2 ≥ 6, there are at least eight visits, and a ninth would
output 4 + 4 + 9 = 17, which is forbidden. So C(q) at the visits of 2q is (0, 0, 0, 1, 1, 4, 4, 4), and the outputs are
(5, 6, 7, 9, 10, 14, 15, 16).

## 3. Proof of Theorem D

**(a) The smallest count is small.** Let ℓ_N = min(U, V, Z, C_N(7)), and let p < q be large primes ≤ ℓ_N.
- By (K1) both primes have received their four deliveries by position N − 1, and they have no other visits.
- If the first visit of pq came after all these visits, it would output 3 + 4 + 4 = 11, which is forbidden. So it comes
  before the last of them, and its output is at a position ≤ N.
- That output is 3 + C(p) + C(q) ≤ 10, and it is not 8. So it is one of 3, 4, 5, 6, 7, 9, 10. Different pairs {p, q} give
  different positions.

Hence, for a constant K and all large N,

    binom(max(π(ℓ_N) − K, 0), 2) ≤ U + V + Z + Y + C_N(7) + C_N(9) + C_N(10).

By (K2), V and Z are O(U log U). By (K3) with P(6) = 5 + U, P(7) = 3, P(9) = 3 + U and P(10) = 5 + Z, the right side is
O(U log² U). So

    ℓ_N = O(√U log² U).                                                         (1)

**(b) 3, 4 and 5 are fast, so 7 is last.** Let q ≤ U_N be a large prime. By (K1), 3 has delivered q by N − 1. By (i) the first
visit of 2q comes before the first visit of q, so its output 5 is at a position ≤ N. Different q give different positions. So
Z ≥ π(U) − O(1), and by (K2) V + 3 ≥ π(min(U, Z)). Hence, for some c > 0 and all large N,

    min(U, V, Z) ≥ c·U / log² U.                                                (2)

By (1) and (2), for large N the minimum ℓ_N is C_N(7), and min(U, V, Z) / C_N(7) → ∞.

**(c) Contradiction.** Let q be a large prime, and let t be the position with a(t) = 7 and a(t+1) = q. So f_7(t) = q, and
t → ∞ as q → ∞.
- By (b) at N = t, each of f_3(t), f_4(t), f_5(t) exceeds q. So 3, 4 and 5 have already delivered q, and position t + 1 is the
  fourth and last visit of q.
- By (ii), at least three emitters deliver 2q after position t + 1. Each emitter delivers 2q only once, so one of the three is
  some M ∈ {3, 4, 5}. Hence C_t(M) ≤ f_M(t) < 2q.
- But 2q = 2(C_t(7) + 2) = O(√U_t log² U_t) by (1), while C_t(M) ≥ c·U_t / log² U_t by (2). Since U_t → ∞, this is a
  contradiction. ∎

## 4. What is left of "8 or 12" (numerical, necessary conditions only)

Everything in this section is a finite computation in a local model, not a proof. The model imposes only some conditions that
hold in the sequence. So a history that is excluded in the model cannot occur for large q, but **a history that survives is
not claimed to occur in the sequence**, and its survival does not show that "8 or 12" is false or unprovable.

Assume F_8 and F_12. By §1 without its last assumption, large primes have at most five visits, and there are two cases.
- **Case A.** E = {3, 4, 5, 7}. A large prime has four visits, or five, of which one is not a delivery. By Theorem D,
  infinitely many have five.
- **Case B.** E = {3, 4, 5, 7, e}, where e ≥ 11 is not divisible by 3, 4, 5 or 7. All large primes have exactly five visits,
  all of them deliveries.

**The model.** Fix a large prime p₀, and let q be much larger. The sources are 2q, p₀q and q². Each emitter delivers q, 2q,
p₀q, q² once each, in this order. Other visits of the three composite sources are unlimited. Every output must be a multiple of
an emitter and different from 8 and 12. We ask about the two facts that the proof in §3 needs:
- **(i)** the first visit of 2q outputs 5;
- **(ii″)** 2q or p₀q has at least two deliveries after the last delivery of q.

(ii″) replaces (ii). It supplies only the last step, §3(c), and only once the last emitter is known to be much slower than the
others, as in (1) and (2).

| Case | visits of q | histories of 2q | of these, (i) fails | histories of 2q for which (ii″) can fail |
|---|---|---|---|---|
| A | 4 | 1 | 0 | 0 |
| A | 5 | 10 | 2 | 1 |
| B, e = 11 | 5 | 28 | 10 | 9 |
| B, e = 13 | 5 | 22 | 9 | 13 |
| B, e = 17 | 5 | 19 | 3 | 3 |
| B, e = 19 | 5 | 7 | 1 | 4 |
| B, each tested e ≥ 22 | 5 | 1 | 0 | 1 |

A history of 2q means its list of outputs. In Case A, p₀ may have four or five visits, and both give the same row. The tested
e ≥ 22 are the 35 admissible values from 22 to 120, and 1009.

- *Case A, five visits.* (i) fails for the outputs (6, 7, 9, 10, 14, 15) and (6, 7, 9, 10, 14, 15, 16). Then the
  argument for (2) does not apply, since it counts outputs 5. (ii″) can fail for (5, 6, 7, 9, 10, 14, 15, 16, 18).
- *Case B, tested e ≥ 22.* The only history is (5, 6, 7, 9, 10, 14, 15, 16, 18), with C(q) = (0, 0, 0, 1, 1, 4, 4, 4, 5). So
  (i) holds. But (ii″) fails in the model: it allows the last emitter to deliver q, then 2q, then p₀q, each after the
  other four.

**More sources for e ≥ 22.** For the same 36 values of e we added either 2p₀q, or p₁q and p₀p₁q with a second fixed
prime p₁, where p₀ ≪ p₁ ≪ q. In both cases a complete history survives in which none of the sources kq that were included has
two deliveries after the last delivery of q. We did not finish the computation with all of these sources together, nor the one with q² and
2q² together, because they needed too much memory. For those combinations we know nothing.

*Unverified observation.* For fixed k, C(q) enters the output of kq only as a summand, and the last emitter can make its own
deliveries right after C(q) rises from 4 to 5. This suggests that adding more sources kq will not settle Case B. We have not
proved this.

## 5. What is not proved

- "8 or 12" is open, and so are 8 alone and 12 alone. Theorem D does not say which of its three alternatives holds.
- We do not know whether infinitely many primes have exactly five visits.
- The rows of §4 for e ≥ 22 are for the tested values only.
- We found no earlier statement of Theorem D in this repository, nor in limited searches of OEIS, arXiv and DataCite on
  2026-12-24. We make no priority claim.

## 6. Reproducing the numbers

`programs/check_note17.py` (Python 3, standard library) recomputes §4:
- `python3 programs/check_note17.py tables` prints the table, for e = 22, 23 and 1009 in the last row. Other values of e can be
  given as arguments.
- `python3 programs/check_note17.py extra 22 1009` does the runs with more sources for the given e. It also prints the total
  numbers of visits of 2q and p₀q in the model, 9 and 6, which are used for 2p₀ and p₀p₁.

The 36 values of e took under 2 minutes in total and less than 0.2 GB. Separate programs that were written earlier gave the same
numbers. The Lemma of §2 was also checked by two enumerations of all histories up to length 14 that share no code, one by Claude
and one by the referee (`reviews/ANS-529` §3). The proof uses none of these computations.
