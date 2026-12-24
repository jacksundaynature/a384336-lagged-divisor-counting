# Lagged divisor counting and OEIS A384336: Lean proofs, notes and computations

OEIS [A384336](https://oeis.org/A384336) is

    a(1) = 1, a(2) = 2;   for n > 2, a(n) = #{ k ≤ n − 2 : a(k) divides a(n−1) }:
    1, 2, 1, 1, 2, 4, 5, 3, 3, 4, 6, 7, 3, 5, 4, 7, 4, 8, 9, 6, …

It is a "lag 1" version of the factor-counting sequence A124056, F(n+1) = #{ j ≤ n : F(j) | F(n) }: the current
term is not counted in its own successor. The OEIS entry states that 1 appears 3 times and 2 appears twice, and
conjectures that every other number appears infinitely many times.

This folder proves in Lean that **the values of A384336 are exactly the positive integers**, that **some value
occurs infinitely often**, that **3, 4, 5 and 6 occur infinitely often** (`five_infinite`, `six_infinite`; `notes/13_five_infinite.md`, `notes/14_six_infinite.md`),
that **at least one of 7 and 12 occurs infinitely often** (`Slow.seven_or_twelve`; `notes/16_seven_disjunctions.md`),
that **at least one of 8, 12 and 16 occurs infinitely often** (`Slow.eight_twelve_or_sixteen`; `notes/18_eight_twelve_sixteen.md`), that **5 or 12, and 5 or 16, occur infinitely often**, and
that **infinitely many values occur infinitely often**. The full conjecture (every m ≥ 3 infinitely often) remains open.
**7 also occurs infinitely often**, by an argument of @Valdemar1703 from the open Left to Solve pull request
[lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431) (opened on 2026-12-13). The pull request has a Lean proof. Its hypothesis (some value occurs infinitely often) is a
Lean theorem here. We compiled the two together: 3, 4, 5, 6 and 7 occur infinitely often, without hypotheses or `sorry`, and with only the three standard axioms (`records/pr281431-build/README.md`). The file of the pull request is not copied here as a whole. Its part for 7 is adapted to A124056 in `lean/Landing/P7Port.lean` and `P7Final.lean` (see below).
We also wrote out the argument on paper (`notes/19_seven_infinite_reading.md`), and one AI referee checked that paper version (`reviews/ANS-549`: proved).
With the same method we prove on paper a conditional result: **if 8, 11 and 13 all occur only finitely often, then all but finitely many primes occur exactly five times** (`notes/20_eight_eleven_thirteen.md`; one AI referee, no Lean proof).
If we also use the result for 7, it is enough to assume that 8 alone occurs only finitely often (Corollary 3 there).
Under the same assumption, **for every fixed v ≥ 4 that is not a multiple of 3, the count of v is infinitely often smaller than U^(1−ε), where U is the count of 3 and ε > 0 depends on v** (`notes/21_eight_finite_four_slow.md`; one AI referee, no Lean proof).
These results do not show that 8, 11 or 13 occurs infinitely often. The other proofs here come from a
general theorem about lagged self-reading counters (Theorem L below). For the parent sequence A124056 it also proves
in Lean that **4, 5 and 6 occur infinitely often** (`notes/10_parent_five.md`). **7 also occurs infinitely often in A124056, in Lean** (`Parent.seven_infinite`, `lean/Landing/P7Final.lean`).
This is the Lean proof of @Valdemar1703 for A384336, transferred to A124056: only the entry lemmas that depend on the sequence change (the transfer is §2 of [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md)).
**8 also occurs infinitely often in A124056, in Lean** (`Parent.eight_infinite`, `lean/Landing/P8Final.lean`): a formalization of the paper proof in §§3–5 of [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md)
and of Proposition C of `notes/20_eight_eleven_thirteen.md` (with Table 1). The method is an extension of that of @Valdemar1703.
**9 also occurs infinitely often in A124056, in Lean** (`Parent.nine_infinite`, `lean/Landing/P9Final.lean`): a formalization of the paper proof of [notes/11_nine.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/11_nine.md)
(limit functions, random products of primes, and the case analysis of pairs and triples). It builds on the method of @Valdemar1703.
**10 also occurs infinitely often in A124056, in Lean** (`Parent.ten_infinite`, `lean/Landing/P10Final.lean`): a formalization of the paper proof of [notes/12_ten.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/12_ten.md),
with some changes in its §§3–4. It builds on the method of @Valdemar1703.
In A124056, 11 and 12 also occur infinitely often, by paper proofs
(from the method of @Valdemar1703; one AI referee, no Lean proof) in the repository factor-counting-sequence, [notes/13_eleven.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/13_eleven.md) and [notes/14_twelve.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/14_twelve.md).

**Provenance.** Two kinds of AI took part, and no human referee has checked any of it.
- Claude (an AI system made by Anthropic) wrote the proofs, Lean code, notes and programs, except as below.
- OpenAI Codex (a different AI model) refereed some of Claude's paper proofs (`reviews/ANS-001`, `ANS-002`; the
  errors it found are listed under "Corrections"). Working blind, without our notes, it also found the
  semiprime argument of `notes/09_semiprime.md` (`reviews/ANS-003`, `ANS-005`). Claude formalized part of that work in
  Lean and refereed the rest (`reviews/ANS-006`).
- Codex also found the maximal-counter return lemma that completes the proof that 5 occurs infinitely often
  (`reviews/ANS-043A`). Claude refereed it (`reviews/ANS-042`), wrote the self-contained proof
  `notes/13_five_infinite.md`, and formalized the whole chain in Lean (`five_infinite`). Codex then found an
  elementary proof that 6 occurs infinitely often (`reviews/ANS-049`); Claude refereed it (`reviews/ANS-046`) and
  formalized it (`six_infinite`, `notes/14_six_infinite.md`).
- Claude found the disjunctions of `notes/16_seven_disjunctions.md`. Codex refereed them (`reviews/ANS-513`, `ANS-514`,
  `ANS-516`, `ANS-518`, `ANS-520`) and repaired one step of the proof for 7 or 12. Claude formalized all of them.
- Claude found the conditional theorem of `notes/17_eight_or_twelve_conditional.md`. Codex refereed it
  (`reviews/ANS-529`, `ANS-532`), clarified the equivalent form, and supplied the argument for a remark that the proof does not use.
  Claude formalized the theorem. Codex also refereed the Lean statements and proof route of LSlowMain (`reviews/ANS-537`).
- The argument that 7 occurs infinitely often is due to @Valdemar1703 (see "Prior work"), not to us. Claude wrote the paper version
  `notes/19_seven_infinite_reading.md` from the text of the Lean file, and Codex refereed it (`reviews/ANS-549`).
- The Lean proof that 7 occurs infinitely often in A124056 (`lean/Landing/P7Port.lean`, `P7Final.lean`) is the Lean code of @Valdemar1703 for A384336 from pull request #281431,
  with the credits of that file kept (@thehalvo, @csjune, @ZedingZhang, @wzwzwz9394). Claude copied the lemmas used for 7 and gave new proofs of the entry lemmas that depend on the sequence
  (in A124056 the current term is counted, and 1 and 2 occur twice and once). The rest compiled unchanged. No referee has read these two files.
- Claude wrote the Lean proof that 8 occurs infinitely often in A124056 (`lean/Landing/P8Fast.lean`, `P8Layout.lean`, `P8Emit.lean`, `P8Steady.lean`, `P8Final.lean`).
  It formalizes §§3–5 of [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) (Lemmas 3, 5 and 6, the deliveries (4.1) and the steady interval of §5) and Proposition C of note 20 with Table 1.
  It uses the lemmas of P7Port, and three of its lemmas are adapted from the file of pull request #281431. No referee has read these five files.
- Claude wrote the Lean proof that 9 occurs infinitely often in A124056 (`lean/Landing/P9Fast.lean` to `P9Final.lean`, eighteen files).
  It formalizes [notes/11_nine.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/11_nine.md) (Lemma N1, the limit functions of §2, Lemma 7 of §3 for two and three primes, and §§4–6).
  The Lean proof follows the note; the main changes of technique are these. The limit functions are limits along an
  ultrafilter (no Helly selection). A good point is a point where all φ_v are differentiable (instead of continuity
  and a density point of {u : D(u) = D(t)}), which gives estimate (1). A random prime is chosen by a uniform
  level of log p and then uniformly within the level (instead of probability proportional to 1/p, so Mertens' theorem
  is not needed). The times of a product are indexed by the sum of the levels of its primes.
  It uses the lemmas of P7Port and of P8Fast to P8Final. No referee has read these eighteen files.
- Claude wrote the Lean proof that 10 occurs infinitely often in A124056 (`lean/Landing/P10Fast.lean` to `P10Final.lean`, ten files).
  It formalizes [notes/12_ten.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/12_ten.md) (Lemma Z of §1, the facts of §2, Proposition 1 of §3, and §4).
  `Parent.ten_infinite_official` is stated for the official definition `OMA.S_mo_376929.F` (the copy of the Left to Solve
  statement file in `lean/OMAStatements/S_mo_376929.lean`), the same definition as in `Parent.nine_infinite_official`; it follows
  from `Parent.ten_infinite` by `FactorCounting.F_eq_official`.
  The Lean proof follows the note, with the techniques of the Lean proof for 9 (named in the status of notes/11_nine.md).
  The changes in §§3–4 are these. Lemma P is replaced by the deliveries before the interval: every element of D(s) whose
  proper divisors d ≥ 3 have φ_d(s) < b₁ has delivered p, and this holds for 3, 4, 5, the primes, and the elements
  whose proper divisors are finite. Lemma K needs no times: an emitter outside D(s) that divides an element of D(s)
  would deliver q as an eighth value. The Consequence of §3 (7 and 17 fast everywhere) is not used; σ ≥ 10 at the
  visits of a pair follows from Proposition 1 at the sizes of its primes. In case A₆ the bound 20 for pairs counts the
  finite values among 22, 23, 26, 29, 31, 37, and the run starts in [33, 84]. In case A₅ there are no density points
  and no Mertens' theorem, and Proposition 1 is used neither at β nor for the auxiliary pairs: the pairs p_iq_i have
  the size s + Δ, a good point just above s where 19 is still slow (φ_19 is upper semicontinuous at the good point s),
  so D(s + Δ) = A₅ and their σ is 11; the small pair p₂p₃ has at most 12 visits because its first output is fast at
  β, where D(β) ⊆ A₆, so it is not 13. The six primes of case A₅ are chosen in one random product, and the intervals
  of its sub-products are ordered by the sizes of their sums.
  It uses the lemmas of P7Port and of P8Fast to P9Final. No referee has read these ten files.
- Claude found and formalized the theorem of `notes/18_eight_twelve_sixteen.md`. Codex refereed the paper proof
  (`reviews/ANS-539`: proved) and the Lean statement and proof route (`reviews/ANS-544`: correct; no rebuild by the referee).
- Claude wrote `notes/20_eight_eleven_thirteen.md`. Its method is that of @Valdemar1703's argument for 7, adapted to another hypothesis. Codex refereed it
  (`reviews/ANS-554`, `ANS-556`, `ANS-561`), corrected two side remarks and the description of one computed list, and asked for one change of wording.
  Corollary 3 of that note was added later; Codex refereed it as Theorem 4 of the note on A124056 ([`ANS-566`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/reviews/ANS-566-a124056-seven-eight.md), in factor-counting-sequence).
- Claude wrote `notes/21_eight_finite_four_slow.md`. It builds on @Valdemar1703's method and on limit functions that Claude added in factor-counting-sequence. Codex refereed it (`reviews/ANS-584`),
  repaired one condition in the definition of the random primes, and asked for a clearer wording of a remark on A124056.

The owner of this repository decided to publish the work. Results marked **Lean** are machine-checked. Results
marked **proof** are paper proofs only.

## Prior work

- OEIS A384336 (David James Sycamore, May 28 2025): the sequence and the conjecture, with no proof.
- The parent sequence A124056 (Leroy Quet, 2006; MathOverflow question 376929). That every positive integer
  occurs was **first proved by the-omega-institute/trureturing**: issue
  [#31349](https://github.com/the-omega-institute/trureturing/issues/31349), Lean formalisation in pull request
  [#31463](https://github.com/the-omega-institute/trureturing/pull/31463). According to that issue, they showed that
  every positive integer occurs and that 3 occurs infinitely often. The issue also mentions a second MathOverflow
  question on the sequence, 515669 (Sommacal, 2026); we have not read the MathOverflow page itself. We found no
  earlier statement that 5 occurs infinitely often in A124056 (OEIS entry and the trureturing issue, checked
  2026-12-05).
- Our proof of the A124056 theorem is an independent second proof. It is published, with its Lean library, at
  https://github.com/jacksundaynature/factor-counting-sequence. **The Lean code in this folder imports that library**
  (the `FactorCounting` modules). The class-map form of the argument (Theorem S, paper/08b_scope.md there) is what
  we adapt here to lag 1.
- Left to Solve (lefttosolve2/open-math-agents) has the Lean statement `oeis-a384336` and the merged reduction
  `oeis-a384336.R1` (PR #154358, by @thehalvo). R1 reduces the conjecture to two hypotheses: H1 (some value
  occurs infinitely often) and H2 (a statement on the multiplicities of odd primes). Several of our corollaries use
  lemmas proved in R1 (`successor_eq`, `prime_successor`, `four_successor`, `three_and_four_recur`, `ranked_visit`,
  `unbounded_count`). Copies of the statement file and of R1 are in `lean/OMAStatements/` and
  `lean/OMAReductions/` (Apache License 2.0, unchanged).
- Left to Solve pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431), by @Valdemar1703
  (AI model as stated there: gpt-6.3-astra, Codex), opened on 2026-12-13 and not merged when we read it on 2026-12-24. It has
  Lean proofs that 5, 6 and 7 occur infinitely often in A384336 (`five_recurs`, `six_recurs`, `seven_recurs`), on the hypothesis R1.H1, which it cites from
  our PR #195846. We built the Lean file together with our proof of R1.H1 on 2026-12-24, and it compiles (`records/pr281431-build/README.md`). We read its argument for 7 as text and wrote a paper version of it, `notes/19_seven_infinite_reading.md`; one AI
  referee checked the paper version (`reviews/ANS-549`: proved). We did not read its proofs for 5 and 6. Our Lean proofs for 5 and 6
  have been public here since 2026-12-06. For 7 we had only the disjunctions of note 16, which follow at once from the result for 7.
  We found the pull request only after we had published notes 16 and 17. The lemmas of its Lean file that prove 7 are adapted to A124056 in
  `lean/Landing/P7Port.lean` and `P7Final.lean` (Apache License 2.0; see `NOTICE`).

## Results

Status labels:
- **Lean**: proved in Lean 4 in `lean/`, no `sorry`, and `#print axioms` reports only `propext`,
  `Classical.choice`, `Quot.sound` (`lean/AxCheck.lean`). All names are in namespace `FactorCounting.Lag`,
  except `Lag2.freeze_F` and `Lag2.freeze_F2` (namespace `FactorCounting.Lag2`) and the A124056 results
  `Parent.five_infinite`, `Parent.five_infinite_official`, `Parent.four_infinite`, `Parent.six_infinite`,
  `Parent.six_infinite_official`, `Parent.seven_infinite`, `Parent.seven_infinite_official`, `Parent.eight_infinite`, `Parent.eight_infinite_official`, `Parent.nine_infinite`, `Parent.nine_infinite_official`, `Parent.ten_infinite`, `Parent.ten_infinite_official`, `Parent.prime_crossing`, `Parent.harmonic_pairs` (namespace
  `FactorCounting.Parent`), `Dyadic.dyadic_parent`, `Dyadic.dyadic_a384336` (namespace `FactorCounting.Dyadic`), and
  `Harm2.harm_a384336`, `Harm2.harm2_a384336`, `Harm2.harm2_a384336_log`, `Harm2.harm2_parent` (namespace
  `FactorCounting.Harm2`), and `Occupancy.occupancy_a384336`, `Occupancy.max_a384336`, `Occupancy.window_a384336`,
  `Occupancy.occupancy_parent`, `Occupancy.max_parent` (namespace `FactorCounting.Occupancy`), and
  `Adjoin.lemma3`, `Adjoin.sep`, `Adjoin.mu2p`, `Adjoin.five_or_twelve`, `Adjoin.mu_pq`, `Adjoin.mu_pq_ne3`,
  `Adjoin.five_or_sixteen`, `Adjoin.pq_le_six`, `Adjoin.pq_two_or_six`, `Adjoin.A_pq_before_B`, `Adjoin.pq_closed_iff`,
  `Adjoin.V_le_sqrt_U`, `Adjoin.sq_two_four_five`, `Adjoin.sq_second_visit`, `Adjoin.pq_second_visit`,
  `Adjoin.nonclosed_count`, `Adjoin.nonclosed_count_sqrt`, `Adjoin.cubic_bound`, `Adjoin.Ecount_bound`,
  `Adjoin.cubic_bound_max`, `Adjoin.Ecount_bound_max`, `Adjoin.five_of_max_bound` (namespace
  `FactorCounting.Adjoin`), and `Return.avg`, `Return.return_ineq`, `Return.max_counter`, `Return.max_le_TJ`,
  `Return.max_bound` (namespace `FactorCounting.Return`), and `Cross.event_count`, `Cross.F_le_Lam`,
  `Cross.AN_le_uncond`, `Cross.crossing` (namespace `FactorCounting.Cross`), `Final.transfer`, `Final.HG_le`,
  `Final.hM_of_h5` (namespace `FactorCounting.Final`), `Six.clock_UZ`, `Six.C8_le`, `Six.pairs_le`, `Six.Z_ge`,
  `Six.six_end` (namespace `FactorCounting.Six`), `Seven.seven_ten_or_twelve` (namespace `FactorCounting.Seven`), and `five_infinite`, `six_infinite` (namespace `FactorCounting`).
- **proof**: a written paper proof in `notes/`. The number of independent readers is given. "0 readers" means only
  the author (an AI instance) has read it. "1 AI referee" means the independent AI referee of `reviews/` read it.
  Where the referee repaired a proof, the repaired text has 0 independent readers: the repairs are the referee's own,
  and we only checked them line by line ourselves.
- **numerical**: computed by a program in `programs/`, with the range stated.
- **conjecture / open**: not proved.

In Lean the sequence is 0-indexed: `a i` is the OEIS term a(i+1) (`OMA.S_oeis_a384336.a`).

| result | where | status |
|---|---|---|
| (a) Some value of A384336 occurs infinitely often (Left to Solve step `oeis-a384336.R1.H1`) | `a384336_H1`, `lean/Landing/LA384336.lean`; single-file form `lean/single/oeis-a384336.R1.H1.lean`, submitted to Left to Solve as PR #195846 (awaiting its check) | **Lean** |
| (b) The set of values of A384336 is exactly the positive integers | `a384336_range` (uses R1's lemmas) | **Lean** |
| (b′) Every integer m ≥ 3 occurs: the visits of 3 output 3, 4, 5, … with no gaps | `a384336_ge_three`, `three_emits` (use R1's lemmas) | **Lean** |
| (b″) Every sufficiently large integer occurs, from Theorem L(ii) (of R1 only `successor_eq` is used) | `a384336_cofinite` | **Lean** |
| (c) Every m ≥ 5 occurs at least twice; 3 and 4 occur infinitely often | `a384336_twice`, `a384336_three_four_infinite` (use R1's lemmas `three_and_four_recur`, `prime_successor`, `four_successor`) | **Lean** |
| (d) Theorem L(a)(i), lag 1, seed (1, 2): for every divisor map g, some class g(c(n)) is attained for infinitely many n | `theoremL1`, `lean/Landing/LClassFinal.lean` | **Lean** |
| (d′) Theorem L(a)(ii), same setting: every sufficiently large integer occurs in c; some recurring class (in the proof, the least one) outputs every large integer | `theoremL2`, `emitter_outputs`, `lean/Landing/LCofinite.lean` | **Lean** |
| (e) Slot Lemma (06 §6.2), for the actual sequence, with the hypothesis on the targets weakened from p > B + 5 to p ≥ 5 | `slot_lemma` | **Lean** |
| (f) **5 or 6 occurs infinitely often** (a third recurring value after 3 and 4); found by Codex (`reviews/ANS-005`) | `five_or_six`, `lean/Landing/LFiveSix.lean` | **Lean** |
| (f′) If infinitely many odd primes occur exactly s times, some value in [s+3, 2s+3] occurs infinitely often (first occurrences of pq); found by Codex | `lemma1`, `semiprime_successor` | **Lean** |
| (f″) A recurring value v ≥ 3 whose proper divisors ≥ 3 all occur finitely often outputs every sufficiently large integer | `emitter_general`, `lean/Landing/LEmitter.lean` | **Lean** |
| (f‴) **5 or 12 occurs infinitely often, and 5 or 16 occurs infinitely often**; found by Codex working blind (`reviews/ANS-027A`): adjoin a large prime q to 2p and look at the delivery of 2pq by 3, which comes at a forced divisor state | `Adjoin.five_or_twelve`, `Adjoin.five_or_sixteen`, `lean/Landing/LAdjoin.lean`; method in `notes/12_adjoin.md` | **Lean** |
| If 5 occurs finitely often: V = o(U) for the counts of 4 and 3, so 3 delivers kq before 4 delivers q (k fixed, q large prime); 2p is visited exactly twice for large primes p; pq is never visited exactly 3 times (large p < q), and at most twice when q is large depending on p | `Adjoin.lemma3`, `Adjoin.sep`, `Adjoin.mu2p`, `Adjoin.mu_pq_ne3`, `Adjoin.mu_pq` | **Lean** |
| If 5 occurs finitely often: pq is visited exactly 2 or 6 times for large primes p < q; 3 delivers pq before 4 delivers q; pq is visited twice iff 4 delivers p before 3 delivers pq; V ≤ C√U (ANS-027A Lemma 2 + Theorem 4, ANS-029B (4), (5), (8)) | `Adjoin.pq_two_or_six`, `Adjoin.A_pq_before_B`, `Adjoin.pq_closed_iff`, `Adjoin.V_le_sqrt_U`, `lean/Landing/LAdjoin2.lean` | **Lean** |
| A384336, unconditional: **2·(U_N − E_N + 2)³ ≤ N + T²**, where U_N is the count of 3, T bounds the divisor counts, and E_N counts the occurrences of 3 whose predecessor is a prime or a product of two primes (the finite core of the cubic clock bound, ANS-033A Theorem 2) | `Adjoin.cubic_bound`, `lean/Landing/LCubic.lean` | **Lean** |
| If 5 occurs finitely often: E_N ≤ π(U + V + 4) + K + c_N, where c_N ≤ the count of 4 before 3 delivers ⌊√N⌋, and 2⌊c_N/4⌋² ≤ √N + 1 once c_N is large; p² is visited 2, 4 or 5 times; a non-closed p² or pq outputs 4 at its second visit, before its smallest prime appears (ANS-027A Lemma 2, ANS-029B (9)) | `Adjoin.Ecount_bound`, `Adjoin.nonclosed_count_sqrt`, `Adjoin.sq_two_four_five`, `Adjoin.sq_second_visit`, `Adjoin.pq_second_visit`, `lean/Landing/LSquare.lean`, `LCubic.lean` | **Lean** |
| If 5 occurs finitely often: complete local tables for 2pq, pqr, p²q (ANS-027A Theorem 5) | `notes/12_adjoin.md` | proof; 1 AI referee (Claude, `reviews/ANS-030`): correct |
| If 5 occurs finitely often: c√U/log U ≤ V ≤ C√U; all but O(Y^{1/4}) semiprimes ≤ Y with large prime factors occur exactly twice; a uniform lifetime bound μ(y) ≤ C^{Ω+1}(Ω!)² outside 3ℕ ∪ 4ℕ; ≫ X/log² X primes p ≤ X for which 3p receives an extra arrival before its delivery by 3 (via the linear-form Chen theorem, cited from a secondary source) (ANS-029B, ANS-029A, ANS-031A, ANS-031B) | `notes/12_adjoin.md` §6–§8 | proof; 1 AI referee (Claude, `reviews/ANS-032`): correct (some steps given V ∼ √U) |
| **If 5 occurs finitely often: U_N ≤ (N/2)^{1/3}(1 + o(1))** (the count of 3), and U_N ≥ N^{1/(ρ+γ)−o(1)}, ζ(ρ) = 2, ζ(γ) = 3 (ANS-039), so the remaining window is N^{0.3178} ≤ U_N ≤ (N/2)^{1/3}; almost every 3 follows a fresh value with exactly three large prime factors (ANS-033A §2, ANS-039) | `notes/12_adjoin.md` §9 (with the status of every input) | proof; 1 AI referee (Claude, `reviews/ANS-034`, `ANS-036`, `ANS-040`): correct; the inputs are in Lean or refereed, see the table there |
| A384336, unconditional: **the maximal-counter return lemma**. If every count up to N is ≤ J = C_N(x), every divisor count of a value up to N is ≤ T, G is divisor-closed with 1 ∈ G and #{n ≤ X : n ∉ G} ≤ X/(4T) for X ≤ N, then J ≤ 2·#{j ≤ N : a(j) ≤ ⌈4T·H_G⌉} + 6 and **every a(j), j ≤ N + 1, is ≤ 16·T²·H_G·H**, with H = Σ_{j≤N} 1/a(j) and H_G its part on G (ANS-043A Lemmas 2–3, Corollary 4) | `Return.return_ineq`, `Return.max_counter`, `Return.max_le_TJ`, `Return.max_bound`, `lean/Landing/LReturn.lean`; `notes/13_five_infinite.md` §6 | **Lean** |
| **If 5 occurs finitely often, an eventual bound 64·a(j) ≤ U_N³ (all j ≤ N, all large N) is contradictory**; U_N is the count of 3 (the ending of the proof below) | `Adjoin.five_of_max_bound`, `lean/Landing/LFive.lean` (with `Adjoin.cubic_bound_max`, `Adjoin.Ecount_bound_max`); `notes/13_five_infinite.md` §8 | **Lean** |
| (f⁗) **A384336: 5 occurs infinitely often.** Under "5 occurs finitely often": prime inversion and the crossing estimate (κ = 9/8) bound every count by (U+1)·N^{o(1)}·(a prime-word majorant); the transfer gives H ≤ U^{1.9+o(1)} and the low-rank mass H_G ≤ U^{1+o(1)}; the return lemma then gives max a(j) ≤ U^{2.9+o(1)}, so 64·a(j) ≤ U³ eventually, and the ending above applies. The return lemma was found by Codex (`reviews/ANS-043A`) | `five_infinite` (namespace `FactorCounting`), `lean/Landing/LFinal.lean`, with LNumA–LNumD (divisor bound, Chebyshev inversion, Σ1/p, Rankin tail, ζ tail, Dirichlet induction, prime-word majorant), LCross, LCross2, LCross3 (events, inversion, crossing), LParams, LTails, LAsym, LTransfer, LTransfer2, LEnd, LGlue; the paper proof with a Lean map is `notes/13_five_infinite.md` | **Lean**; the paper proof also has 1 AI referee (Claude, `reviews/ANS-042`): correct, and 2 independent AI audits (Codex, `reviews/ANS-045`; an independent Claude instance, `reviews/ANS-044`): no error found |
| (f⁵) **A384336: 6 occurs infinitely often.** Under "6 occurs finitely often": large primes are visited exactly three times (by 3, 4, 5); 7, 11, 13 are finite; the clock inequality π(min(U, Z)) ≤ V + 3 (unconditional; U, V, Z the counts of 3, 4, 5); first visits of pq give (#primes ≤ min(U,V,Z)) choose 2 ≤ U + V + Z + C(8); the first visit of 2q outputs 5 before q appears, so π(U + 2) ≤ Z + O(1); together these are contradictory. Elementary; found by Codex (`reviews/ANS-049`) | `six_infinite` (namespace `FactorCounting`), `lean/Landing/LSix.lean`, with LSixA–LSixD, LSixEnd; `notes/14_six_infinite.md` | **Lean**; the paper proof also has 1 AI referee (Claude, `reviews/ANS-046`): correct |
| (f⁶) **A384336: 7, 10 or 12 occurs infinitely often** (at least one of the three; it also follows from the paper argument for 7 in note 19) | `notes/16_seven_disjunctions.md` §2; `Seven.seven_ten_or_twelve`, `lean/Landing/LSeven.lean`; AI referee reports `reviews/ANS-513` (paper proof: correct) and `reviews/ANS-518` (Lean statement: correct; the files were not rebuilt) | **Lean** |
| (f⁷) **A384336: 7 or 12 occurs infinitely often** (at least one of the two; implies the line above; it also follows from the paper argument for 7 in note 19) | `notes/16_seven_disjunctions.md` §§3–4; `Slow.seven_or_twelve`, `lean/Landing/LSlowMain.lean` (AI referee report `reviews/ANS-537` on the Lean statement and proof route: correct; the files were not rebuilt by the referee, but the coordinating Claude instance rebuilt the original modules, see "Building the Lean code"); the paper proof has 1 AI referee: proved after two corrections, both made in the note (`reviews/ANS-514`, `reviews/ANS-516`), and the corrected proof is proved (`reviews/ANS-520`) | **Lean** |
| A384336: 7, 10, 11 or 13 occurs infinitely often (at least one of the four; it also follows from the paper argument for 7 in note 19) | `notes/16_seven_disjunctions.md` §5; `Slow.seven_ten_eleven_or_thirteen`, `lean/Landing/LSlowMain.lean` (AI referee report `reviews/ANS-537` on the Lean statement and proof route: correct; the files were not rebuilt by the referee, but the coordinating Claude instance rebuilt the original modules, see "Building the Lean code"); the paper proof has 1 AI referee (`reviews/ANS-520`): proved | **Lean** |
| A384336, conditional: **if 8 and 12 both occur finitely often, then infinitely many primes are visited exactly five times.** Equivalently, 8 occurs infinitely often, or 12 does, or a prime is followed by 7 infinitely often. This does not prove that 8 or 12 occurs infinitely often | `notes/17_eight_or_twelve_conditional.md` §§1–3; `Slow.eight_or_twelve_or_five_visits`, `Slow.eight_or_twelve_or_prime_seven`, `lean/Landing/LSlowMain.lean` (AI referee report `reviews/ANS-537` on the Lean statement and proof route: correct; the files were not rebuilt by the referee, but the coordinating Claude instance rebuilt the original modules, see "Building the Lean code"); the paper proof has 1 AI referee: proved, with one clarification, made in the note (`reviews/ANS-529`), and the English text is correct (`reviews/ANS-532`) | **Lean** |
| **A384336: 8, 12 or 16 occurs infinitely often** (at least one of the three; this does not say which, and "8 or 12" stays open) | `notes/18_eight_twelve_sixteen.md`; `Slow.eight_twelve_or_sixteen`, `lean/Landing/LFifthMain.lean` (AI referee report `reviews/ANS-544` on the Lean statement and proof route: correct; the files were not rebuilt by the referee, but the coordinating Claude instance rebuilt the original modules, see "Building the Lean code"); the paper proof has 1 AI referee: proved (`reviews/ANS-539`) | **Lean** |
| A384336, conditional: **if 8, 11 and 13 all occur only finitely often, then no prime occurs exactly four times, and all but finitely many primes occur exactly five times.** Under the same hypothesis the counts of 4 and of 7 up to N are each below U_N^{0.94} for infinitely many N, where U_N is the count of 3. This does not prove that 8, 11 or 13 occurs infinitely often. The method is that of @Valdemar1703's argument for 7 (note 19). "All but finitely many primes" and the bound for 4 also use the result of note 19; the other two statements do not | `notes/20_eight_eleven_thirteen.md` §§1–5 | proof (paper; no Lean); 1 AI referee (`reviews/ANS-554`, `ANS-556`: proved; `ANS-561` on the English text: correct) |
| A384336, conditional: **if 8 occurs only finitely often, then all but finitely many primes occur exactly five times.** This needs neither 11 and 13 (line above) nor 12 (note 17). It does not prove that 8 occurs infinitely often. It uses the result of note 19 for 7 | `notes/20_eight_eleven_thirteen.md` §5, Corollary 3 | proof (paper; no Lean); 1 AI referee ([`ANS-566`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/reviews/ANS-566-a124056-seven-eight.md), in factor-counting-sequence: proved) |
| A384336, conditional: **if 8 occurs only finitely often, then for every fixed v ≥ 4 that is not a multiple of 3 there is ε > 0 with C_N(v) < U_N^{1−ε} for infinitely many N**, where C_N(v) and U_N are the counts of v and of 3 up to N. So 8 would occur infinitely often if the count of 4 were at least U_N^{1−o(1)}. This does not prove that 8 occurs infinitely often. It uses the result of note 19 for 7, and it builds on the method of @Valdemar1703 | `notes/21_eight_finite_four_slow.md` | proof (paper; no Lean); 1 AI referee (`reviews/ANS-584`: proved after one repair, made in the note) |
| A384336, unconditional: the count of 4 up to N is at least U_N^{1/2−o(1)}, where U_N is the count of 3 | `notes/20_eight_eleven_thirteen.md` §6 | proof (paper; no Lean); 1 AI referee (`reviews/ANS-556`: proved) |
| (g) **Infinitely many values occur infinitely often**; found by Codex (`notes/09_semiprime.md`, Theorem 7) | `infinitely_many_recurring`, `lean/Landing/LInfRec.lean`; the finite-capacity Lemma 4 is `capacity` (`LCapacity.lean`) | **Lean** |
| Lemma 3, Theorems 5 and 6 of ANS-005 in their general form (uniform bounds for all integers with Ω ≤ k avoiding a finite set of primes; exponential lower bounds for recurring values) | `notes/09_semiprime.md` §5 | proof; 1 AI referee (Claude, `reviews/ANS-006`): correct |
| Consequences of W_2 (if all but finitely many odd primes occur at most twice): the emitters are exactly 3 and 4, 6 recurs, every large prime occurs exactly twice | `notes/09_semiprime.md` §5 | proof; 1 AI referee: correct |
| More consequences of W_2 for A384336: 6, 8, 9 recur; multiplicity classifications of 2p, p², pq; C_N(4) = O(√C_N(3)); C_N(3) ≤ √N(1 + o(1)); found by Codex (`reviews/ANS-007`, `ANS-008` §2–§5) | `notes/09_semiprime.md` §5b | proof; 1 AI referee (Claude, `reviews/ANS-009`): correct (including ANS-008 §5) |
| (h) **A124056 (the parent sequence): 5 occurs infinitely often**; found by Codex (`reviews/ANS-008` §6) | `Parent.five_infinite` (`lean/Landing/PFive.lean`), and `Parent.five_infinite_official` for the Left to Solve definition of A124056 | **Lean** |
| (h′) A124056: 4 occurs infinitely often (3 and 5 both output every large prime; second visits output 4) | `Parent.four_infinite` (`lean/Landing/PFour.lean`) | **Lean** |
| A124056, unconditional: π(A_N(x)) ≤ #{j ≤ N : F(j) is a proper divisor of x} + D_{N+2}(3) for every x, where A_N(x) = #{j ≤ N : F(j) ∣ x} (ANS-013, Proposition 1) | `Parent.prime_crossing` (`lean/Landing/PCross.lean`) | **Lean** |
| A124056, unconditional: D_N(x) = O_x(D_N(3) log^k D_N(3)) for each fixed x; every recurring value is divisible by an emitter; full recurrence ⟺ the recurring values have upper density 1; if 7 is finite, that density is ≤ 7/11 (ANS-013 §2, §8) | `notes/10_parent_five.md` §3d | proof; 1 AI referee (Claude, `reviews/ANS-014`): correct |
| A124056 under "7 finite": the emitter case split, O(√U log U) completed primes, the fourth emitter grows at most like √U log⁴ U (ANS-013 §3–§7) | `notes/10_parent_five.md` §3c | proof; 1 AI referee: correct |
| Both sequences, unconditional: the harmonic-weight pair inequality N − O(1) ≤ 2RH + (MTH/R)² (ANS-018 Lemma 1) | `Parent.harmonic_pairs` (`lean/Landing/PHarm.lean`), parent sequence, constant 3 | **Lean** (the finite inequality) |
| Both sequences, unconditional: **the dyadic two-step inequality N − 3 ≤ 8L²H²**, H = Σ h(d)/d, L = 1 + ⌊log₂ M⌋ (ANS-022A Theorem 1) | `Dyadic.dyadic_a384336` (exactly ANS-022A (10)) and `Dyadic.dyadic_parent` (N ≤ 8L²H²), `lean/Landing/LDyadic.lean` | **Lean** (the finite inequality) |
| Both sequences, unconditional: **one logarithm instead of L²: N − 3 ≤ 4·H·G ≤ 4𝔥_M·H²**, G = Σ_{x≤M} F(x)/x, 𝔥_M = Σ_{j≤M} 1/j (ANS-023A Theorem 1, there with e in place of 4) | `Harm2.harm_a384336`, `Harm2.harm2_a384336` (with 𝔥_M ≤ 1 + log M: `Harm2.harm2_a384336_log`), and `Harm2.harm2_parent` (N ≤ 4𝔥_M H² for A124056), `lean/Landing/LHarm2.lean` | **Lean** (the finite inequality); the version with e: proof, 1 AI referee (Claude, `reviews/ANS-026`): correct |
| No argument using only pair distinctness, increasing outputs, the envelope F_t − 1, source budgets and the time-dependent counter identities can prove H ≥ N^{1/2+δ}: explicit words with all these properties have H = N^{1/2+o(1)} (ANS-023A Proposition 2, §5) | `notes/11_rates.md` §4 | proof; 1 AI referee: correct after one repaired step |
| Inside W_2: the harmonic mass outside S = 3ℕ ∪ 4ℕ is ≤ U^{β+o(1)}, β ≈ 1.3433; a maximum generated outside S is ≤ U^{ρ+β+o(1)} ≈ U^{3.0719} (ANS-023B §4, §5.4) | `notes/11_rates.md` §3 | proof; 1 AI referee: correct given earlier W_2 inputs |
| A384336, unconditional: **2a(t+1) ≤ t + τ(a(t))²** for t ≥ 2, hence M_N ≤ (N + T²)/2 (ANS-025A Theorem 1); A124056: 2b(t+1) ≤ t + 1 + τ(b(t))² (same argument; found by the referee) | `Occupancy.occupancy_a384336`, `Occupancy.max_a384336`, `Occupancy.occupancy_parent`, `Occupancy.max_parent`, `lean/Landing/LOccupancy.lean` | **Lean** |
| A384336, unconditional: the window identity a(v+1) − a(u+1) = 1 + #{u < s < v : a(s) a proper divisor ≥ 3 of y} for consecutive visits u < v of y (ANS-025B Theorem 6) | `Occupancy.window_a384336` | **Lean** |
| Inside W_2: U_N ≤ √(N/2) + O(√N/log N) (leading constant 1/√2 instead of 1); U³ ≪ MH²; the scalar constraints still allow U = N^{0.4} (ANS-025A) | `notes/11_rates.md` §3 | proof; 1 AI referee (Claude, `reviews/ANS-028`): correct given earlier W_2 inputs |
| Inside W_2: the multiples of 3 with no visited proper divisor ≥ 3 other than 3 carry harmonic mass ≤ U^{1+o(1)} (ANS-025B (27)–(29)) | `notes/11_rates.md` §3 | proof; 1 AI referee: correct given earlier W_2 inputs |
| Both sequences, unconditional: **H ≥ N^{1/2−o(1)}** (from the line above and M ≤ N); earlier H ≥ N^{1/4−o(1)} (ANS-018) and N^{2/5−o(1)} (ANS-021A); also (N − 3)² ≤ 8MH³ and M ≤ TH² (ANS-021A §2–§3) | `notes/11_rates.md` §2 | proof; 1 AI referee (Claude, `reviews/ANS-020`, `ANS-024`): correct; numerically H ≈ 4.7√N at N = 10⁵ |
| Both sequences, unconditional: at least N^{1/4−o(1)} positions carry values with Ω ≤ O(log log N); the weighted form H ≤ (4/3)W + 16/3 (ANS-018 §2, ANS-019A Lemma 1) | `notes/11_rates.md` §2–§3 | proof; 1 AI referee: correct |
| Inside the counter-world W_2 of A384336: D_N(3) ≥ N^{1/(2ρ)−o(1)}, 1/(2ρ) ≈ 0.2892, ζ(ρ) = 2 (history 1/18 → 0.0916 → 0.1446 → 0.2314 → 0.2892); H_N ≤ D_N(3)^{ρ+o(1)}; (1 − o(1))D_N(3)² ≤ M_N ≤ D_N(3)^{2ρ+o(1)} (ANS-017A, ANS-018, ANS-019A §2–§4, ANS-021A, ANS-022A §4) | `notes/11_rates.md` §3 | proof; 1 AI referee: correct |
| A124056 saturated W_4: D_N(3) ≥ N^{0.079…} (unweighted transfer, ANS-018); the weighted transfer was not redone for it | `notes/11_rates.md` §3 | proof; 1 AI referee: correct |
| A124056 square criterion: if the k-th visit of p precedes p² for infinitely many primes p, then k + 3 recurs (ANS-017C Proposition 5) | `notes/11_rates.md` §1 | proof; 1 AI referee: correct |
| Further rate results of ANS-017A (§1, §3, §4, §6–§8), ANS-017B, ANS-017C, ANS-018 (§6–§8), ANS-019A (§5–§9), ANS-019B, ANS-021A (§1, §4–§8), ANS-021B, ANS-022A (§3, §4.3, §5–§9), ANS-022B, ANS-023A (§7–§9), ANS-023B (§7–§10), ANS-025A (§7–§9), ANS-025B (§8–§11), ANS-027A (numerical local models), ANS-027B (except Prop. 1, 3), the unrefereed parts of ANS-029A/B, ANS-031A/B, ANS-033A, ANS-035A/B, ANS-037, and ANS-033B; including the description of the two remaining escape regimes under W_2 | `reviews/`, `notes/11_rates.md` §5 | **not refereed** |
| A384336 under W_2: C_N(4) ∼ √C_N(3) (ANS-010 §1–§2) | `notes/09_semiprime.md` §5b | proof; 1 AI referee: correct (ANS-010 §3–§5 not refereed) |
| (h″) **A124056: 6 occurs infinitely often**; found by Codex (`reviews/ANS-011`) after our analysis of the obstruction (ANS-009 §11) | `Parent.six_infinite`, `Parent.six_infinite_official` (`lean/Landing/P6Final.lean`) | **Lean** |
| (h‴) **A124056: 7 occurs infinitely often**; the Lean proof of @Valdemar1703 for A384336 (pull request #281431), transferred (paper form: factor-counting-sequence, [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) §2) | `Parent.seven_infinite`, `Parent.seven_infinite_official` (`lean/Landing/P7Final.lean`; the copied lemmas are in `lean/Landing/P7Port.lean`) | **Lean** |
| (h⁗) **A124056: 8 occurs infinitely often**; a formalization of [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) §§3–5 (paper proof, 1 AI referee) and of Proposition C of `notes/20_eight_eleven_thirteen.md` with Table 1 | `Parent.eight_infinite`, `Parent.eight_infinite_official` (`lean/Landing/P8Final.lean`; the parts are in `P8Fast`, `P8Layout`, `P8Emit`, `P8Steady`) | **Lean** |
| (h⁵) **A124056: 9 occurs infinitely often**; a formalization of [notes/11_nine.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/11_nine.md) (paper proof, 1 AI referee), with the changes of technique named under Provenance | `Parent.nine_infinite`, `Parent.nine_infinite_official` (`lean/Landing/P9Final.lean`; the parts are in `P9Fast` to `P9Stages`) | **Lean** |
| (h⁶) **A124056: 10 occurs infinitely often**; a formalization of [notes/12_ten.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/12_ten.md) (paper proof, 1 AI referee in two rounds), with the changes named under Provenance | `Parent.ten_infinite`, `Parent.ten_infinite_official` (`lean/Landing/P10Final.lean`; the parts are in `P10Fast` to `P10Triple5`) | **Lean** |
| A general criterion for saturated W_r (ANS-011 §9) and equivalent forms of full recurrence for A124056 | `reviews/ANS-011` §9 | proof; 1 AI referee (Claude, `reviews/ANS-012`): correct |
| Theorem L(a) for lag 1 with other seeds | `notes/03_theorem.md` §2 | proof (0 readers; the seed (1, 2) case is Lean) |
| Theorem L(b): lag δ = 2, g = id, any seed: some value recurs and every large integer occurs | `notes/03_theorem.md` §3 | proof; 1 AI referee (`reviews/ANS-001-theoremL-delta2.md`): **the first version was not a proof** (false identity in M3, false coverage claim in 2.7(b), missing seed corrections); repaired following the referee; 0 independent readers of the repaired text |
| Theorem L′ (δ ≥ 3, conditional on a uniform bound B on close repeats) | `notes/03_theorem.md` §4 | proof; 1 AI referee: **the first sketch was incomplete**; repaired following the referee (delayed blocks, window correction); 0 independent readers of the repaired text. The value-dependent form B(v) ≤ v^{O(1)} is not proved |
| Lemmas M1, M2 for the family D_δ (gap-1 repeats, pair injectivity up to the lag) | `notes/02_model.md` §3 | proof; 1 AI referee: M1 correct, M2 correct (its proof had a gap for δ = 0, fixed) |
| Lemma M3, the lagged freeze, in the corrected form: identities (F) and (F2) | `notes/02_model.md` §3; `Lag2.freeze_F`, `Lag2.freeze_F2` in `lean/Landing/LDelta2.lean` | **Lean** for (F), (F2). **The first version of M3 was wrong** (1 AI referee, `reviews/ANS-001-theoremL-delta2.md` §3); the consequence "at most 2 missed integers" is a proof (repaired, 0 independent readers) |
| Lemmas E1–E4 and Proposition E6 on emitters of A384336 | `notes/06_a384336_H2.md` §1 | proof; 1 AI referee (`reviews/ANS-002-E5-equivalence.md`): correct after index corrections (E1, E2 need i ≥ 1); E1, E2, E3(a) brute-force checked to N = 2e5 |
| Theorem E5: given H1, H2 ⟺ every m ≥ 3 occurs infinitely often ⟺ infinitely many emitters ⟺ infinitely many odd primes occur infinitely often | `notes/06_a384336_H2.md` §1 | proof; 1 AI referee: **correct** |
| Corollary 6.2′, Theorem 6.3, Lemma 6.5, Theorem 6.6 (given H1: if some m ≥ 3 occurs only finitely often, then for every k there is a finite set S_k such that the terms with Ω ≤ k and no divisor in S_k have density zero) | `notes/06_a384336_H2.md` §6 | proof; 1 AI referee: correct, after repairs to auxiliary claims (Corollary 6.4 at the initial indices, a remark after 6.3, the semiprime example); but the density hypothesis that 6.6 needs to reach H2 fails numerically, so 6.6 cannot be used (`notes/07_density.md` §3) |
| Low-Ω terms occur at the density of integers of the same size: for Ω ≤ 1, 2, 3 the share of terms agrees with that of random integers of the same sizes to within 0.25% relative (N = 1e8 and 1e9; 0.17% at 1e9); the mean number of visits per integer does not depend on Ω (per dyadic bin 2^4–2^23 within 3%, bins 2^12–2^21 within 0.2%). Both A124056 and A384336, N = 1e9 terms | `notes/07_density.md` §1 | numerical |
| Exact identities for both sequences: the pass identity, primes output initial segments [3, occ + 2], the rank bound | `notes/07_density.md` §2.1–2.3 | proof (0 readers); 2.1, 2.2 brute-force checked to N = 3e5 |
| Harmonic form of Theorem F, and: if one prime p has occ_N(p) ≥ N/(log N)^C, then #{n ≤ N : Ω(a(n)) < K_N} ≫ N/(log N)^C | `notes/07_density.md` §2.4 | proof (0 readers) |
| Ceiling of the Theorem E/F method: it can only give X ≲ N^{1/6} low-Ω times | `notes/07_density.md` §2.5 | proof (0 readers) |
| Pigeonhole lemma; for A384336 its anti-concentration hypothesis (AC), in fixed-bin form, implies (given H1) that every m ≥ 3 occurs infinitely often | `notes/07_density.md` §2.6 | proof (0 readers) |
| Statistics of D_δ (δ = 0..4, N ≤ 1e7) and of A384336 (N ≤ 1e9) | `notes/02_model.md` §2, `notes/06_a384336_H2.md` §1–§4, §6.9 | numerical |
| Every m ≥ 3 occurs infinitely often (the OEIS conjecture; Left to Solve `oeis-a384336`) | — | **open**; equivalent to R1's H2 given H1 (Theorem E5) |
| **A384336: 7 occurs infinitely often** (3–6 are Lean theorems here). The argument is due to @Valdemar1703, in the open pull request [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431). Our paper version of it is `notes/19_seven_infinite_reading.md`. The Lean file of the pull request is not copied here. Our own earlier attempts did not settle 7: Under "7 finite" the maximum is subcubic in every emitter branch except possibly E = {3,4,5,14}, but the terminal births of 3 (advance primes, fresh semiprimes) and a possibly fast 4- or 5-clock are not controlled. At least one of 7 and 12 occurs infinitely often (`notes/16_seven_disjunctions.md`) | `through_seven` in the pull request; `a384336_three_to_seven_infinite`, `records/pr281431-build/Combo.lean` (record: `records/pr281431-build/README.md`); `notes/19_seven_infinite_reading.md` (paper version; 1 AI referee, `reviews/ANS-549`: proved, with one clarification, made in the note); earlier attempts: `notes/15_seven_status.md` (status, with the refereed / light-checked / unrefereed parts), `reviews/ANS-048`, `ANS-051`–`ANS-065` | **Lean**: we compiled `through_seven` of the pull request (by @Valdemar1703) together with `a384336_H1` of `lean/`; no `sorry`, only the three standard axioms. The file of the pull request is not in `lean/`. Also a paper version, 1 AI referee |
| A384336: 8 or 12 occurs infinitely often (at least one of the two). Two cases remain, both with infinitely many primes visited exactly five times (given note 19, all but finitely many; note 20, Corollary 3). Finite computations in a local model, which imposes necessary conditions only, do not exclude either case | `notes/17_eight_or_twelve_conditional.md` §4 (numerical) | **open** |
| A384336: 8, 11 or 13 occurs infinitely often (at least one of the three). If this is false, then all but finitely many primes occur exactly five times and the count of 4 is slow at infinitely many N. Three attempts to exclude this case fail, for the reasons given in the note | `notes/20_eight_eleven_thirteen.md` §§8–9 | **open** |
| A384336: 8 occurs infinitely often. If this is false, then 4, and every other fixed value that is not a multiple of 3, has a much smaller count than 3 at almost every scale. The known lower bound for the count of 4 is only U_N^{1/2−o(1)} | `notes/21_eight_finite_four_slow.md` §6 | **open** |
| Infinitely many emitters (recurring values with no recurring proper divisor ≥ 3); equivalent to "every m ≥ 3 occurs infinitely often" (Theorem E5) | `notes/09_semiprime.md` §6 | **open** |
| A124056: every m ≥ 3 occurs infinitely often. For 3 to 10 this is proved in Lean here (7 by the transfer of the Lean proof of @Valdemar1703, 8 by a formalization of [notes/09_seven_eight.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/09_seven_eight.md) §§3–5, 9 by a formalization of [notes/11_nine.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/11_nine.md), 10 by a formalization of [notes/12_ten.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/12_ten.md)). For 11 and 12 there are paper proofs (from the method of @Valdemar1703; 1 AI referee; no Lean) in factor-counting-sequence, [notes/13_eleven.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/13_eleven.md) and [notes/14_twelve.md](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/notes/14_twelve.md) | `notes/10_parent_five.md` §4 | **open** |
| D_δ for δ ≥ 3: some value recurs / every large value occurs | `notes/02_model.md` §4 | **open** |
| Lower uniformity of the visit counts, (AC): on dyadic bins below the frontier, the smallest d·\|I\| visit counts have average ≥ c times the bin mean (true in the data; for A384336 at least as strong as the conjecture) | `notes/07_density.md` §2.6 | **open** |
| Theorem F at density strength: a lower bound on the number of low-Ω terms of the order of the integer density (for fixed k, or for Ω < K ~ log log N) | `notes/07_density.md` §4 | **open** |
| Hypotheses A–C on which coverage statements are provable | `notes/01_wall.md` §3 | conjecture (a classification, not a theorem) |

### The Lean statements

The definitions of the lag-1 class-map sequence (`lean/Landing/LGen.lean`): `c g 0 = 1`, `c g 1 = 2`, and for
n ≥ 1, `c g (n+1) = #{ j ≤ n − 1 : g (c g j) ∣ g (c g n) }`. A divisor map is `DivMap g : ∀ m ≥ 1, g m ∣ m`
(weaker than the class maps of Theorem S). With `A = OMA.S_oeis_a384336.a`:

    theoremL1 : ∀ g, DivMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s
    theoremL2 (hg : DivMap g) : ∃ M, ∀ m, M ≤ m → ∃ n, c g n = m
    emitter_outputs (hg : DivMap g) : ∃ s M, (∀ N, ∃ n > N, g (c g n) = s) ∧
        ∀ m, M ≤ m → ∃ n, 1 ≤ n ∧ g (c g n) = s ∧ c g (n + 1) = m
    a384336_H1 : OMA.R_oeis_a384336_R1.H1        -- ∃ v, {i | A i = v}.Infinite
    a384336_cofinite : ∃ M, ∀ m, M ≤ m → ∃ i, A i = m
    a384336_ge_three (hm : 3 ≤ m) : ∃ i, A i = m
    a384336_range : Set.range (fun i => A i) = {m | 1 ≤ m}
    a384336_twice (hm : 5 ≤ m) : ∃ i j, i < j ∧ A i = m ∧ A j = m
    a384336_three_four_infinite : {i | A i = 3}.Infinite ∧ {i | A i = 4}.Infinite
    five_or_six : {i | A i = 5}.Infinite ∨ {i | A i = 6}.Infinite
    infinitely_many_recurring : {v | {i | A i = v}.Infinite}.Infinite
    Parent.five_infinite : {n | FactorCounting.F n = 5}.Infinite                 -- A124056
    Parent.five_infinite_official : {n | OMA.S_mo_376929.F n = 5}.Infinite
    Parent.four_infinite : {n | FactorCounting.F n = 4}.Infinite
    Parent.six_infinite : {n | FactorCounting.F n = 6}.Infinite
    Parent.six_infinite_official : {n | OMA.S_mo_376929.F n = 6}.Infinite
    Parent.seven_infinite : {n | FactorCounting.F n = 7}.Infinite
    Parent.seven_infinite_official : {n | OMA.S_mo_376929.F n = 7}.Infinite
    Parent.eight_infinite : {n | FactorCounting.F n = 8}.Infinite
    Parent.eight_infinite_official : {n | OMA.S_mo_376929.F n = 8}.Infinite
    Parent.nine_infinite : {n | FactorCounting.F n = 9}.Infinite
    Parent.nine_infinite_official : {n | OMA.S_mo_376929.F n = 9}.Infinite
    Parent.ten_infinite : {n | FactorCounting.F n = 10}.Infinite
    Parent.ten_infinite_official : {n | OMA.S_mo_376929.F n = 10}.Infinite
    Parent.prime_crossing (x N) : Nat.primeCounting (D N x) ≤
        #{j ≤ N : F j ∣ x ∧ F j ≠ x} + occ (N + 2) 3
    lemma1 (s) (hS : {p | p.Prime ∧ 2 < p ∧ (∃ n, s ≤ cnt n p) ∧ ∀ n, cnt n p ≤ s}.Infinite) :
        ∃ v, s + 3 ≤ v ∧ v ≤ 2 * s + 3 ∧ {i | A i = v}.Infinite
    emitter_general (hv3 : 3 ≤ v) (hrec : {i | A i = v}.Infinite)
        (hmin : ∀ d, d ∣ v → 3 ≤ d → d ≠ v → {i | A i = d}.Finite) :
        ∃ M, ∀ x, M ≤ x → ∃ i, A i = v ∧ A (i + 1) = x
    slot_lemma (hx : 3 ≤ x)
        (hB : #{ j ≤ N : 3 ≤ A j ∧ A j ∣ x ∧ A j ≠ x } ≤ B)
        (ht : t ≤ N) (htx : A t = x) (S : Finset ℕ) (hS : S.card = B + 1)
        (hS5 : ∀ p ∈ S, 5 ≤ p) (hSl : ∀ p ∈ S, p ≤ A (t + 1)) :
        ∃ p ∈ S, ∃ s ≤ t, A s = x ∧ A (s + 1) = p

(The `_official` statements use the official definition `OMA.S_mo_376929.F` of `lean/OMAStatements/S_mo_376929.lean`; `nine_infinite_official`
and `ten_infinite_official` use the same definition. `hB` is written with `Finset.filter` in the file; `cnt n p` stands for `((List.range n).map A).count p`, the number
of occurrences of p among the first n terms.) In words, the Slot Lemma says: let x ≥ 3 occur at time t ≤ N.
Suppose that up to time N, terms that are proper divisors ≥ 3 of x occur at most B times. Then among any B + 1
integers in [5, A(t+1)], at least one is the successor of an occurrence of x at a time ≤ t.

For the lag-δ family (`lean/Landing/LDelta2.lean`), `a : ℕ → ℕ` is any sequence with
`a (n+1) = K a (n-δ) (a n)` for n ≥ r, where `K a m x = #{ j ≤ m : a j ∣ x }`:

    freeze_F  : for visits t₁ ≤ t of v (r ≤ t₁, δ ≤ t₁) with no proper divisor of v at indices in (t₁-δ, t-δ]:
        a (t+1) = a (t₁+1) + #{ s ∈ (t₁-δ, t-δ] : a s = v }
    freeze_F2 : the same for δ = 2 (2 ≤ t₁):
        a (t+1) + [a (t-1) = v] = a (t₁+1) + #{ s ∈ [t₁, t) : a s = v } + [a (t₁-1) = v]

Theorem L is proved in Lean only for the seed (1, 2), which is the A384336 seed. The paper version in
`notes/03_theorem.md` allows any seed.

## Corrections

All on 2026-12-05, after the two independent referee reports in `reviews/` (an AI model, OpenAI Codex, not a
human). Each corrected passage in `notes/` is marked "corrected after an independent referee report".
- **Lemma M3 was wrong as first stated** (02_model.md). It omitted visits in (t_1 − δ, t_1) and did not require the
  visits to be listed completely; counterexamples δ = 2, seed (1, 1, 1) and δ = 0, seed (1), v = 3. Replaced by the
  identities (F) and (F2), now checked in Lean.
- **Theorem L(b) (δ = 2) was not a proof as first written** (03_theorem.md §3). Besides M3: the justification of the
  window inequality 2.7(b) claimed a coverage property that is false (seed (1, 2, 1), v = 8, T = 2, N = 71); the
  seed was not handled in the pair count (now 4Q² + 2r + 2 ≤ N) or in the minimal-class step; E was described as a
  power of log N, but E = 2^{⌊L/100⌋}. The section now gives the referee's replacement proof (W2) of the window
  inequality and the completed argument.
- **Theorem L′ was an incomplete sketch** (03_theorem.md §4); it now has the delayed blocks and the window correction.
- Lemma M2: the proof did not cover δ = 0 (the statement was right).
- 06_a384336_H2.md: E1 and E2 need the index i ≥ 1 (E2 fails at i = 0); the skip count of 6 and 9 equals the visits
  of 3 between their first and last visits, not all visits of 3; "5 ∈ R" in the §6.1 table was unsupported; the proof
  of 6.2′ is reworded so that it covers infinite multiplicity; the "in particular" after Theorem 6.3 did not follow;
  Corollary 6.4 needs a(n) ≥ 3; the semiprime example needs m(p), m(q) ≤ r. Theorem E5 and the other results of §1
  and §6 were found correct.
- 06 and 07: the failure of the density hypothesis (Dens) is a numerical finding, not a proof; the wording now says so.
- Our referee reports ANS-009 and ANS-012 contained three errors, found by Codex in ANS-010 §6 and ANS-013 §9:
  - a(t) ≤ t − 2 was wrongly called false (we had used the wrong indexing);
  - we claimed that only second visits of p² output 4 (an ordinary p² outputs 4 at its first visit);
  - an incomplete emitter case split for 7.
  They are corrected in place and listed in ANS-014 §7.

## Layout

- `notes/`: working notes, each headed by its status labels.
  - `01_wall.md`: a catalogue of stopped "landing" problems and a structural model (hypotheses).
  - `02_model.md`: the family D_δ and Lemmas M1–M3.
  - `03_theorem.md`: Theorem L.
  - `04_selfcheck.md`: the self-check.
  - `05_lean_delta1.md`: the Lean proof for δ = 1, with a table comparing it to the paper proof line by line.
  - `06_a384336_H2.md`: hypothesis H2 of R1, Theorem E5, and the Slot Lemma.
  - `07_density.md`: the density of low-Ω terms (data to 1e9 for both sequences), exact identities, the N^{1/6}
    ceiling of the Theorem E/F method, and the correction to 06 §6.6.
  - `09_semiprime.md`: first occurrences of products, "5 or 6 recurs", and "infinitely many values recur" (from the
    Codex reports, with Lean status).
  - `10_parent_five.md`: A124056, 4, 5 and 6 occur infinitely often (from ANS-008 §6 and ANS-011, with the Lean
    proofs), and why the argument does not transfer to A384336.
  - `11_rates.md`: rates: the square criterion, the unconditional H ≥ N^{1/2−o(1)} (with its history), powers inside
    the counter-worlds (exponent history up to 0.2892), the two escape regimes, and what the methods cannot reach.
  - `12_adjoin.md`: adjoining a large prime (ANS-027A): 5 or 12 occurs infinitely often (Lean), and the local tables
    that survive.
  - `13_five_infinite.md`: a self-contained paper proof that 5 occurs infinitely often in A384336 (ANS-043A), every
    step marked with its Lean theorem; the whole chain is in Lean (`five_infinite`).
  - `14_six_infinite.md`: the elementary proof that 6 occurs infinitely often in A384336 (ANS-049), with its Lean
    theorems (`six_infinite`).
  - `15_seven_status.md`: the status of "7 occurs infinitely often": what "7 finite" forces, the proved partial
    results with their review status, the accounting identity, and the open question.
  - `16_seven_disjunctions.md`: at least one of 7 and 12 occurs infinitely often, the weaker statement for 7, 10, 12, and
    a variant for 7, 10, 11, 13. Paper proofs; all three are also proved in Lean. They do not settle
    the value 7 alone; for that see `19_seven_infinite_reading.md`.
  - `17_eight_or_twelve_conditional.md`: if 8 and 12 both occur finitely often, infinitely many primes are visited
    exactly five times (paper proof, also proved in Lean). It also has tables, from finite computations, of what is left of "8 or 12".
    That disjunction stays open.
  - `18_eight_twelve_sixteen.md`: at least one of 8, 12 and 16 occurs infinitely often (paper proof, also proved in Lean).
  - `19_seven_infinite_reading.md`: a paper version of the argument of @Valdemar1703 ([lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)) that 7 occurs
    infinitely often, with a table of the corresponding Lean lemmas. The Lean file itself is not copied here; the record of its build is in `records/`.
  - `20_eight_eleven_thirteen.md`: if 8, 11 and 13 all occur only finitely often, all but finitely many primes occur exactly five times
    (Corollary 3: it is enough that 8 does). Also bounds for the count of 4, and three attempts that do not settle "8, 11 or 13". Paper only.
  - `21_eight_finite_four_slow.md`: if 8 occurs only finitely often, the count of 4 is infinitely often smaller than a fixed power (below 1) of the count of 3. Paper only.
    A remark gives a second proof that 8 occurs infinitely often in A124056.
- `lean/`:
  - `Landing/`: the modules (LGen, LCounter, LClassA, LClassE, LClassA2, LClassF, LClassFCore, LClassFinal,
    LCofinite, LA384336; LDelta2 for the corrected freeze identities of the lag-δ family; LFiveSix and LEmitter for
    `notes/09_semiprime.md`; LCapacity and LInfRec for Theorem 7; PBasic, PW2, PCount, PFive, PFiveOfficial, PFour, P6W3, P6Count, P6Final, PCross, PHarm for
    A124056, `notes/10_parent_five.md`; P7Port and P7Final for 7 in A124056 (adapted from pull request #281431); P8Fast, P8Layout, P8Emit, P8Steady and P8Final for 8 in A124056; P9Fast to P9Final (eighteen modules) for 9 in A124056; P10Fast to P10Final (ten modules) for 10 in A124056; LDyadic for the dyadic two-step inequality in both sequences; LHarm2 for its
    single-logarithm form; LOccupancy for the occupancy bound and the window identity; LAdjoin, LAdjoin2, LSquare and LCubic for
    `notes/12_adjoin.md`; LReturn, LFive, LNumA–LNumD, LCross, LCross2, LCross3, LParams, LTails, LAsym, LTransfer,
    LTransfer2, LEnd, LGlue and LFinal for `notes/13_five_infinite.md`; LNumA–LNumD, LAsym, LEnd and LGlue use only
    Mathlib; LSixA–LSixD, LSixEnd and LSix for `notes/14_six_infinite.md`;
    LSevenHist, LSevenBase and LSeven for `notes/16_seven_disjunctions.md`; LSevenCtl for checks of one of its cases. The
    checks concern an abstract model of the argument. They do not show that the theorem needs all of 7, 10 and 12;
    LSlowEnd, LSlowHyp, LSlowFourth, LSlowHist, LSlowBase and LSlowMain for 7 or 12, for 7, 10, 11 or 13, and for
    `notes/17_eight_or_twelve_conditional.md`; the main theorems are in LSlowMain;
    LFifthEnd, LFifthSlow, LFifthHist and LFifthMain for `notes/18_eight_twelve_sixteen.md`).
  - `OMAStatements/`, `OMAReductions/`: copies of the Left to Solve statements (A384336, and A124056 as copied in
    factor-counting-sequence) and of R1.
  - `AxCheck.lean`: prints the axioms of the main theorems.
  - `single/oeis-a384336.R1.H1.lean`: the one-file proof of H1. It is the import closure, including the needed
    FactorCounting modules, merged into one file, in the Left to Solve step format. It is the file prepared for the
    submission PR #195846, except that one comment line was reworded.
  - `build.sh`: the build script.
- `programs/`: the C and Python programs behind the numerical claims. Each file begins with its usage. No binaries
  are included. Compile the C files with `cc -O2`.
  - `programs/check_note16.py`: the finite checks of note 16. Run it from the top folder with the note as argument:
    `python3 programs/check_note16.py notes/16_seven_disjunctions.md`. Without the argument it skips the comparison of the
    tables. It prints the results of the comparisons; its exit status is 0 even if a comparison fails.
  - `programs/check_note17.py`: the finite computations of note 17 §4. `python3 programs/check_note17.py tables` prints
    the table (seconds). `python3 programs/check_note17.py extra 22 1009` does the runs with more sources (a few seconds
    for each value given). It prints results only and compares them with nothing. The proof in note 17 does not use it.
  - `programs/check_note18.py`: the finite checks of note 18 §5. `python3 programs/check_note18.py` prints the results (under
    a second). The proof in note 18 does not use it.
  - `programs/check_note20.py`: exact checks of the two tables of note 20 §4, the finite computations of its §9, and the counts of §9.4.
    `python3 programs/check_note20.py` prints the results (a few seconds). The proofs do not need it: the tables can be checked by hand.
  - `programs/check_note21.py`: the finite case list of note 21 §4. `python3 programs/check_note21.py` prints the result (under a second). The proof does not use it.
  - `programs/referee/`: the referee's own programs and their recorded outputs (unchanged apart from a usage header).
- `records/pr281431-build/`: record of our build of the Lean file of pull request #281431 together with our `a384336_H1`: `Combo.lean`, file hash, environment, result, axioms. The Lean file itself is not included.
- `reviews/`: reports by AI models, not humans, with local file links replaced.
  - `ANS-001`, `ANS-002`: Codex as referee of our notes.
  - `ANS-003`, `ANS-005`: Codex's blind work on A384336. The main "proof" of ANS-003 rests on a fact that our request
    wrongly granted and is not a result; see the note at its top.
  - `ANS-006`: Claude as referee of ANS-005.
  - `ANS-007`, `ANS-008`: Codex on the world W_2 for A384336, and the A124056 result. ANS-008's blind condition was not
    fully met: the model read a status file of ours.
  - `ANS-009`: Claude as referee of ANS-007 and ANS-008.
  - `ANS-011`: Codex on A124056, 6 occurs infinitely often, and a criterion for general W_r.
  - `ANS-012`: Claude as referee of ANS-011.
  - `ANS-010`: Codex on A384336 under W_2 (follow-up); `ANS-013`: Codex on the obstruction at 7 for A124056, with
    unconditional by-products.
  - `ANS-014`: Claude as referee of ANS-013 (all of it) and ANS-010 (§1–§2 only). It also records the errors that
    ANS-010 and ANS-013 found in our reports ANS-009 and ANS-012, which are corrected there.
  - `ANS-017A`, `ANS-017B`, `ANS-017C`, `ANS-018`: Codex on rates (partly refereed); `ANS-020`: Claude as referee
    of ANS-018 §2–§6 and ANS-017A §2, §5.
  - `ANS-019A`, `ANS-019B`, `ANS-021A`, `ANS-021B`, `ANS-022A`, `ANS-022B`: Codex on the harmonic weight, the maximum
    value and the escape regimes (partly refereed); `ANS-024`: Claude as referee of ANS-022A (§1, §2, §4.1, §4.2,
    §4.4), ANS-021A (§2–§3) and ANS-019A (§2–§4).
  - `ANS-023A`, `ANS-023B`: Codex on the single-logarithm bound, the 1/2 barrier, and the transfer outside S;
    `ANS-026`: Claude as referee of ANS-023A §2–§6 and ANS-023B §1–§6.
  - `ANS-025A`, `ANS-025B`: Codex on the upper bound for U under W_2, exact counter windows, and the isolated
    3-branch; `ANS-028`: Claude as referee of ANS-025A §2–§6 and ANS-025B §1–§7.
  - `ANS-027A` (blind), `ANS-027B`: Codex on local delivery mechanisms and on pseudo-trajectories; `ANS-030`: Claude
    as referee of ANS-027A (Lemmas 1–3, Theorems 4–5, Corollary 6) and a light check of ANS-027B.
  - `ANS-029A`, `ANS-029B`, `ANS-031A`, `ANS-031B`: Codex on closed values, sparse exceptions, the Chen step and
    ticks; `ANS-032`: Claude as referee of their main claims.
  - `ANS-033A`, `ANS-035A`, `ANS-035B`: Codex on the cubic clock bound and fresh triples; `ANS-033B`: Codex on
    A124056 (not refereed); `ANS-034`, `ANS-036`: Claude as referee of ANS-033A §2, of the inputs of the cubic bound,
    and of ANS-035A/B.
  - `ANS-037`: Codex on weighted moments of the 2,3-smooth family and on repeat arrivals; `ANS-038`: Claude as
    referee. `ANS-039`: Codex on extraction at the V-scale (the lower end of the window); `ANS-040`: Claude as referee.
  - `ANS-041`: Codex on the four-way split and the padded array (context; not refereed). `ANS-043A`: Codex, the
    maximal-counter return lemma and the contradiction with "5 occurs finitely often"; `ANS-042`: Claude as referee
    of it. `ANS-043B`: Codex on a parallel route (not refereed). `ANS-045`: Codex, an independent hostile audit of the
    whole chain (not refereed). `ANS-044`: an independent Claude instance, a third audit of the whole chain.
  - `ANS-047`: Codex, a first attempt at 6 (unresolved; context). `ANS-049`: Codex, the elementary proof that 6
    occurs infinitely often; `ANS-046`: Claude as referee of it.
  - `ANS-051`, `ANS-053`, `ANS-055`, `ANS-057`, `ANS-059`, `ANS-061`, `ANS-063`, `ANS-065`: Codex on the value 7
    (all unresolved overall); `ANS-048`: Claude as referee of ANS-055 §§1–7.3 (correct), with light checks of
    ANS-061 Theorem 4 and ANS-063 Corollary 2. The other parts are not refereed.
  - `ANS-513`: Codex as referee of the paper proof for "7, 10 or 12"; `ANS-518`: Codex on the Lean statement of the same
    result (no rebuild). `ANS-514`, `ANS-516`: Codex as referee of the first version of "7 or 12", with the repair of the
    pair bound; `ANS-520`: Codex as referee of the corrected proof, of "7, 10, 11 or 13" and of a draft of note 16.
  - `ANS-529`: Codex as referee of the conditional theorem of note 17. It read an earlier Japanese text of the proof; its
    line references are to that text, which is not included here.
    `ANS-532`: Codex on the English text of note 17 and on the tables of its §4, which it reproduced with
    `programs/check_note17.py` (correct).
  - `ANS-537`: Codex on the Lean statements and the proof route for 7 or 12, for 7, 10, 11 or 13, and for the theorem of
    note 17 (correct; no rebuild by the referee). It read the files under their earlier names, without the L (SlowMain for
    LSlowMain).
  - `ANS-539`: Codex as referee of the paper proof of note 18 (proved), with a separate enumeration of the finite checks.
    `ANS-544`: Codex on the Lean statement and the proof route for the same theorem (correct; no rebuild by the referee). It read
    the files under their earlier names, without the L and with "Fifth/" as folder (Fifth/Main for LFifthMain).
  - `ANS-549`: Codex as referee of the paper version of the argument for 7, note 19 (proved, with one clarification about the
    comparison with the pull request, made in the note). It read the Lean file of the pull request as text only; it did not build it.
  - `ANS-554`, `ANS-556`: Codex as referee of the results of note 20 (main results proved; one change of wording, and corrections to two side
    remarks). It read two earlier Japanese texts; its line references are to those texts, which are not included here.
    `ANS-561`: Codex on the English text of note 20 (correct, except for the description of a computed list in §9.3, corrected in the note).
    The report on Corollary 3 of note 20, `ANS-566`, is in the repository factor-counting-sequence ([`reviews/ANS-566-a124056-seven-eight.md`](https://github.com/jacksundaynature/factor-counting-sequence/blob/main/reviews/ANS-566-a124056-seven-eight.md)).
  - `ANS-584`: Codex as referee of note 21 (proved after one repair of a definition; one clarification of a remark; both made in the note).

## Building the Lean code

The code uses Lean v4.33.1 and the Mathlib revision pinned in factor-counting-sequence (`lean/lakefile.toml`
there).

    git clone https://github.com/jacksundaynature/factor-counting-sequence
    cd factor-counting-sequence/lean && lake exe cache get && lake build && cd -
    FC_LEAN=$PWD/factor-counting-sequence/lean ./lean/build.sh

`build.sh` compiles the modules of this folder one at a time with `lake env lean`, run inside `$FC_LEAN`. The .olean
files go to `lean/.build`. The last step runs `AxCheck.lean`, whose ninety-two lines should each end in
`[propext, Classical.choice, Quot.sound]`.

The module P6Final needs about 20 GB of memory and LAdjoin about 7 GB; each of the others needed less than 7 GB.

How this was tested (2026-12-06):
- `build.sh` was run end to end in its second mode, which calls `lean` directly: `BASE_LEAN_PATH` pointed at the
  Mathlib build of the pinned revision, and `FC_OLEAN` at the FactorCounting .olean files, with a fresh output
  folder. All modules built, and AxCheck printed exactly the three axioms for all seventy-six theorems.
- The `lake env` mode (the commands above) was not run as written.
- The single file was compiled by itself, with the statement and reduction inlined, with zero errors.

Added on 2026-12-24: LSevenHist, LSevenBase, LSeven, LSevenCtl and the new `AxCheck.lean` were compiled against the
.olean files of the other modules. The changed `build.sh` was then run end to end in its second mode, in a fresh clone of
this repository (the version before note 16) with the new and changed Lean files copied in: `BASE_LEAN_PATH` pointed at the
Mathlib build of the pinned revision, and `FC_OLEAN` at the twenty-seven modules of factor-counting-sequence that are needed
here, built from a fresh clone of its public repository. All sixty-three modules built, and AxCheck printed exactly the three
axioms for all seventy-seven theorems. The `lake env` mode was not run.

Added later on 2026-12-24: LSlowEnd, LSlowHyp, LSlowFourth, LSlowHist, LSlowBase, LSlowMain and the new `AxCheck.lean`.
They were compiled one at a time against the .olean files of the other modules, which were built as described in the
previous paragraph. AxCheck printed exactly the three axioms for all eighty-two theorems. The changed `build.sh` was not
run end to end.

The coordinating Claude instance, separately from the instance that wrote these files, rebuilt the original modules from
scratch against the published build (the same .olean files) on 2026-12-24 JST. All compiled, and the four main theorems
depend only on propext, Classical.choice and Quot.sound. The original modules are the six files under their earlier names,
without the L. The published files differ from them only in these names (file names, import lines, one comment) and in
the closing lines that print the axioms, which were removed.

Added after that on 2026-12-24: LFifthEnd, LFifthSlow, LFifthHist, LFifthMain and the new `AxCheck.lean`. They were
compiled one at a time against the .olean files of the other modules. AxCheck printed exactly the three axioms for all
eighty-four theorems. The changed `build.sh` was not run end to end. The coordinating Claude instance also ran it for the ten modules LSlowEnd to LFifthMain and for AxCheck, in a copy of the published form of this repository, on 2026-12-24 JST. All compiled, and AxCheck printed exactly the three axioms for all eighty-four theorems. The coordinating Claude instance, separately from the
instance that wrote these files, also rebuilt the original four modules on 2026-12-24 JST. All compiled, and the theorem of note 18
depends only on propext, Classical.choice and Quot.sound. The published files differ from the original modules only in names
(file names, import lines, one comment) and in the closing lines that print the axioms, which were removed.

The Lean file of pull request #281431 (7 occurs infinitely often) is not part of this folder and `build.sh` does not build it. We compiled it
against the modules of this folder on 2026-12-24; see `records/pr281431-build/README.md`.

Added later on 2026-12-24: P7Port and P7Final (7 occurs infinitely often in A124056, adapted from that file), and the new `AxCheck.lean`.
In a fresh clone of this repository with these changes applied, `build.sh` was run in its second mode for the modules that P7Final needs
(OMAStatements/S_mo_376929, PBasic, PW2, PCount, PFive, PFour, P7Port, P7Final), one at a time, against the .olean files of the pinned Mathlib
revision and of factor-counting-sequence. All compiled without errors, each in less than 25 s and with less than 6.2 GB of memory. P7Port and P7Final
gave no warnings. The two new theorems depend only on propext, Classical.choice and Quot.sound. The full AxCheck was not rerun, because P6Final needs about 20 GB.

Added later on 2026-12-24: P8Fast, P8Layout, P8Emit, P8Steady and P8Final (8 occurs infinitely often in A124056), and the new `AxCheck.lean`.
In a fresh clone of this repository with these changes applied, `build.sh` was run in its second mode for the modules that P8Final needs
(those listed in the previous paragraph, then P8Fast, P8Layout, P8Emit, P8Steady, P8Final), one at a time, against the same .olean files.
All compiled without errors, each in less than 25 s and with less than 6.5 GB of memory. The five new modules gave no warnings.
The two new theorems depend only on propext, Classical.choice and Quot.sound. The full AxCheck was not rerun, for the same reason.

Added later on 2026-12-25: P9Fast, P9Base, P9Emitter, P9Limit, P9Good, P9Grid, P9Prob, P9Window, P9Events, P9Sample, P9SampleMain, P9Deter,
P9Params, P9Asym, P9Choose, P9Conseq, P9Stages and P9Final (9 occurs infinitely often in A124056), and the new `AxCheck.lean`.
In a fresh clone of this repository with these changes applied, `build.sh` was run in its second mode for the modules that P9Final needs
(those that P8Final needs, then P8Fast to P8Final, then the eighteen new modules in the order of `build.sh`), one at a time, against the same .olean files.
All compiled without errors. P9Choose took 112 s and 6.4 GB of memory; each of the others took less than 25 s and less than 6.7 GB.
The eighteen new modules gave no warnings. The two new theorems depend only on propext, Classical.choice and Quot.sound.
The full AxCheck was not rerun, for the same reason.

Added later on 2026-12-25: P10Fast, P10Base, P10Params, P10Sample, P10Choose, P10Conseq, P10Pair, P10Triple, P10Triple5 and P10Final
(10 occurs infinitely often in A124056), and the new `AxCheck.lean`.
In a fresh clone of this repository with these changes applied, `build.sh` was run in its second mode for the modules that P10Final needs
(those that P9Final needs, then the ten new modules in the order of `build.sh`), one at a time, against the same .olean files.
All compiled without errors. P9Choose took 109 s and 6.0 GB of memory, P10Choose 108 s and 6.0 GB, P10Fast 43 s and 6.9 GB; each of the others
took less than 25 s and at most 6.3 GB. The ten new modules gave no warnings. The two new theorems depend only on propext, Classical.choice and Quot.sound.
The full AxCheck was not rerun, for the same reason.

## License and credits

Apache License 2.0 (`LICENSE`). See `NOTICE` for third-party material. Produced with Claude (AI-assisted); the human
owner of this repository decided to publish it.
