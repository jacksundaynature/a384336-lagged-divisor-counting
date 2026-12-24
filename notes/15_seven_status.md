# 15. Does 7 occur infinitely often in A384336? — status (2026-12-06)

This is a status note, not a proof. Values 3–6 are settled. 3 and 4 recur by the earlier Lean results, 5 recurs by
`five_infinite` (note 13) and 6 by `six_infinite` (note 14). **7 was the first open value when this note was written.**

> Update (2026-12-24): note 16 proves that at least one of 7 and 12 occurs infinitely often. That does not
> settle 7 itself. An open, unmerged pull request, [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431)
> (by @Valdemar1703, opened on 2026-12-13), has a Lean proof that 7 occurs infinitely often. We built the Lean
> file together with our proof of its hypothesis, and it compiles (`records/pr281431-build/README.md`). We also wrote a paper version of its argument (note 19), and one AI referee checked it (`reviews/ANS-549`: proved). By that
> argument the answer to the question of this note is yes, and F_7 is false. The statements below that assume F_7 are unchanged as
> implications, but then they say nothing about the sequence itself. The rest of the text, including §4, is kept as a record of our
> own attempts.

All reports cited below were written by AI systems:
- ANS-051 … ANS-065 by OpenAI Codex;
- the referee report ANS-048 by Claude.

No human has checked any of them. "Refereed" means checked line by line by Claude in ANS-048. "Light check" means
read for logical validity, without re-deriving every estimate. "Unrefereed" means read only to extract the
statement.

Notation:
- 1-based positions; C_N(x) counts the occurrences of x up to N.
- U, V, Z, Y are the counts of 3, 4, 5, 6.
- M_N is the maximum value up to N.
- F_7 means "7 occurs only finitely often".
- E is the full emitter set: the recurring values with no recurring proper divisor.
- S_E = ∪_{e∈E} eℕ, and δ_E = dens(ℕ \ S_E).

## 1. What F_7 forces

**Visits of primes** [ANS-051 §1; elementary; the same argument as note 14 §3]. The k-th visit of a large prime
outputs k + 2, so the fifth visit would output 7. Hence all but finitely many primes have at most four visits. Every
emitter delivers every large integer once, so a large prime has |E| compulsory arrivals plus at most
f = 4 − |E| further arrivals.

**Emitters** [ANS-051, executive summary].
- E ⊇ {3, 4, 5}, so 3 ≤ |E| ≤ 4.
- There are two branches:
  - **three emitters**, E = {3, 4, 5}, with one free prime slot (f = 1);
  - **four emitters**, E = {3, 4, 5, e}, saturated (f = 0). Here e is a recurring value with no recurring proper
    divisor and outside 3ℕ ∪ 4ℕ ∪ 5ℕ: a prime ≥ 11 or a composite such as 14 or 22.

**Forbidden outputs.**
- 7 is finite by hypothesis.
- Every fixed value outside S_E is finite. Its minimal recurring divisor would be an emitter, so it would lie in S_E.
- So after some time, outputs such as 7, 11, 13, 14, 17, … are absent, apart from the fourth emitter and its
  multiples.

**Free-slot budget** [ANS-055 Lemma 1; refereed, ANS-048 §1]. For every finite set 𝒫 of large primes, non-emitters
output members of 𝒫 at most f·|𝒫| times over their whole lifetime. This holds whether or not the compulsory
deliveries have happened yet.

## 2. Proved partial results

| Result | Hypothesis | Source | Status |
|---|---|---|---|
| Ordered clock inequalities C_N(k+2) ≥ π(c_k) − 2 for the sorted emitter clocks c_1 ≥ c_2 ≥ c_3 | none | ANS-051; also note 14 §2 (Lean for three streams: `Six.clock_V`, `clock_Z`, `clock_UZ`) | Lean (three-stream form) |
| Completed prime lifetimes B_N satisfy binom(B_N, 2) ≤ U + V + Z + Y + C(8) + C(9) + C(10); with four emitters the minimum clock is O(√U (log U)²) | F_7 | ANS-051, ANS-063 (5) | light check (ANS-048 §7) |
| **Free-slot analytic chain**: M_N ≤ U^{1+ρ_E+ε} eventually, in every world F_m, ζ(ρ_E) = 1/(1 − δ_E) | F_m, any free slots | ANS-055 Thms 5, 8 | **refereed: correct** (ANS-048) |
| For E = {3, 4, 5}: 1 + ρ_E = 2.9774 < 3, so every late composite predecessor of 3 is a fresh semiprime | F_7, three emitters | ANS-055 §7.1 | **refereed: correct** (ANS-048 §6) |
| Only O(√(U log U)) fresh composite predecessors of 3 seen by N have had any compulsory delivery by N | F_7, three emitters | ANS-055 §7.3 | refereed: correct |
| The analytic exponent with a fourth emitter e is subcubic iff e is odd ≥ 53 or even ≥ 34 | F_7, four emitters | ANS-053 | unrefereed |
| A fourth emitter is slow: C_N(e) = O(√U (log U)⁴); for e ∉ {13, 14}, O((log U)² (log log U)³) | F_7, four emitters | ANS-063 Cor. 2, ANS-061 Thm 3 | Cor. 2: light check; the rest unrefereed |
| **Slow-emitter removal**: a polylogarithmically slow emitter can be dropped from the density computation, giving M_N ≤ U^{1+ρ₀+ε} with ζ(ρ₀) = 5/3 | F_7, four emitters | ANS-061 Thm 4 | light check |
| Subcubic maximum in every F_7 branch except possibly E = {3, 4, 5, 14} (e = 13 closed by a two-horizon product dichotomy) | F_7 | ANS-061 Cor. 5, ANS-063 §4 | unrefereed (e = 13 step); the rest as above |
| **Fixed-rank advance-prime exclusion**: for every fixed K, liminf log(2 + A_K(N))/log U ≤ 2^{−1/3}, where A_K counts advance-prime first arrivals supplied by sources of rank ≤ K | F_7, three emitters | ANS-057 | unrefereed |
| Fresh-semiprime deliveries at clock u have suppliers of rank ≥ (1 − o(1)) log u/log log u | F_7, three emitters (uses ANS-055) | ANS-057 | unrefereed |
| **Predecessor-rank bounds**: late predecessors of 4, 5, 6 have at most 5, 8, 11 prime factors (≤ 3 for 5 and 6 in a sharper form); a fourth prime arrival after all compulsory ones comes from outside 3ℕ ∪ 4ℕ ∪ 5ℕ | F_7, three emitters (extended to four emitters except 13, 14 in ANS-061) | ANS-059 | unrefereed |
| **Window bound**: for each prime p ≥ 7, at most P_{p+1} (the (p+1)-st prime) first-4 semiprime births use p while C(p) = 1 and V > U; during each, U ≤ p − 3 | none (window part) | ANS-065 | unrefereed |
| A fast 4-clock V_N ≥ cU log U requires Θ(U log U) composite-4 births, almost all first visits to semiprimes with one factor seen once and the other unseen | F_7, subcubic branches | ANS-063 | unrefereed |

The F_7 analytic exception list shrank over the sequence of reports:
- ANS-053: 15 fourth emitters had no subcubic bound, and the three-emitter case had no analytic bound at all
  (unsaturated).
- ANS-055: closes the three-emitter case.
- ANS-061: leaves only e ∈ {13, 14}.
- ANS-063: leaves only {3, 4, 5, 14}.

## 3. The accounting identity (three emitters)

**Frontier.** At arrival horizon H, the emitter frontier is
d_H = max(C_{H−1}(3) + 2, C_{H−1}(4) + 4, C_{H−1}(5) + 2).
Every large prime ≤ d_H has received an emitter delivery by H [ANS-055 (42); refereed].

**Predecessors of 3.** Each late occurrence of 3 has a fresh predecessor x with F(x) = 4, and x is of one of two
kinds:
- a prime at its first visit;
- a fresh semiprime (by the subcubic bound, three-emitter case).

**First-visit primes.** These are either below the frontier, or **advance primes**: primes visited before any
emitter delivered them, which needs the free slot.

**The identity.**
- Let I_N be the cumulative advance-prime births whose 3 occurs by N.
- Let R_N be those among them later overtaken by the frontier (p ≤ d_{N−1}).
- Let S_{2,N} be the fresh-semiprime predecessors of 3.

Then
  **U_N = π(d_{N−1}) + I_N − R_N + S_{2,N} + O(1)**
[ANS-057 (26)–(27), ANS-059 (20); the form U = π(d) + A + S₂ + O(1) of ANS-055 (43) has A = I − R].

**The backlog correction.** The current backlog A_{N−1} = I_N − R_N counts visited primes still beyond the frontier.
It is not the cumulative number of advance births. Each caught-up advance prime later receives an emitter delivery
as its second visit, which outputs 4, so R_N ≤ V_N [ANS-059, ANS-057 §6.1; unrefereed].

**Lower bounds on the terms.**
- From the clock inequalities, d = O(U log U).
- So π(d) = O(U), but not o(U).
- Nothing yet bounds the backlog, or S₂, by a small multiple of U.

## 4. The open question

To prove that 7 recurs, one needs a terminal deficit:
π(d_{N−1}) + I_N − R_N + S_{2,N} < U_N − O(1) at some large N.

- **If max(V, Z) stays O(U)**, then d ≤ (1 + o(1))U up to constants, so π(d) = O(U/log U) = o(U). The whole weight
  falls on the terminal births: advance primes and fresh semiprimes.
- **If max(V_N, Z_N) ≥ c·U_N log U_N persists**, then π(d) is a positive fraction of U. Each such horizon needs
  Θ(U log U) composite births of 4 (or 5), and their suppliers need counter mass Ω(U (log U)²) [ANS-063]. The
  available return and occupancy bounds still permit this.

**Whether such a fast 4- or 5-clock can persist is the first open point** [ANS-063, line 22: UNRESOLVED].

The second point is the **terminal births** themselves. Fresh semiprimes can have complete local histories that
never output 4, 5 or 6: (3, 8, 9, 12), and (3, 8, 9, 12, 15) with four emitters [ANS-059, ANS-053]. So no local
charge to the slow clocks exists. Bounded predecessor rank bounds the type of the suppliers, not their number
[ANS-059].

**"Average congestion does not imply congestion at primes"** [ANS-065 §5]. One might hope that many returns into a
narrow window above U must hit primes often enough to overload the free slot. ANS-065 gives an explicit relaxation
in which Θ(log u) arrivals per clock value land in a window of width three, all on composite integers. Any argument
of that kind therefore needs an additional arithmetic distribution theorem for the return targets, beyond counting.
ANS-065 also shows that the actual return window is not narrow: deliveries of multiples of 12 return to at least
U + V + 5.

In short, the analytic side (the maximum bound) is essentially closed, apart from the single four-emitter case
e = 14. What is missing is a counting or distribution statement showing that the terminal births of 3 (advance
primes plus fresh semiprimes) cannot supply all but o(U) of the 3's. Equivalently, a fast 4- or 5-clock must be
ruled out, together with the matching terminal deficit.
