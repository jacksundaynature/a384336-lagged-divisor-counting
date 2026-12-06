# Adjoining a large prime: compulsory arrivals at forced divisor states

> **Provenance.** The method and results are due to an independent AI model (OpenAI Codex), working blind, without
> our notes (`reviews/ANS-027A-rate.md`); §6–§8 come from its later reports. Claude refereed them (`reviews/ANS-030-claude-referee-of-ANS-027A.md`)
> and formalized the core in Lean (`lean/Landing/LAdjoin.lean`). Neither AI is a human referee.

Date: 2026-12-06. Sequence: OEIS A384336, a(1) = 1, a(2) = 2, a(t+1) = #{j ≤ t − 1 : a(j) | a(t)}, which is
Σ_{d | a(t)} C_t(d) − 1 with C_t(x) the number of j ≤ t with a(j) = x. In Lean the sequence is 0-based.

Status labels as in the README: **Lean**, **proof** (with the number of readers), **numerical**, **open**.

## 1. Setting

Assume, for contradiction-style arguments, that **5 occurs only finitely often** (in the earlier notes this is
the counter-world W₂; here it is the only hypothesis). After the first five terms the counts of 1 and 2 are frozen
(3 and 2), so:

- the j-th visit of an odd prime outputs j + 2, of 4 outputs j + 4; outputs of every source strictly increase;
- 3 delivers every m ≥ 3 and 4 delivers every m ≥ 5 (Lean `three_emits`, `four_emits`); write A(m), B(m) for the
  two delivery positions; both streams are increasing in m.

**Lemma 1** [Lean for the values used; proof, 1 AI referee]. Large primes occur exactly twice (a third visit
outputs 5), and every fixed value outside S = 3ℕ ∪ 4ℕ occurs finitely often (its least recurring divisor ≥ 3 would
emit every large integer and give large primes a third visit). This is **pointwise**: it gives one cutoff for any
fixed finite set of forbidden outputs (here 5, 7, 10, 11, 13, 14, 17, …), never a uniform statement about the
infinite set outside S. Since a(t) ≤ t − 1, every visit of a value larger than the cutoff time comes after it, so the
cutoff is uniform in the primes used below.

## 2. The small tables

**Lemma 2** [proof, 1 AI referee; re-enumerated by the referee's program `programs/check_ans030_tables.py`]. For
large primes p ≠ q, the successor at the j-th visit is 4 + j + C(p) for 2p, 2 + j + C(p) for p², and
2 + j + C(p) + C(q) for pq. Requiring all outputs in S, a visit with all factor counts ≥ 1 (the arrival from 3)
and one with all factor counts 2 (the arrival from 4) leaves exactly 12 count arrays: 2p: (1,2), (1,2,2);
p²: (1,2), (0,0,1,2), (0,0,1,2,2); pq: (3,4), (0,2,4), (0,4,4), (1,2,4), (1,4,4), (3,4,4), (0,0,1,2,2,4).

If p is fixed and q is large (depending on p), all visits of pq come after p is finished, so only (3,4) and (3,4,4)
remain: pq is never visited before q, and at most once while q has one visit.

## 3. The two streams separate

**Lemma 3** [Lean; proof, 1 AI referee]. If 5 is finite, V = o(U), where U, V are the counts of 3 and 4. Hence for
each fixed k, A(kq) < B(q) for all large primes q: 3 delivers kq before 4 delivers q.

- π(V) ≤ U + O(1): every prime ≤ V + 4 has been delivered, and its first visit outputs 3 (unconditional).
- π(W) ≤ U + O(1) for the count W of 6: the j-th visit of 6 outputs 4 + j + U, so its counter climbs one level
  at each visit of 3 or 6; a large prime level reached at a visit of 6 would be a third visit of that prime.
- For large primes p < q ≤ min(U, V), the first visit of pq precedes the completion of both (otherwise it outputs 7)
  and outputs 3, 4 or 6; so the number of such pairs is at most U + V + W + O(1).
- In Lean the asymptotics use only n³ ≤ π(n)⁴ for n ≥ 2³⁰ (from 2ⁿ ≤ (n + 1)·lcm(1, …, n) ≤ (n + 1)·n^{π(n)});
  this already gives min(U, V) ≲ U^{8/9}. Lean: `Adjoin.lemma3`, `Adjoin.sep`.

## 4. The method: a compulsory arrival at a forced divisor state

**Theorem 4** [2p part: Lean `Adjoin.mu2p`; pq part: the step μ(pq) ≠ 3 in Lean (`Adjoin.mu_pq_ne3`), the visit-count table on paper, 1 AI referee]. If 5 is finite, then for all large primes
μ(2p) = 2, and μ(pq) ∈ {2, 6}.

The idea: suppose μ(2p) = 3 and multiply by a much larger prime q. At the j-th visit of 2pq the successor is
9 + j + D with D = C(q) + C(2q) + C(pq) (the 9 is 3 + 2 + μ(p) + μ(2p) − 1). Before 4 delivers q, each of q, 2q, pq
has at most one visit, so D ≤ 3; a first visit then must output 12 (D = 2), and a second would output 13 or 14.
But 3 delivers 2pq **after** q, 2q, pq and **before** 4 delivers q (Lemma 3), i.e. at a visit with D = 3 exactly —
which can be neither a first nor a later visit. Merely knowing that 2pq is visited twice would not give this; the
contradiction comes from the time and divisor state of the compulsory delivery.

## 5. What survives

**Theorem 5** [proof, 1 AI referee; re-enumerated by program]. With the separated parameters, the complete local
histories of the target are (subscripts: A, B the deliveries from 3 and 4, E an extra arrival):

| family | histories |
|---|---|
| 2pq (p fixed, q large); pqr with μ(pq) = 2 | 12_A 16_B; 12_A 15_E 16_E 18_B |
| pqr with μ(pq) = 6 | 16_A 20_B; 16_A 20_B 21_E; 16_A 20_E 21_B; 16_A 18_E 21_B; 15_E 16_E 18_A 20_E 21_E 24_B |
| p²q, μ(p²) = 2 | 9_A 12_B |
| p²q, μ(p²) = 4 | 9_E 12_A 15_B; 9_E 12_A 15_B 16_E; 9_E 12_A 15_E 16_B |
| p²q, μ(p²) = 5 | 12_A 15_B; 12_A 15_B 16_E; 12_A 15_E 16_B |

Every row contains both compulsory deliveries and only outputs in S, so these local models give no contradiction;
the extra arrivals (E) are not bounded by any argument found so far.

**Corollary 6** [Lean]. **5 or 12 occurs infinitely often, and 5 or 16 occurs infinitely often** (Lean
`Adjoin.five_or_twelve`, `Adjoin.five_or_sixteen`, no hypothesis): both histories of 2pq contain 12 and 16 (for 16 the
proof uses μ(2q) = μ(pq) = 2 for large q and the forbidden value 17). Distinct q give distinct positions.

## 6. Closed values and sparse exceptions (ANS-029A, ANS-029B, ANS-031A, ANS-031B)

> These results are due to the same independent AI model (OpenAI Codex), `reviews/ANS-029A-rate.md`,
> `ANS-029B-rate.md`, `ANS-031A-rate.md`, `ANS-031B-rate.md`; Claude refereed the main claims
> (`reviews/ANS-032-claude-referee-of-ANS-029-031.md`). All assume that 5 occurs finitely often. [proof; 1 AI referee]
> unless marked otherwise; "given V ∼ √U" marks the use of an earlier result (ANS-010) that was refereed only in part.

A value m ≥ 5 is **closed** if it occurs exactly twice; its visits are then exactly the deliveries A(m), B(m). A
source other than 3 and 4 can never output a closed value (that would be a third arrival). This "exact avoidance"
holds at every time and drives everything below.

- **Labelled histories** of large prime squares and semiprimes (ANS-029B §4): r² has 4_A 6_B or one of four
  exceptional rows; rs has 6_A 8_B, or 3_E 4_E 6_E 8_A 9_E 12_B, or 3_E 4_E 6_E 8_E 9_A 12_B. For r < s:
  A(rs) < B(s), and rs is exceptional exactly when A(rs) < B(r) (ANS-029B (4), (5)).
- **The 4-clock** (ANS-029B (8)): c√U/log U ≤ V ≤ C√U, from the semiprime timing and the square table.
- **Exceptions are sparse** (ANS-029B (9)): at most O(Y^{1/4}) semiprimes ≤ Y with both prime factors above a fixed
  cutoff are not closed (each such value outputs a 4 before its smaller prime is delivered). So the certified closed
  set (large primes, their doubles, closed rough semiprimes) has counting function ∼ X log log X/log X (ANS-029A
  (16)).
- **Cumulative skipping** (ANS-029A (25)–(27)): every source x ≥ 5 satisfies Q(C_N(x)) ≤ R_x(N) + β_x, where Q counts
  closed values and R_x is the count of the proper divisors ≥ 3 of x. Consequences: C(6), C(9) ≤ (1 + o(1))U log U/
  log log U, C(8) ≤ (1 + o(1))V log V/log log V, and lower bounds of the same order for 6 and 8 from the closed
  semiprimes (ANS-029A (28)–(31)).
- **A uniform lifetime bound** (ANS-031A Theorem 6): μ(y) ≤ C^{Ω(y)+1}(Ω(y)!)² for every y outside S = 3ℕ ∪ 4ℕ,
  with one constant C; the uniformity comes from the single fixed closed set and exact avoidance.
- **Closedness results**: prime cubes p³ with closed p² are closed (ANS-029A (14), given V ∼ √U); semiprimes pq with
  q ≥ (1 + ε)p are closed (ANS-029A (12), given V ∼ √U). The local "two-visit word" criterion does not characterize
  closedness: for every squarefree rank ≥ 3 the local language has other words (ANS-031A Theorem 4).

## 7. The Chen step

If the first visit of 3p is its delivery by 3, that visit outputs 3p + 2, delivered by 3p (an extra arrival), so
3p + 2 cannot be closed. By the linear-form Chen theorem — for fixed pairwise coprime a, c ≥ 1, b ≠ 0 with 2 | abc,
≫ t/(log t)² primes p ≤ t have ap + b = c·s with s a product of at most two primes, each > t^{3/11} — there are
≫ X/log² X primes p ≤ X with 3p + 2 prime or a rough semiprime. Primes are closed, 3p + 2 is not a square (≡ 2 mod
3), and nonclosed rough semiprimes are O(X^{1/4}). Hence (ANS-029B (11)):

    #{p ≤ X : 3p has an extra arrival before its delivery by 3} ≫ X/log² X.

The same idea with 2p + 3 and the doubled-semiprime histories gives ≫ X/log² X primes with an extra arrival at 4p
before B(4p) (ANS-031B (14), given V ∼ √U).

**Citation status.** The Chen theorem is used in the form of Theorem 6 of Garcia–Luca–Shi–Udell, arXiv:1906.05927
(the referee read that statement; it matches), which attributes it to Friedlander–Iwaniec, *Opera de Cribro*,
Theorem 25.11. The primary source was not checked.

## 8. Ticks

Let a tick be the stretch between consecutive occurrences of 3 (ANS-031B §6). A tick contains exactly one delivery
by 3 and as many deliveries by 4 as it contains 4s; among the first H ticks only O(√H) contain a 4 (given V ∼ √U).
Within one late tick, each of 6, 9 and every 3q (q a large prime) is visited at most u^{0.525+o(1)} times
(Baker–Harman–Pintz: a prime in [x − x^{0.525}, x] for large x, and large primes are closed). This cannot be summed
over all q; no bound on the average tick length below u follows.

## 9. The cubic clock bound (ANS-033A §2)

> Due to the same AI model (`reviews/ANS-033A-rate.md`); refereed by Claude (`reviews/ANS-034-claude-referee-of-ANS-033A-sec2.md`, `reviews/ANS-036-claude-referee-of-the-W2-inputs.md`).

**Theorem** [proof; 1 AI referee: correct]. If 5 occurs finitely often, then
**U_N ≤ (N/2)^{1/3}(1 + o(1))** and M_N ≥ U_N³(1 − O(1/log U_N)).

- Almost every occurrence of 3 (all but π(U + 2) + O(M^{1/4})) is preceded by a **fresh** value x with exactly three
  prime factors, all larger than u + 2 (u the count of 3 at that time): the predecessor x of 3 is visited for the first
  time with no visited proper divisor; prime predecessors number π(U + 2) + O(1); fresh x with two prime factors receive
  an extra arrival, so they are not closed, and there are only O(M^{1/4}) of them (§6); Ω(x) ≥ 4 is impossible late.
- So x > (u + 2)³, and the occupancy bound 2a(t+1) ≤ t + τ(a(t))² (Lean) at the last such event gives N ≥ 2U³(1 − o(1)).

| Input | Status |
|---|---|
| Recurrence facts; 3 and 4 emit consecutively | Lean |
| Large primes closed and never output by other sources; small primes ≥ 5 finite | Lean (`Adjoin.primes_le_two`, `no_third_delivery`, `no_new_emitter`) |
| Crossing estimate and transfer H ≤ U^{ρ+o(1)} (ANS-019A §4) — its only W_2 inputs are the Lean facts above | proof, 1 AI referee (ANS-024, ANS-036) |
| Improved transfer H ≤ U^{(ρ+γ)/2+o(1)} (ANS-039) | proof, 1 AI referee (ANS-040) |
| H ≥ N^{1/2−o(1)}, occupancy bound | Lean (`Harm2.harm2_a384336`, `Occupancy.occupancy_a384336`) |
| The cubic bound in finite form, 2(U − E + 2)³ ≤ N + T² (no Ω ≤ 3 needed); E ≤ π(U + V + 4) + O(1) + (the count above) | Lean (`Adjoin.cubic_bound`, unconditional; `Adjoin.Ecount_bound`) |
| E = o(U), i.e. U ≥ N^{c} with some c > 1/4 (from the transfer) | proof, 1 AI referee; **not in Lean** — the only remaining paper step of the cubic bound |
| 3 delivers before 4 (V = o(U)) | Lean (`Adjoin.lemma3`, `Adjoin.sep`) |
| Visit counts of pq: μ(pq) ∈ {2, 6}; A(pq) < B(q); pq closed iff B(p) < A(pq) | Lean (`Adjoin.pq_two_or_six`, `Adjoin.A_pq_before_B`, `Adjoin.pq_closed_iff`) |
| Visit counts of p²: μ(p²) ∈ {2, 4, 5}; a non-closed p² or pq outputs 4 at its second visit, before its smallest prime appears | Lean (`Adjoin.sq_two_four_five`, `Adjoin.sq_second_visit`, `Adjoin.pq_second_visit`) |
| V ≤ C√U (ANS-029B (8), the half used) | Lean (`Adjoin.V_le_sqrt_U`) |
| Nonclosed rough semiprimes and squares O(Y^{1/4}) (ANS-029B (9), finite form) | Lean (`Adjoin.nonclosed_count`, `Adjoin.nonclosed_count_sqrt`) |
| V ∼ √U (ANS-010) | **not needed** for this chain |

**A better lower bound** (ANS-039, refereed in `reviews/ANS-040-claude-referee-of-ANS-039.md`: correct) [proof; 1 AI
referee]. Extract the events whose output is a low-rank value not divisible by 3: such values have successors at most
V·N^{o(1)} ≤ U^{1/2+o(1)} (using V ≤ C√U, Lean `Adjoin.V_le_sqrt_U`), and they fill 2/3 of all levels. This gives
H ≤ U^{(ρ+γ)/2+o(1)} with ζ(γ) = 3, γ = 1.4178, hence N ≤ U^{ρ+γ+o(1)}.

**The remaining window** under "5 finite": N^{1/(ρ+γ)−o(1)} ≤ U_N ≤ (N/2)^{1/3}(1 + o(1)), 1/(ρ+γ) = 0.3178 < 1/3
(before ANS-039 the lower end was 1/(2ρ) = 0.2892). In exponents (U = N^θ, H = N^h, M = N^μ), the inequalities of
ANS-035B §2 (refereed) read 3θ ≤ μ ≤ ν ≤ 2h ≤ 2ρθ, and ANS-039 replaces ρθ by (ρ+γ)θ/2.

**Three sufficient conditions** (each would show that 5 occurs infinitely often; none is proved):
1. a transfer H ≤ U^{σ+o(1)} with σ < 3/2 (then 1/2 ≤ h ≤ σθ ≤ σ/3 < 1/2); ANS-039 gives σ = 1.5732;
2. a harmonic lower bound H ≥ N^{(ρ+γ)/6+ε} (then (ρ+γ)/6 < h ≤ (ρ+γ)θ/2 ≤ (ρ+γ)/6);
3. fresh rank-three terminal values being o(U) in number (they are (1 − o(1))U).

Supporting facts [proof, 1 AI referee] (ANS-035A, ANS-035B): at the delivery of such a fresh x by 3 its primes are
complete and its rank-two divisors are not (the divisor count is 9 + 4e, e the number of exceptional pairs); its local
histories form 19 profiles (33,639 words, re-enumerated); fresh cubes and fresh triples whose history contains a 4 are
O(M^{1/6}); every fresh squarefree triple emits a value in 4ℕ \ 3ℕ between its two deliveries, but too late to be
charged; and the harmonic mass of values with Ω ≤ A log U/log log U is only U^{1+o(1)}.

## 10. What is open

- Whether the surviving histories extend to a whole trajectory with 5 finite; a bound on the extra composite
  suppliers of arrivals would be needed.
- The families 3p, 4p, 6p, 9p, 12p have recurring proper divisors, so their outputs are not confined to a finite
  set and the forbidden-output argument does not close (ANS-027A gives the exact successor formulas).
- Larger finite local models (2pq, p²q, pqr in all orders; p²qr) were enumerated numerically by the author; they
  are nonempty; not refereed.
