# A minimal model: the lagged divisor-count family D_δ

> Public-export note: working notes written by AI instances (Claude, made by Anthropic), not refereed by a human.
> Statements machine-checked since are marked **[Lean]**. The README gives the current status of every result.

## 1. Definition

Fix a lag δ ≥ 0 and a seed a(0) = 1, a(1), …, a(r) of positive integers with r ≥ δ. For n ≥ r put

    a(n+1) = #{ j : 0 ≤ j ≤ n − δ, a(j) | a(n) } =: K_{n−δ}(a(n)),   where K_m(x) = #{j ≤ m : a(j) | x}.

- δ = 0 with seed (1) is A124056.
- δ = 1 with seed (1, 2) is A384336. The program output 1, 2, 1, 1, 2, 4, 5, 3, 3, 4, 6, 7, … matches the OEIS
  prefix.
- a(0) = 1 divides everything, so every output is ≥ 1.

The lag δ measures how late the current term enters its own counter. δ = 0 is the exact self-reading of A124056.
For δ ≥ 1 the visit at time t is counted only from time t + δ on.

Programs (`../programs/`):
- `lagdiv.c` / `lagdiv2.c`: statistics;
- `dlag_miss.c`: the least missing value;
- `dlag_check.c`: pair injectivity and run skips;
- `closerep.c`: close repeats;
- `selfcheck.py`: an independent brute-force check (04_selfcheck.md).

Rejected candidates for a minimal model, recorded because they show what the model must keep:
- **lag.c:** a(n+1) = occ_n(a(n−δ)), counting equal values only. For δ = 0 it is trivial (every value appears);
  for δ ≥ 1 it is a rigid pattern with a(·) never reaching small values again. There is no wall, just a false
  statement.
- **rel.py, toy.py:** counting with the relations ≤, <, proper divisibility, or {1, x}. These are trivial or
  degenerate (≤ gives the identity; strict relations give the constant 0 or 2). The arithmetic of divisibility (the
  confinement mod P and the density lemma) is part of the wall's substance.

## 2. Data [numerical, N = 1e7, seed a(0) = 1, a(1..δ) = 2]

| δ | max | least missing value ≥ 4 | as a fraction of max | small values never seen | pair repeats (u < w) |
|---|---|---|---|---|---|
| 0 | 443,349 | 99,162 | 0.22 | none | 0 |
| 1 | 467,973 | 99,673 | 0.21 | none | only the seed pair |
| 2 | 482,321 | 97,867 | 0.20 | 3 | 274 at 3e6, all with w − u < δ; plus the seed pair |
| 3 | 459,165 | 4 (floor) | – | 3, 4 | 1714 at 3e6, all with w − u < δ; plus the seed pair |
| 4 | 474,276 | 5 (floor) | – | 3, 4 and others | – |

- For every δ the values above the small floor appear in the same way. Among values ≥ 10, the missing ones all lie
  above 0.2·max. The never-seen small values come from a trivial floor: once 1 and 2 have stopped, every output
  counts their fixed occurrences.
- **Close repeats** (closerep.c, N = 1e7):
  - for every δ, the number of t with a(t) = a(t+1) = x is at most δ for each value x;
  - for δ ≥ 3, the number of t with a(t) = a(t+2) = x reaches 24, 40, 68 for the worst value at
    N = 1e6, 3e6, 1e7. It is growing.
- **Renewal-type values** (dlag_check.c, N = 1e7, δ = 3): the outputs at successive visits of 5, 6, 7, 9 skip only
  3, 2, 3, 3 integers.

## 3. What is proved for δ ≤ 2

All lemmas are about D_δ with any seed as in §1. "Visit to v at t" means a(t) = v with t ≥ r. Every claim
labelled [proved] has a complete proof here.

**Lemma M1 (gap-1 repeats)** [proved]. For every value x, #{t ≥ r : a(t) = a(t+1) = x} ≤ max(δ, 1).
*Proof.*
- If a(t) = a(t+1) = x, then K_{t−δ}(x) = x.
- Let t_1 < t_2 < … be all such t. For each i ≥ 2 with t_i − δ ≥ t_1, the index t_1 is counted in K_{t_i−δ}(x) but
  not in K_{t_1−δ}(x) when δ ≥ 1, since t_1 > t_1 − δ. Since K is nondecreasing in its index,
  K_{t_i−δ}(x) ≥ K_{t_1−δ}(x) + 1 = x + 1. Contradiction.
- Hence all t_i lie in [t_1, t_1 + δ − 1], so there are at most δ of them.
- For δ = 0 the same argument with t_i counted in K_{t_i}(x) leaves only t_1. ∎

**Lemma M2 (pair injectivity up to the lag)** [proved]. If r ≤ u < w, a(u) = a(w) = x and a(u+1) = a(w+1), then
w − u < δ.
*Proof.*
- K_{u−δ}(x) = K_{w−δ}(x), so no index in (u−δ, w−δ] carries a divisor of x.
- Suppose w − u ≥ δ. For δ ≥ 1 the index u lies in (u−δ, w−δ] and carries x; for δ = 0 the index w does. Either
  way this is a contradiction. ∎
- [Corrected after an independent referee report, reviews/ANS-001-theoremL-delta2.md §2: the first version used only the index u, which
  is not in the interval when δ = 0.]

So for δ = 0, 1 the pairs (a(n), a(n+1)), n ≥ r, are distinct. For δ = 2 a pair can repeat only at consecutive
times; then a(u) = a(u+1) = a(u+2), so by M1 each pair occurs at most twice. Only pairs of the form (v, v) can
repeat, so among the successors of any set of visits t ≥ r to a fixed v, the number of visits exceeds the number of
distinct outputs by at most one (reviews/ANS-001-theoremL-delta2.md §2).

**Lemma M3 (lagged freeze)** [proved; Lean for (F) and (F2): `FactorCounting.Lag2.freeze_F`, `freeze_F2` in
`lean/Landing/LDelta2.lean`, for any sequence satisfying the D_δ recurrence from index r on].

[Corrected 2026-12-05 after an independent referee report, reviews/ANS-001-theoremL-delta2.md §3. The first version
read "Let t_1 < … < t_k be visits to v, and suppose no index in (t_1 − δ, t_k − δ] carries a proper divisor of v.
Then a(t_i + 1) = a(t_1 + 1) + #{j : t_1 − δ < t_j ≤ t_i − δ}". This is wrong in two ways.
- It omits the visits of v in (t_1 − δ, t_1). Counterexample: δ = 2, seed (1, 1, 1), v = 1, t_1 = 2, t_2 = 3; the
  formula predicts a(4) = 1, but a(4) = 2.
- It does not require the t_i to be all the visits in [t_1, t_k]. Counterexample: δ = 0, seed (1), v = 3, t_1 = 3,
  t_2 = 8; the outputs are 3, 5, the formula predicts 3, 4.
The δ = 2 consequence below also omitted the boundary term e_1.]

Let t_1 ≥ r be a visit to v and t ≥ t_1 another visit, and suppose no index in (t_1 − δ, t − δ] carries a proper
divisor of v. Then

    a(t+1) − a(t_1+1) = #{ s : t_1 − δ < s ≤ t − δ, a(s) = v }.                                   (F)

Now let t_1 < … < t_k be **all** the visits to v in [t_1, t_k], with t_1 ≥ r and no proper divisor of v in
(t_1 − δ, t_k − δ], and put y_i = a(t_i + 1).
- If δ ≤ 1: y_i = y_1 + (i − 1). The outputs are consecutive integers.
- If δ = 2: put e_1 = [a(t_1 − 1) = v] and e_i = [t_i = t_{i−1} + 1] for i ≥ 2 (a gap-1 repeat of v). Then

      y_i = y_1 + (i − 1) + e_1 − e_i,        y_i − y_{i−1} = 1 + e_{i−1} − e_i ∈ {0, 1, 2}.        (F2)

  An integer is missed only at a step with e_{i−1} = 1, e_i = 0. By M1 the gap-1 repeats of v after the seed start at
  one time or at two consecutive times, so the indicators e_i = 1 with i ≥ 2 form one consecutive block, and e_1 adds
  at most one more block. Hence the outputs are nondecreasing and miss at most 2 integers of [y_1, y_k].
- Remark (ours, not in the referee report): if t_1 − 1 ≥ r, a value e_1 = 1 is itself a gap-1 repeat counted by M1, so
  all indicators equal to 1 form a single block and at most one integer is missed. Two can be missed only when
  t_1 − 1 < r.

*Proof.* (F): subtract the two counter readings a(t+1) = K_{t−δ}(v) and a(t_1+1) = K_{t_1−δ}(v); by hypothesis every
divisor of v counted in between is v itself. (F2): the visits of v in (t_1 − 2, t_i − 2] are those in (t_1 − 2, t_i),
which number e_1 + (i − 1), minus those in (t_i − 2, t_i) = {t_i − 1}, which number e_i. ∎

**Theorem M (δ ≤ 2)** [δ = 1 with seed (1, 2): **Lean**, for every divisor map (`FactorCounting.Lag.theoremL1`,
`theoremL2`; 05_lean_delta1.md). δ = 0 with seed (1): Lean in factor-counting-sequence. δ = 2 and other seeds: paper
proof by adaptation (03_theorem.md). For δ = 2 the first version was not a proof; it was repaired after an
independent referee report (reviews/ANS-001-theoremL-delta2.md)]. In D_δ with δ ≤ 2:
(i) some value occurs infinitely often; (ii) every sufficiently large integer occurs.

Proof outline: Theorem S of factor-counting-sequence, paper/08b_scope.md §2, with M1–M3 in place of Lemma 1.1(c), (d). The
details are in 03_theorem.md, Theorem L. Part (ii) given (i):
- take a divisor-minimal recurring value c;
- after the last visit to a proper divisor of c, and (for δ = 2) after the finitely many gap-1 repeats of c (M1),
  identity (F) applies to all later visits with no boundary or gap terms;
- so the later outputs increase by exactly 1, and every integer from some point on occurs. ∎
- [Corrected after reviews/ANS-001-theoremL-delta2.md §4 (row 4): the first version applied the old, incorrect M3.]

## 4. Where δ = 3 breaks

For δ ≥ 3, identity (F) gives y_i = y_1 + (i − 1) + b_1 − b_i with b_i = #{s : t_i − δ < s < t_i, a(s) = v} (the
corrected form, reviews/ANS-001-theoremL-delta2.md §6). A skip now occurs wherever b drops, i.e. at visits with another visit at
distance 1, …, δ−1 before them.
- Distance 1 is controlled by M1.
- **Distance g ∈ [2, δ−1] is not.** a(t) = a(t+g) = v requires an intermediate chain of g − 1 outputs that returns
  to v, e.g. for g = 2: y = K_{t−δ}(v) and v = K_{t+1−δ}(y). This is a "2-cycle landing" between two counters. No
  monotonicity forbids it, and the data show it for one value up to 68 times by N = 1e7 (§2).
- **Abstract renewal toy** [proved, elementary]. For visit times t_1 < t_2 < … put y_i = i − #{j : t_i−δ < t_j ≤ t_i}.
  - (a) If only finitely many i have t_i − t_{i−1} < δ, then the y_i eventually increase by 1, so they cover all
    large integers.
  - (b) If δ = 3 and the gaps alternate 1, 3 (times 0, 1, 4, 5, 8, 9, …), then y = 0, 0, 2, 2, 4, 4, …, which misses
    every odd integer: a set of density 1/2. (Computed and checked by hand.)
  - So, within the method, the run bound and renewal for δ ≥ 3 need a bound on the number of close visits at
    distances 2..δ−1. M1 is the only such bound we can prove.
- **The wall in D_δ, δ ≥ 3, is therefore the statement (D_g):** for 2 ≤ g < δ, each value v has at most B(v) times
  t with a(t) = a(t+g) = v, with B(v) ≤ v^{O(1)}.
  - Under (D_g) for all g < δ with a uniform bound B (independent of v), Theorem M extends (03_theorem.md,
    Theorem L′, repaired after reviews/ANS-001-theoremL-delta2.md §6). The value-dependent form B(v) ≤ v^{O(1)} is not covered.
  - (D_g) is a landing statement: it says that the coupled counters do not land on each other's values too often.
  - The data say it fails as a uniform bound (68 and growing), but the renewal-type values skip only a few times.
    So the true statement is probably "few skips in the minimal classes that matter", which is again not
    expressible without the dynamics.

**Summary of the boundary:**
- δ = 0, 1: exact self-reading, proof as for A124056.
- δ = 2: self-reading up to a defect that monotonicity bounds (Lemma M1), proof.
- δ ≥ 3: the defect is a landing event, wall.

The family keeps exactly the A124056 machinery and moves one knob, the delay before the current term is counted.
