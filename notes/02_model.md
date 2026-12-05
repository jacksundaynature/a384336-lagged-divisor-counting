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
- The index u carries x itself. So u ∉ (u−δ, w−δ], i.e. u > w − δ. ∎

So for δ = 0, 1 the pairs (a(n), a(n+1)), n ≥ r, are distinct. For δ = 2 a pair can repeat only at consecutive
times; then a(u) = a(u+1) = a(u+2), so by M1 each pair occurs at most twice.

**Lemma M3 (lagged freeze)** [proved]. Let t_1 < … < t_k be visits to v, and suppose no index in
(t_1 − δ, t_k − δ] carries a proper divisor of v. Then
    a(t_i + 1) = a(t_1 + 1) + #{ j : t_1 − δ < t_j ≤ t_i − δ }.
- If δ ≤ 1, then t_j ≤ t_i − δ ⟺ j ≤ i − δ (for δ = 1: j < i). So the outputs are a(t_1+1) + (i − 1): consecutive
  integers.
- If δ = 2: #{j : t_j ≤ t_i − 2} = (i − 1) − e_i, where e_i = [t_{i−1} = t_i − 1] marks a gap-1 repeat of v.
  So y_i := a(t_i+1) = y_1 + (i − 1) − e_i, and y_i − y_{i−1} = 1 − e_i + e_{i−1} ∈ {0, 1, 2}. By M1, e_i = 1 for at
  most 2 indices. Hence the outputs are nondecreasing and cover the integer interval [y_1, y_k] except for at most
  2 integers.
*Proof.* Only visits to v itself enter K(v) in the window, and every t_j ≥ t_1 > t_1 − δ. This gives the formula;
the rest is the computation above. ∎

**Theorem M (δ ≤ 2)** [δ = 1 with seed (1, 2): **Lean**, for every divisor map (`FactorCounting.Lag.theoremL1`,
`theoremL2`; 05_lean_delta1.md). δ = 0 with seed (1): Lean in factor-counting-sequence. δ = 2 and other seeds: paper
proof by adaptation (03_theorem.md), not refereed]. In D_δ with δ ≤ 2:
(i) some value occurs infinitely often; (ii) every sufficiently large integer occurs.

Proof outline: Theorem S of factor-counting-sequence, paper/08b_scope.md §2, with M1–M3 in place of Lemma 1.1(c), (d). The
details are in 03_theorem.md, Theorem L. Part (ii) given (i):
- take a divisor-minimal recurring value c;
- after the last visit to a proper divisor of c, M3 applies to all later visits;
- their outputs are unbounded and miss at most 2 integers (none for δ ≤ 1). ∎

## 4. Where δ = 3 breaks

For δ ≥ 3, M3 still gives a(t_i+1) = a(t_1+1) + #{j : t_1 − δ < t_j ≤ t_i − δ}. A skip now occurs at each index
with a visit at distance 1, …, δ−1 before it.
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
  - Under (D_g) for all g < δ, Theorem M extends (03_theorem.md, Theorem L′).
  - (D_g) is a landing statement: it says that the coupled counters do not land on each other's values too often.
  - The data say it fails as a uniform bound (68 and growing), but the renewal-type values skip only a few times.
    So the true statement is probably "few skips in the minimal classes that matter", which is again not
    expressible without the dynamics.

**Summary of the boundary:**
- δ = 0, 1: exact self-reading, proof as for A124056.
- δ = 2: self-reading up to a defect that monotonicity bounds (Lemma M1), proof.
- δ ≥ 3: the defect is a landing event, wall.

The family keeps exactly the A124056 machinery and moves one knob, the delay before the current term is counted.
