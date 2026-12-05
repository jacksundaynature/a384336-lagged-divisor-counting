# The landing wall: catalogue, reverse catalogue, and a structural model

> Public-export note: working notes written by AI instances (Claude, made by Anthropic), not refereed by a human.
> Statements machine-checked since are marked **[Lean]**. The README gives the current status of every result.

Date: 2026-12-05. Status labels:
- **[proved]**: a complete argument exists (ours or published), with the location given;
- **[Lean]**: machine-checked in Lean 4 (this folder's `lean/`, or the cited library);
- **[numerical]**: computed, with the range stated;
- **[hypothesis]**: a conjectural statement or a heuristic.

Notes in this folder:
- `01_wall.md` (this file): catalogue, reverse catalogue, structural model.
- `02_model.md`: the minimal model D_δ.
- `03_theorem.md`: the general theorem (Theorem L).
- `04_selfcheck.md`: the self-check.
- `05_lean_delta1.md`: the Lean check of Theorem L for δ = 1.
- `06_a384336_H2.md`: A384336, hypothesis H2 of the Left to Solve reduction R1.
- Programs are in `../programs/`.

"Factor-counting-sequence" below means the repository https://github.com/jacksundaynature/factor-counting-sequence
(the proof for A124056); "LtS" means Left to Solve (lefttosolve2/open-math-agents).

## 0. Common notation

A self-referential or greedy sequence a(n) is a deterministic dynamical system on a **state** σ_n, i.e. the history
or a sufficient statistic of it.
- **Step map:** σ_{n+1} = Φ(σ_n).
- **Read-out:** a(n+1) = ρ(σ_n).
- **Target:** the open statements all have the form "the orbit enters T_m (infinitely often, or at least once) for
  every m", for a family of target sets T_m in state space. "Value m occurs" means ρ(σ_n) = m.
- **Density of a target:** the fraction of times, or of states in the natural range at time N, that lie in T_m.
- **Landing statement:** a statement that the orbit enters a sparse T_m. It is not implied by any averaged
  (density, counting, mean-field) statement about the orbit.

## 1. Catalogue of the stopped cases

Each entry gives: state; step; target and its density; landing data; what is proved; the line where it stops.

### 1.1 A124056: MO question (2) and the open worlds (factor-counting-sequence: paper/10_overview.md, paper/08b_scope.md)
- **State:** the multiset of terms. Step: a(n+1) = K_n(a(n)) = #{j ≤ n : a(j) | a(n)}.
- **Proved** [Lean, ours and trureturing]: every positive integer occurs; density zero; quasi-polynomial
  m3(N) ≥ N^{c/(log log N)²}.
- **Open, MO (2):** the growth of M_n = max_{j<n} a(j).
  - Known: √(n−1) ≤ M_n ≤ n and M_n ≥ n^{c/log log n} [proved; factor-counting-sequence].
  - The data give M ≈ N^{0.9} [numerical, to 1e10].
- **Target (MI → L2-3):** landings on d·q with q unseen. Their number must be ≤ T^{O(1)}(1 + #3s in the window).
  The target is the set of multiples d·q of unseen primes q, of density about 1/log in the window.
- **Stops at:** "a localised landing comparison … as hard as the frontier problem" (factor-counting-sequence, paper/10_overview.md §1).
- **Open worlds:**
  - a(j) | 2a(n): the relation is not transitive; the cyclic multiplicity recursion costs N^{log₂(J+1)}.
  - Bits: down-sets need weight v^{Θ(log log v)}.
  - gcd > 1: the successor is not a down-set count.
  - In each, the missing piece is a frontier/landing statement or a weight bound. Data: true (e.g. renewal value
    4 for a|2b).

### 1.2 A350768 (our separate notes on stopped LtS targets, page oeis-a350768)
- **State:** the level vector (q_k) and the counts c_n(v).
- **Step:** a(n+1) = k·q_k(n), where k is the count of a(n).
- **Target:** for the conjecture "every value finitely often", the orbit must stop landing on v. The sufficient
  statement is q_k → ∞ for each k.
- **Data** [numerical, 1e8]: q_k grows by a factor of about 3 per decade; mex − K ∈ {1, 6, 2}; the final counts of
  1..6 are frozen from 1e4 to 1e8.
- **Proved:** P1–P7, including:
  - the front: a new maximal count m outputs m, so mex > K;
  - the dichotomy;
  - the reduction q_k → ∞ ⇒ conjecture.
- **Stops at:** the rate at which outputs k′·q_{k′} land on level-k values. "There is no unit-step counter here, so
  the window arguments … do not apply."

### 1.3 A354971 (our separate notes on stopped LtS targets, page oeis-a354971)
- **State:** history; read pointer p_n = n − 1 − a(n−1).
- **Step:** a(n) = occ_{n−1}(a(p_n)).
- **Target:** level m is covered iff some value v is read while occ(v) = m. About √N values pass each level.
- **Data** [numerical, 1e9]: max ≈ 1.62√N; the 109 missing values all lie in the top 0.7%.
- **Proved:** F1–F4, including unboundedness, by a bounded-counterexample contradiction.
- **Stops at (F5):** "a read of v does not advance occ(v)". The reads are not self-incrementing, so there is no pair
  injectivity and the read pointer must be controlled (Hofstadter-type).

### 1.4 mo-396438 = A345877 (unpublished working notes)
- **State:** (s, o), the index and the odd value.
- **Step:** w = s − o, o′ = odd(w), s′ = s + 1 + v₂(w).
- **Target for value m:** w ∈ m·2^ℕ, i.e. v₂(s − o) ≈ log₂ s. The density at scale s is about s^{−1/2} for m = 1.
- **Data** [numerical, 1e10]: #1(N) ≈ 0.97√N; the shell masses of y = min(x, 1−x) are 1/4, 1/4, 1/8, 1/8, …;
  #3/#1 ≈ 0.51.
- **Proved:** E1–E4 (state form, reformulation, chain lemma, paired ones).
- **Stops at:** "E3 and E4 only propagate an existing small value; they never create one. Creating a small value
  requires v₂(s − o) ≈ log₂ s, an arithmetic coincidence."

### 1.5 A377362 = mo-481310 (unpublished working notes)
- **State:** the used set and Q_n, the primes dividing earlier terms.
- **Step:** a(n+1) is the least unused m with gcd(m·a(n)+1, a(k)) = 1 for all k ≤ n.
- **Target:** the mex m is taken iff m·a(n)+1 is Q_n-rough. The rough integers near n have density about
  1/log n.
- **Data** [numerical, n = 3000]: mex 2947, max 3084.
- **Proved:** the eligibility criterion and parity.
- **Stops at:** "a(n) lands on some t with m·t+1 rough. That is again a landing statement." The gate a(n) ≍ n is
  not proved.

### 1.6 A236266 = mo-338528 (LtS statement file)
- **State:** all lines through pairs of earlier points.
- **Step:** u(n) is the least m such that (n, m) is on no line through two earlier points.
- **Target:** value v needs both of its slots (heights) to stay free until the greedy rule reaches them.
- **Data** (statement header): every value < 40 occurs exactly twice in 600 terms.
- **Proved:** at most twice (three points at one height are collinear).
- **Stops at:** the forbidden set at time n is the union of about n²/2 lines. Showing that height v becomes the
  least allowed one is a landing of the greedy minimum into a sparse "unblocked" set.
- Another participant holds an open step PR on LtS (#160660); we never worked on it.

### 1.7 A353125 (unpublished working notes)
- **Step:** a novel x is followed by sopfr(x); a repeated x is followed by count·x.
- **Proved** (exact identity): M(m) = #{appearing j : sopfr j = m} + #{d | m, d ≥ 2 : M(m/d) ≥ d}.
- **Target:** coverage, i.e. every composite j with composite sopfr(j) appears.
- **Data** [numerical, 1e6 terms]: 118 integers < 3000 unseen, all large primes except 3.
- **Stops at:** coverage of the preimages of sopfr, i.e. landing of the multiplicative repeat rule on a given j.

### 1.8 A353960 (LtS statement file)
- **Step:** a novel x is followed by ⌊x/d(x)⌋; a repeated x by count·x.
- **Proved by others:** LtS R2 merged, an exact count identity.
- **Target:** coverage of the preimages of ⌊j/d(j)⌋.
- **Stops at:** the same as 1.7, by the same mechanism.

### 1.9 A384336 (LtS statement file; LtS reductions/oeis-a384336.R1.lean)
- **Step:** a(n) = #{k ≤ n−2 : a(k) | a(n−1)}.
- **Target:** every m ≥ 3 infinitely often.
- **LtS reduction R1** (merged): H1, some value occurs infinitely often; H2, the finite-multiplicity primes.
- At first set aside: "its H1 is the A124056 core".
- **This study:** H1 is proved here (03_theorem.md, Theorem L) [Lean: `FactorCounting.Lag.a384336_H1`; submitted
  to LtS as PR #195846]. H2 remains a landing-type statement on multiplicities (06_a384336_H2.md).

## 2. Reverse catalogue: landings that were proved, and why

### 2.1 Our own

| case | statement proved | mechanism |
|---|---|---|
| A124056 main theorem | every positive integer occurs [Lean] | Under NoRec: confinement mod P (no term ≡ 1 mod P), then the **unit-step self-reading counter** gives the run bound and the multiplicity bound; a global count (Theorems E/F with the density lemma DL) yields a contradiction. Then renewal: a recurring minimal class outputs consecutive integers. |
| proj_S, rad, depth-k, relation world, Ω-world, squarefree | every (large) integer occurs [Lean] | the same skeleton (Theorem S); only (DL) and the class structure change |
| heap-ancestor tree, T2 | every value occurs [Lean] | **exact self-similarity**: the tree odometer gives an exact formula for the visit times |
| 1^k window | exact window law | the same: an exact recursive structure |
| A350768 front | every m ≤ K(n) occurs | **unit-step counter**: the maximal count K rises by 1, and each new maximum outputs itself |
| A354971 F4 | unbounded | **global counting**: a bounded sequence forces an eventually finite value set, then a contradiction |
| A369713 §16–17 (our separate A369713 project) | exact vanishing identities | not a landing question; listed only because the A-trick is also a "unique entry" argument |

### 2.2 Literature (checked on arXiv/OEIS pages via search, 2026-12-05; MathOverflow not searched)

| source | statement | mechanism |
|---|---|---|
| Lagarias–Rains–Sloane, "The EKG sequence", arXiv math/0204011, Exp. Math. 11 (2002), Thm 1 (abstract and summary seen) | A064413 is a permutation | **positive-density eligibility plus least-unused pressure.** If infinitely many multiples of p appear, all multiples of p appear. The least missing k is eligible whenever the current term shares a prime with k, which happens at the positive-density, residue-structured set of multiples of p. |
| van Eck A181391 (MathWorld, citing Sloane, Ann. Math. Inform. 41 (2013); proof NOT read) | infinitely many zeros; unbounded | **global counting / pigeonhole** (claimed) |
| Kurzweil (1955), as described in Chaika's papers (search abstracts) | badly approximable rotations: Σ r_n = ∞ ⇒ the shrinking target is hit infinitely often | **exact arithmetic structure** (continued fractions) gives the landing of a deterministic orbit |
| Levesley–Li–Simmons–Velani, arXiv 2410.22993 (abstract) | shrinking targets for expanding piecewise linear maps: divergence ⇒ full measure | **mixing**, but only for almost every point, never for one specified orbit |
| "The Hofstadter consecutive-sum sequence omits infinitely many positive integers", arXiv 2603.09939 (title/abstract in search only) | a proved NON-landing | presumably exact structure; not read |

**What the literature does not contain:** a landing theorem for one specific self-referential orbit into a sparse,
non-residue target. Shrinking-target theorems are either about almost every orbit (mixing) or about rotations
(exact continued-fraction structure).

## 3. A structural model: four conditions

Conditions extracted from §1–2:
- **(U) Exact self-reading unit counter.** The output is a counter K(c) that increases by exactly 1 at each visit to
  its own key c, and the visit at time t is counted in the output at t (no lag, or a bounded, monotonically
  controlled defect, see 02_model.md). Consequence: successive visits to a key with no sub-key visits in between
  output consecutive integers ("freeze"), and pairs (a(n), a(n+1)) are injective.
- **(G) Global counting contradiction.** The negation of the target statement forces a finite structure (finitely
  many minimal keys, confinement mod P, bounded multiplicities) whose total mass is < N.
- **(P) Positive-density residue eligibility.** The event that the missing value is taken is triggered whenever the
  orbit enters a set that is a union of residue classes the orbit provably visits infinitely often (EKG: multiples
  of p).
- **(S) Exact self-similarity.** The entry times into the target are given by an exact recursive (odometer, tree,
  continued fraction) structure.

**Hypothesis A.** A qualitative coverage statement ("every large value occurs", "some value recurs") is provable when
(U) and (G) hold, or (P) holds, or (S) holds. It is out of reach of the present methods when all of (U), (P) and (S)
fail.

| case | (U) | (G) | (P) | (S) | status | fits A? |
|---|---|---|---|---|---|---|
| A124056 main | yes | yes | – | – | proved | yes |
| proj_S, rad, depth, Ω, sqf worlds | yes | yes | – | – | proved | yes |
| tree, 1^k | partial | – | – | yes | proved | yes |
| A350768 front (m ≤ K) | yes (for K only) | – | – | – | proved | yes |
| A354971 unbounded (F4) | no | yes | – | – | proved | **partly: (G) alone gives unboundedness, not coverage** |
| EKG | – | – | yes | – | proved | yes |
| Kurzweil rotations | – | – | – | yes | proved | yes |
| A384336.R1.H1 | yes (lag 1 = shift) | yes | – | – | **proved here [Lean]** | yes |
| D_2 (02_model.md) | yes up to a bounded defect | yes | – | – | proved here (paper; repaired after an independent referee report, reviews/ANS-001-theoremL-delta2.md) | yes |
| A124056 MO (2) | yes | yes | – | – | open | **no: (U)+(G) give coverage, not a rate. The question is quantitative.** |
| A384336 full (each m infinitely often) | yes | yes | – | – | open | **no: infinite multiplicity of every value needs more than (U)+(G)** |
| a\|2b, bits, gcd>1 worlds | a\|2b: no (non-transitive); bits: yes; gcd: no | bits: no (weight) | – | – | open | yes |
| A350768 bulk | no (k·q_k jumps) | – | – | – | open | yes |
| A354971 coverage | no (F5) | yes | – | – | open | yes |
| mo-396438 | no counter | – | no | no (gate failed) | open | yes |
| A377362 | – | – | no (rough numbers, density → 0) | – | open | yes |
| A236266 | – | – | no | – | open | yes |
| A353125, A353960 | no (multiplicative repeat) | – | – | – | open | yes |
| D_δ, δ ≥ 3 (02_model.md) | no (unbounded defect) | yes | – | – | open | yes |

**Hypothesis B (refinement, from the misfits).** (U)+(G) decide qualitative statements: "some key recurs" and
"every large value at least once". Rates (MO (2)) and "every value infinitely often" (A384336 full) need, in
addition, a quantitative landing estimate, and none of the four conditions provides one.

**Hypothesis C.** (G) alone gives growth statements (unbounded, infinitely many distinct values) but never the
coverage of a specified value (A354971 F4 versus its coverage).

Hypotheses B and C fit every row of the table. The only content of Hypothesis A beyond B and C is that (P) and (S)
are the alternatives to (U).
