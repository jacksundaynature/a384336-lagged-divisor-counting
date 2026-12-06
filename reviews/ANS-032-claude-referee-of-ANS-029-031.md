# Referee report on the main claims of ANS-029A, ANS-029B, ANS-031A, ANS-031B

Referee: Claude (Anthropic), an AI system; the reports refereed here were written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06.

Labels as in ANS-026/028/030. "Given X" marks an input from earlier reports that I did not re-derive in this round;
the one used most is **V ∼ √U under W_2** (ANS-010 Theorem 3), refereed only in part (ANS-014 covered ANS-010
§1–§2). Throughout, W_2 means "5 occurs finitely often". Programs: `programs/check_ans030_tables.py`
(local tables) and an inline enumeration of the p³ table and of the scalar languages L(2d, d−1) for d ≤ 12 (recorded
below).

## Summary

| Item | Verdict |
|---|---|
| **ANS-029B** §4 labelled histories of r², rs | **CORRECT** (given A(m) < B(m) for large m, ANS-027A Lemma 3) |
| ANS-029B (4) A(rs) < B(s); (5) μ(rs) = 6 ⟺ A(rs) < B(r); (6), (7) | **CORRECT** (given ANS-027A Theorem 4 for all large distinct r, s) |
| ANS-029B (8) c√U/log U ≤ V ≤ C√U | **CORRECT** (from (4) and the square table; independent of ANS-010) |
| ANS-029B (9), (10): nonclosed rough semiprimes ≤ Y are O(Y^{1/4}) | **CORRECT** |
| ANS-029B (11), the Chen step | **CORRECT** as a deduction; the cited statement (Garcia–Luca–Shi–Udell, Theorem 6) was read and matches; its primary source (Opera de Cribro Thm 25.11) was not checked |
| ANS-029B (12), (13), (14) and the table of §8 | **CORRECT** ((13) as a sketch: the induction is uniform because (12) is) |
| ANS-029B (15)–(18) | **CORRECT**; (17) is correct as stated (for each fixed r); ANS-031A's criticism concerns uniformity in r, which (17) does not claim |
| **ANS-029A** §2.3 criterion (6), (7) | **CORRECT** (also checked numerically for d ≤ 12) |
| ANS-029A (10), (11) | **CORRECT given** V ∼ √U ((11) also follows from ANS-029B (9) without it) |
| ANS-029A (12), (13) | **CORRECT given** V ∼ √U |
| ANS-029A (14), (15) | **CORRECT** ((14) given V ∼ √U; the p³ table and the empty language (9, 3) re-enumerated) |
| ANS-029A (16), (25)–(28) | **CORRECT** |
| ANS-029A (29)–(31) | **CORRECT** |
| ANS-029A (18)–(23), (21) Ω(y) > √log U | **CORRECT** (sketch-level constants; uniformity from (27)) |
| **ANS-031A** Theorem 6: μ(y) ≤ C^{Ω+1}(Ω!)² for y ∉ S | **CORRECT given** the density (16) of the certified closed set |
| ANS-031A Theorems 1, 2, (8), (9) (linear crossing estimate with density) | **CORRECT** |
| ANS-031A Theorem 4 (no singleton language at squarefree rank ≥ 3) | **CORRECT** for the scalar automaton |
| **ANS-031B** §2 doubled-semiprime lemma (3), (4) and (7) | **CORRECT given** V ∼ √U |
| ANS-031B (11), (14) (4p family), (15), (16) | **CORRECT** as deductions from the cited Chen theorem (§2) |
| ANS-031B (27) Ω(y) > √log p for suppliers with 3 ∤ y | **CORRECT** (sketch-level) |
| ANS-031B (37)–(39) tick bookkeeping | **CORRECT given** V ∼ √U for (38), (39) |
| ANS-031B (41)–(44) per-tick bounds | **CORRECT**; Baker–Harman–Pintz is quoted correctly (a prime in [x − x^{0.525}, x] for large x) and applied correctly |

No WRONG items, no GAP in the items checked. The Chen step rests on a secondary statement of Opera de Cribro Theorem 25.11 (§2).

## 1. ANS-029B

**§4.** The arrays of ANS-027A Lemma 2 with the two compulsory labels placed (A at a visit with every factor count ≥ 1,
B at a visit with all counts 2, A before B since A(m) < B(m) for large m): r² gives exactly the five rows, rs the
three rows. The remark that the last r²-row has B(r) < A(r²) is correct. **CORRECT.**

**(4).** For r < s, B(r) < B(s), so after B(s) both prime counts are 2 (sum 4), while the A-visit of rs has sum 3
(closed branch) or 2 (six-visit branch). **CORRECT.** **(5)**: sum 3 at A(rs) means exactly one prime is complete;
by (4) and B(r) < B(s) it is r; sum 2 means neither. **CORRECT.** (6) is (5) restated with the 3-clock; (7): every
E-visit of a six-visit rs has sum ≤ 2 with C(s) ≥ 1 from the A-visit on, so it precedes B(r), hence r > V + 4 at that
time. **CORRECT.**

**(8).** Upper: two large primes r < s ≤ V + 3 of size ≍ V (Bertrand twice); B(s) has occurred, so by (4) U ≥ rs − 2
≫ V². Lower: every large prime square delivers a 4 by one step after A(r²) (closed: first visit 4_A; exceptional: the
second early E-visit outputs 4); distinct squares give distinct positions, so V ≥ π(√(U+2)) − O(1). **CORRECT.**

**(9), (10).** Every nonclosed r² or rs (factors ≥ P₀) has a second visit, outputting 4, while its smaller factor r is
unseen, i.e. before A(r) ≤ A(⌈√Y⌉); at that time U ≈ √Y and V = O(Y^{1/4}) by (8). Distinct values give distinct
4-positions. **CORRECT.**

**(11).** If j(p) = 1, the A-delivery of 3p is its first visit and outputs 3p + 1 + 1 = 3p + 2 (at A(3p): U = 3p − 2,
C(p) = 1 because A(p) < A(3p) < B(p)). This output is delivered by 3p, an E-arrival, so the value 3p + 2 is not closed.
It is not a prime (large primes are closed), not a square (≡ 2 mod 3), so if Ω(3p+2) ≤ 2 with factors > X^{3/11}
it is a nonclosed rough semiprime: at most O(X^{1/4}) such p (p ↦ 3p + 2 injective). With the cited lower bound
≫ X/log² X for such p, (11) follows. **CORRECT as a deduction.** For the citation see §2.

**(12).** A source y ∉ {3, 4} has increasing outputs; in [1, w] (w its last output) the non-outputs number w − J =
D − 1; all large primes in [1, w] are non-outputs (closed), and small primes contribute O(1). So π(w) ≤ D + O(1) and
J ≤ w ≪ D log D. **CORRECT.** (13), (14) by induction over the fixed divisor lattices of 3p, …, 12p (C(p) ≤ 2): each
level adds one logarithm; uniform in p because (12) is. **CORRECT** (sketch). The table of §8: for 3 | k, the output z
exceeds U + 2 (so A(z) is in the future) and √z < U + 2; a square output must be the third visit in the row
3E 4E 6E 8A 9B; a semiprime output rs with s > U + 2 would have r ≪ log³ U < V + 4, contradicting (7); so both A(r),
A(s) are past and it is the fourth visit of the row 3E 4E 6E 8E 9A 12B. For k = 4, 8: V + 4 < z < U + 2 (U ≫ V²),
semiprimes contradict (7), squares are the fourth visit of 3E 4E 6A 8E 9B. **CORRECT.**

**(15)–(18).** (15), (16) direct. **(17)**: by induction on r, proper divisors of y ∉ S are ∉ S with rank < r, so
their total count is ≤ D; among 2D + 3 visits some three consecutive ones have the same proper count (at most D + 1
values), giving three consecutive outputs, one of them ∉ S and ≤ 3D + 2; such a fixed finite set occurs finitely
often, so only finitely many y of rank ≤ r have ≥ 2D + 3 visits, each with finite multiplicity. **CORRECT** for each
fixed r. (ANS-031A §8.3 notes that the bound M_r is not explicit and the cutoff depends on r; that is true but is not
a defect of (17) as stated.) (18) from (12). **CORRECT.**

## 2. The Chen step (ANS-029B §7, ANS-031B §3.1)

The theorem used: for fixed pairwise coprime a, c ≥ 1 and b ≠ 0 with 2 | abc, there are ≫ X/log² X primes p ≤ X with
ap + b = c·h, h having at most two prime factors, each > X^{3/11}; cited as Theorem 6 of Garcia–Luca–Shi–Udell
(arXiv:1906.05927), which in turn cites Friedlander–Iwaniec, *Opera de Cribro*, Theorem 25.11.

Hypotheses for the applications: (a, b, c) = (3, 2, 1) for 3p + 2, (2, 3, 1) for 2p + 3 and (3, j+1, 2) for the
even-index case of ANS-031B §3.4 (requires gcd conditions on j; stated there with 3 ∤ j + 1): pairwise coprime and
2 | abc hold in the first two cases. With these hypotheses the deductions (11), (14) are correct.

**Citation check (done).** On 2026-12-06 I read the arXiv HTML version of S. R. Garcia, F. Luca, K. Shi, G. Udell,
"Primitive root bias for twin primes II: Schinzel-type theorems for totient quotients and the sum-of-divisors
function" (arXiv:1906.05927v2), §3. Its Theorem 6 (Chen, Friedlander–Iwaniec) reads: *let a, c ≥ 1 and b ≠ 0 be
pairwise coprime integers with 2 | abc; for t sufficiently large (in terms of abc),
#{p ≤ t : ap + b = cs} ≥ (W(abc)/(31c))·Bt/(log t)², in which s has at most two prime factors, each one larger than
t^{3/11}* (W, B explicit constants), and it is attributed to Friedlander–Iwaniec, *Opera de Cribro*, Thm. 25.11. So
the statement used by ANS-029B and ANS-031B matches the cited source exactly, and (3, 2, 1) and (2, 3, 1) satisfy its
hypotheses. **Citation status: statement verified in the secondary source; primary source (*Opera de Cribro*,
Theorem 25.11) not read.** The coordinator independently read the same secondary statement.

## 3. ANS-029A

**§2.3.** With all fixed divisors and all variable proper divisors closed: b = Σ_{e|x} μ(e) − 1 = 3 + 2(d − 1) − 1 = 2d,
k = d − 1. The two-visit word outputs 3d (A, at D = d − 1) and 4d (B, at D = 2d − 2). The alternatives: d ≡ 2 (mod 3):
(4d + 1)_E after B; d ≡ 1 (mod 3), d ≥ 4: 3d_A, (4d − 1)_E, (4d)_E, (4d + 2)_B at counts d − 1, 2d − 3, 2d − 3, 2d − 2;
3 | d, d ≥ 6: the displayed pre-A visits (I checked every output's divisibility by 3 or 4 and the order of the
counts). d = 3 gives only 9A 12B. **CORRECT.** Numerically: |L(2d, d − 1)| = 3, 1, 2, 12, 48, 146, 187, 915, 1093,
1946, 11812 for d = 2, …, 12; only d = 3 is a singleton.

**(10), (11).** Every exceptional r² and six-visit pq has a second visit outputting 4 before A(p); at the time when 3
has passed z, V = (1 + o(1))√z. **CORRECT given** V ∼ √U; (11) also follows from ANS-029B (9) without it.

**(12), (13).** At A(pq), V ∼ √(pq) lies strictly between p and q when q ≥ (1 + ε)p, so C(p) + C(q) = 3, which only
the two-visit array has. **CORRECT given** V ∼ √U.

**(14).** At A(p³), V ∼ p^{3/2}: p is complete and p² (closed) has only its A-visit, so the proper count is 3. My
enumeration (proper count passing 0, 1, 2, 3 = A, 4 = B) gives exactly 6A 8B, 6A 8B 9E, 6A 8E 9B, i.e. μ(p³) ∈ {2, 3}.
If μ(p³) = 3, adjoin a large prime r: r, pr, p²r are closed (p²r by the p²q table of ANS-027A Theorem 5 with
μ(p²) = 2), b = 3 + 2 + 2 + 3 − 1 = 9, k = 3, and the language (9, 3) is empty (re-enumerated). **CORRECT given**
V ∼ √U. (15) is the p²q row of ANS-027A Theorem 5. **CORRECT.**

**(16).** Landau: semiprimes ≤ X number ∼ X log log X/log X; removing semiprimes with a factor < P costs O(X/log X)
and nonclosed ones O(X^{1/4}). **CORRECT.**

**(25)–(27).** Outputs of x ≥ 5 (x ≠ 3, 4) never hit a closed value (that would be a third arrival). The integers in
[1, y_last] that are not outputs number exactly β_x + R_x(t_last), and every element of 𝒬 below y_last is one of them;
y_last ≥ C_N(x). **CORRECT.** (26) is the inverse of (16). **(28)**: the proper-divisor counters of 6, 9, 8, 12, 16,
3p, 4p are as listed. **CORRECT.**

**(29)–(31).** A closed pq has history 6A 8B, so each A(pq) ≤ N outputs 6 and each B(pq) ≤ N outputs 8; closed
p²q (p fixed ordinary, q large) has 9A 12B. With (16): (29), (30), (31). **CORRECT.**

**(18)–(23).** For an early E-delivery y → x to an exceptional square or six-visit semiprime, x > (U + 2)². Counters
of rank ≤ k are ≤ B_k(U) with B_k = H(2^k B_{k−1} + 4) (uniform by (27)); log B_k ≤ T + (log 2/2)k² + O(k log T)
(T = log U); so for Ω(y) ≤ √T, F_t(y) < U². Hence Ω(y) > √log U. **CORRECT** (sketch-level constants).

## 4. ANS-031A

**Theorem 6** (μ(y) ≤ C^{Ω+1}(Ω!)², y ∉ S). The uniformity in the rank comes from one fixed closed set 𝒬 (primes ≥ P,
their doubles, closed rough semiprimes), chosen once, and **exact avoidance** — an output of a non-emitter is never
closed — which gives μ(y) ≤ 𝓗(β_y + Σ_{d|y, 3≤d<y} μ(d)) for every y with no further cutoff. The complement of S is
divisor-closed, so the induction stays outside S. I checked: the divisor count by rank (coefficientwise
Π(1 + t + … + t^{a}) ≤ (1 + t)^r), the identity C(r, i)B_i/B_r = C^{−j}/(j!(r)_j) and (59), the bound (60) and
(61). **CORRECT given** (16) (density of 𝒬, which rests on ANS-029B (9)). Theorem 5 (only closed primes) is
**CORRECT**.

**Theorems 1, 2, (8), (9).** If Q(z) ≥ λz − B then, from Q(z) ≤ z − K at the last output z = β + K + R:
λK ≤ (1 − λ)(β + R) + B. Lower relative density δ outside S gives λ < δ/2, κ > 2/δ − 1. **CORRECT.**

**Theorem 4** (scalar automaton: output 3 + j + D, A at D = n + h, B at D = 2n, n = 2^k − 2). Even k: an E after B
outputs 2^{k+1} + 1 ≡ 0 (mod 3). Odd k, h < n: E, E at D = 2n − 1 then B: 2^{k+1} − 1, 2^{k+1}, 2^{k+1} + 2 (divisible
by 3, 4, 3). Odd k, h = n: early E at D = 0, 0, 1, 2, 2 (outputs 3, 4, 6, 8, 9), then A, B at D = 2n (2^{k+1} + 4,
2^{k+1} + 5). All checked. **CORRECT** for the automaton; the report correctly says this does not construct
E-suppliers.

## 5. ANS-031B

**§2 lemma.** n = 2rs, proper divisors r, s, 2r, 2s, rs all closed, output 4 + j + D. At A(n): all five A-arrivals
past; V ∼ √(2rs) lies between r and 2s, and (by the ratio condition, with a uniform margin) strictly between s and 2r,
so exactly one of B(s), B(2r) is past: D = 7. First output 5 + D ∈ {6, 8, 9, 12} (15 impossible since D ≤ 7); 6, 8
excluded by hypothesis; 9 (D = 4) leads to 13/14 at the A-visit; so the first visit is 12_A. Then 15 (D = 9) or 16
(D = 10), and the rest as stated; D = 9 means all B-arrivals except B(rs) are past, the last being B(2s). **CORRECT
given** V ∼ √U. **(7)**: nonclosed rs O(Y^{1/4}); first output 6 (D = 1) happens before A(2r), where U = O(√Y), and
C(6) ≪ U log U; first output 8 (D = 3) before B(2r), C(8) ≪ V log V; the ratio window contributes
O(εY/log² Y) + O(√Y). **CORRECT.**

**(14), 4p family.** At B(4p): V = 4p − 4, C(p) = C(2p) = 2, output 4p + j + 4. If j = 2 the output 2(2p + 3) is an
E-arrival; if 2p + 3 is prime the value is closed; otherwise, outside the sparse exceptions, its only E-arrivals lie
before B(rs), but rs = 2p + 3 < 4p − 4 + 4, so B(rs) is past. **CORRECT** (given the Chen input and V ∼ √U). (15),
(16): the fixed-index table — checked for the cases written out (odd/even j for A(3p), odd j and j ≡ 2 mod 4 for B(4p)).
**CORRECT.**

**(27).** Suppliers y → 3p before A(3p) with 3 ∤ y: all proper divisors avoid 3, so their counters start from
B₁ ≪ √p (primes ≤ 2, small primes finite, 4 ≤ V ≪ √p) and grow by H at each rank; for Ω(y) ≤ √log p,
log F_t(y) ≤ ((1 + log 2)/2 + o(1)) log p < log(3p + 1). **CORRECT** (sketch).

**Tick bookkeeping (37)–(39).** In I_u = [τ_u, τ_{u+1}) the only source 3 is at τ_u (one A-delivery), each 4 gives one
B-delivery, the rest are E. Σ b_u over H ticks is the increase of V, ∼ √H given V ∼ √U. **CORRECT.**

**(41)–(44).** Baker–Harman–Pintz (2001): for large x the interval [x − x^{0.525}, x] contains a prime; this is the
statement quoted, and it gives G_𝒬(Z) ≪ Z^{0.525} since large primes are closed. Within a tick the proper counters
of 6 and 9 (only 3) are constant, and C(q) changes at most twice for 3q; outputs are ≪ uL(u) by (27) of ANS-029A.
So each of 6, 9, 3q has ≪ (uL(u))^{0.525} visits per tick, uniformly in q. **CORRECT.** The report correctly says
this cannot be summed over all q.

## Not refereed

- ANS-029A §3 (extension towers), §4.4 beyond (16), §5.1, §5.3–§5.4, §6.1–§6.2 beyond the statements used, §7.3–§7.4,
  §8; ANS-029B §2–§3 tables beyond those used, §10–§15; ANS-031A §3 (kernel and Dirichlet series), §4 (static
  obstruction), §5, §7, §9; ANS-031B §4.1–§4.3, §4.5, §5, §6.4–§6.5, §7–§9.
- The input V ∼ √U (ANS-010 Theorem 3), used as "given".
