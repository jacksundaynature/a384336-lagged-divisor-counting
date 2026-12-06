# Referee report on ANS-043A (maximal-counter return lemma; contradiction with W_2)

Referee: Claude (Anthropic), an AI system; the report refereed here was written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06 (JST). W_2 = "5 occurs only finitely often in A384336".
Labels: CORRECT / GAP / WRONG, with line references to `ANS-043A-return.md`. Each statement was derived independently before
the author's proof was read; where my derivation differs from the author's, both are given.
Program: `programs/check_ans042.py` (written from the definition only; it does not use the author's
code).

Notation as in ANS-043A, lines 42–80: 1-based, C = C_N, F(y) = Σ_{d|y} C(d), P(y) = F(y) − C(y), U = C(3), H = Σ C(n)/n,
A(Q) = Σ_{n≤Q} C(n), J = max C, M = max_{j≤N+1} a(j), T = max_{1≤n≤N} τ(n), and, for a set G, H_G = Σ_{n∈G} C(n)/n,
b_G(X) = #{1 ≤ n ≤ X : n ∉ G}.

## Verdict

| Item (lines) | Verdict |
|---|---|
| Recurrence (1), a(j) ≤ j − 2 (lines 63–70) | **CORRECT** |
| Lemma 1, (2)–(4) (86–120) | **CORRECT** |
| Lemma 2, (6) (166–189) | **CORRECT** |
| Lemma 3, (7) (191–232) | **CORRECT** (all three groups; endpoints checked) |
| Corollary 4, (8)–(10) (234–280) | **CORRECT** |
| Lemma 5, (11)–(12) (282–343) | **CORRECT** |
| Lemma 6, (13)–(14) (345–399) | **CORRECT given** the crossing estimate (ANS-019A §4.1, refereed in ANS-036 §1); the estimate holds for every n ≥ 1 |
| Theorem 7, (15)–(16) and the contradiction (401–432) | **CORRECT given** the transfer H ≤ U^{ρ+o(1)} and the cubic bound; the cubic bound can be replaced by a shorter argument (§7) |
| (17), H ≥ U^{2−o(1)} (433–444) | **CORRECT given** ANS-039 (refereed CORRECT in ANS-040) |
| ANS-041 array section (122–146), the relaxation (148–164), the line table (446–475), (18)–(19) | not refereed (outside the requested scope; not used by Theorem 7) |

**No WRONG, no GAP.** The new part — Lemmas 2–3, Corollary 4, Lemma 5 — is unconditional and elementary, and it
survived every check below. The argument therefore proves, from the refereed paper inputs (crossing estimate, transfer)
and the Lean facts behind them, that **5 occurs infinitely often in A384336**. The paper steps that are not in Lean are
listed in §8.

All 22,823,964 numerical checks (§9) passed at N = 10³, 10⁴, 10⁵, 10⁶.

## 1. Recurrence and range of values (lines 63–70)

a(t+1) = Σ_{d|a(t)} C_t(d) − 1 = F_t(a(t)) − 1 for t ≥ 2 is the definition. Since F_{j−1} ≤ Σ_d C_{j−1}(d) = j − 1,
a(j) ≤ j − 2 for j ≥ 3; with a(1) = 1, a(2) = 2, every value at a position ≤ N is ≤ N (N ≥ 2), and every value at a
position ≤ N + 1 is ≤ N. **CORRECT.**

The counter F_t(y) increases by exactly 1 at each t with a(t) | y (one divisor gains one count). Hence at successive
own visits of y the outputs F_t(y) − 1 strictly increase (each own visit adds 1). **CORRECT.**

## 2. Lemma 1 (lines 86–120)

(2): the positions j = t + 1 with 3 ≤ j ≤ N are exactly the non-initial positions; j = 1, 2 give I_B. (3): the outputs
of y at times t ≤ N − 1 are distinct and lie in [1, F_{N−1}(y) − 1] ⊆ [1, F_N(y) − 1] (outputs are ≥ 1 because
a(·) ≥ 1). (4) is (3) with B = {n}, n ≥ 3 (I_B = 0). **CORRECT.**

## 3. Lemma 2 (lines 166–189)

Σ_{y≤X, y∈G} F(y) = Σ_d C(d)·#{y ≤ X : y ∈ G, d | y}; a pair (d, y) with y ∈ G, d | y has d ∈ G (divisor-closed),
and the count is ≤ ⌊X/d⌋. Hence ≤ Σ_{d∈G} C(d)⌊X/d⌋ ≤ X·H_G. **CORRECT.** Unvisited y are allowed; G need not
contain 1 here.

## 4. Lemma 3 (lines 191–232)

My derivation. Positions t with a(t) = x and 2 ≤ t ≤ N − 2: at most three positions (t = 1, N − 1, N) of the
C_N(x) visits are lost, so |I_x| ≥ C_N(x) − 3. For t ∈ I_x, y_t = a(t + 1) = F_t(x) − 1 ≤ F_N(x) − 1 = X_x, and the
y_t are distinct (§1).

- **Group 1** (y_t ∉ G): distinct elements of [1, X_x] \ G, so ≤ b_G(X_x). CORRECT.
- **Group 2** (y_t ∈ G, F(y_t) > Q): each such y_t contributes F(y_t) ≥ Q + 1 to Σ_{y≤X_x, y∈G} F(y) ≤ X_x H_G
  (Lemma 2, applied with X = X_x), so their number is < X_x H_G/Q. CORRECT.
- **Group 3** (y_t ∈ G, F(y_t) ≤ Q): the recurrence at index t + 1 ≥ 3 gives a(t + 2) = F_{t+1}(y_t) − 1. The
  lead's point: F_{t+1}(y_t) ≤ F_N(y_t) needs t + 1 ≤ N, which holds since t ≤ N − 2; the positions t + 2 ≤ N are
  distinct, and a(t + 2) ≤ Q − 1. So their number is ≤ A_N(Q − 1) ≤ A_N(Q). CORRECT.

(7) follows. If X_x = 0 (impossible for a visited x with t ≥ 2, but harmless) every group is empty. **CORRECT.**
(The bound may use A_N(Q − 1); no consequence.)

## 5. Corollary 4 (lines 234–280)

The lead's questions, answered one by one.

1. **F(x*) ≤ τ(x*)J and τ(x*) ≤ T.** F(x*) = Σ_{d|x*} C(d) ≤ τ(x*)·J. x* has C(x*) = J ≥ 1, so x* is a value at a
   position ≤ N, hence x* ≤ N (§1) and τ(x*) ≤ T = max_{n≤N} τ(n). CORRECT.
2. **The hypothesis b_G(X) ≤ εX is used only at X = X_{x*}.** X_{x*} = F(x*) − 1 ≤ N − 1 (F ≤ Σ C = N), so it lies in
   the range 1 ≤ X ≤ N where the hypothesis is assumed (or is 0). Then b_G(X_{x*}) ≤ εTJ ≤ J/4 and
   X_{x*}H_G/Q ≤ TJ·H_G/(4TH_G) = J/4. With (7): J ≤ 3 + J/2 + A(Q), i.e. (8). CORRECT.
3. **M ≤ TJ (10).** For 3 ≤ j ≤ N + 1: a(j) = F_{j−1}(a(j − 1)) − 1 with j − 1 ≤ N, so the source a(j − 1) is visited
   at a time ≤ N, its value is ≤ N (so τ ≤ T), and its counters at time j − 1 are ≤ the final counters C_N(d) ≤ J.
   Hence a(j) ≤ τ(a(j − 1))J − 1 ≤ TJ − 1. Positions 1, 2 carry 1, 2 ≤ TJ. So the maximum over positions ≤ N + 1 is
   indeed an output of a source visited by time N with counters ≤ J. CORRECT.
4. **(9).** A(Q) ≤ Q·Σ_{n≤Q} C(n)/n ≤ QH; Q ≤ 4TH_G + 1; so M ≤ T(2QH + 6) ≤ 8T²H_GH + 2TH + 6T. With
   H ≥ C(1) = 3 ≥ 1 (N ≥ 4), H_G ≥ C(1) ≥ 1 (1 ∈ G) and T ≥ 1: 2TH + 6T ≤ 8TH ≤ 8T²H_GH. CORRECT.

Remark. With G = ℕ (b_G = 0) Corollary 4 gives the unconditional M ≤ 16T²H², of the same strength as ANS-021A's
M ≤ TH². The gain of ANS-043A is entirely in replacing one factor H by the low-rank mass H_G, which the crossing
estimate controls at U^{1+o(1)}.

## 6. Lemma 5 (lines 282–343)

- **(12).** For n ≤ N: primes p ≤ √(log N) number ≤ √(log N), each with log(v + 1) ≤ log(log N/log 2 + 1); primes
  p > √(log N) have Σ v_p ≤ log N/log √(log N) = 2L_N and Σ log(v + 1) ≤ (log 2)Σ v ≤ 2(log 2)L_N. So
  log T ≤ (2 log 2 + o(1))L_N. CORRECT (weaker than Wigert's constant log 2, which is not needed).
- **Tail.** #{n ≤ X : Ω(n) > K} ≤ z^{−K}Σ_{n≤X} z^{Ω(n)} ≤ Xz^{−K}Σ_{n≤X} z^{Ω(n)}/n ≤ Xz^{−K}Π_{p≤X}(1 − z/p)^{−1}
  (z = 3/2 < 2, so every factor is finite and > 1). The product is increasing in X, so Π_{p≤N} gives a bound uniform
  in 1 ≤ X ≤ N (for X < 2 the left side is 0). log Π_{p≤N}(1 − z/p)^{−1} = zΣ_{p≤N}1/p + O(1) = O(log log N); the
  Mertens-free bound Σ_{p≤N} 1/p ≤ e·log ζ(1 + 1/log N) ≤ e·log(1 + log N) is right (p^{−1} ≤ e·p^{−σ} for p ≤ N,
  Σ_p p^{−σ} ≤ log ζ(σ), ζ(σ) ≤ σ/(σ − 1)). With K_N = ⌈10L_N⌉:
  log(Tε) ≤ (2 log 2 − 10 log(3/2) + o(1))L_N = (−2.67 + o(1))L_N → −∞. **CORRECT, uniform in X ≤ N.**
- G_N is divisor-closed (Ω(d) ≤ Ω(n) for d | n) and contains 1. CORRECT.

## 7. Lemma 6 and Theorem 7 (lines 345–444)

**The crossing estimate, for all n.** I re-derived it in the counting form of ANS-036 §1 (5). For any n ≥ 1 (visited
or not): the own-visit outputs of n at times 2 ≤ t ≤ N are distinct pre-event values in [0, F(n)); those in
Φ_N = {x ∉ 3ℕ ∪ 4ℕ : Ω(x) ≤ K'_N} (K'_N = O(log log N)) are occurrences of Φ_N-values at distinct positions ≤ N + 1, at
most G(N + 1) = (U + 1)N^{o(1)} of them (ANS-019A (15)–(16), whose W_2 inputs are `Adjoin.primes_le_two`,
`Adjoin.no_third_delivery`, `Adjoin.no_new_emitter`); those outside Φ_N are ≤ (1 − δ)F(n) + O(1) with an O(1)
independent of n. Hence C(n) ≤ 1 + (1 − δ)(C(n) + P(n)) + G + O(1), i.e. C(n) ≤ κP(n) + B_N with κ = (1 − δ)/δ and
B_N = (G + O(1))/δ, **for every n ≥ 1**: n = 1 (P = 0, C(1) = 3), n = 2, the emitters 3 and 4 (the derivation itself gives
C(3) ≤ κC(1) + B_N; it uses nothing special about the source), and unvisited n (C = 0). "Enlarge B_N to cover
the initial values" (line 357) is therefore not even needed. **CORRECT.**

**(14).** Induction on Ω(n): with m(n) = Ω(n)!/Π v_p(n)! (the number of prime words of n) and q = 1 + κ,
C(n) ≤ B + κΣ_{j<r} q^j B·Σ_{d|n, Ω(d)=j} m(d). The injection "word of d ↦ word of d followed by the primes of n/d in
increasing order" is injective (the prefix of length j recovers the word of d, hence d), so Σ_{d|n,Ω(d)=j} m(d) ≤ m(n).
Then C(n) ≤ B + Bm(n)κ(q^r − 1)/(q − 1) = B + Bm(n)(q^r − 1) ≤ Bm(n)q^r. Base n = 1: C(1) ≤ B. **CORRECT.**

**(13).** Σ_{n≤N, Ω(n)=r} m(n)/n ≤ (Σ_{p≤N} 1/p)^r = S^r (multinomial expansion; equality over n with all prime
factors ≤ N). Only n ≤ N carry C(n) > 0. So H_{G_N} ≤ B_N Σ_{r≤K_N}(qS)^r ≤ B_N(K_N + 1)(qS)^{K_N} and
log[(K_N + 1)(qS)^{K_N}] = O(L_N log log log N) = o(log N). **CORRECT**: H_{G_N} ≤ (U + 1)N^{o(1)}, with the o(1)
an explicit function of N.

**Conversion N^{o(1)} = U^{o(1)}.** Needs log N = O(log U). ANS-043A takes N ≤ U^{2ρ+o(1)} (Lean `harm2_a384336`,
H ≥ N^{1/2−o(1)}, plus the transfer). CORRECT. A self-contained alternative that needs neither: N = Σ_{n≤M} C(n) ≤
M·H, and Corollary 4 with Lemma 6 and the transfer give M·H ≤ 16T²H_GH² ≤ (U + 1)^{1+2s}N^{o(1)} for every fixed
s > ρ; hence N^{1−o(1)} ≤ (U + 1)^{1+2s}. (U → ∞ is unconditional: 3 delivers every k + 2, Lean `three_emits`.)

**Theorem 7.** M ≤ 16T²H_GH ≤ N^{o(1)}·(U + 1)N^{o(1)}·(U + 1)^sN^{o(1)} = U^{1+s+o(1)} for every fixed s > ρ.
Uniformity: every o(1) is an explicit function of N (T_N, ε_N, K_N, K'_N, the factors in G and in the transfer), so
the bound holds at every sufficiently large horizon, which is what the cubic bound needs. ρ < 2: ζ(2) <
1 + Σ_{n≥2} 1/(n(n − 1)) = 2 and ζ decreases. With M ≥ U^{3−o(1)} (ANS-033A Thm 2, refereed in ANS-034/036) this
is a contradiction. **CORRECT.**

**The cubic bound is not needed in full.** Given M ≤ U^{1+s+o(1)} with 1 + s < 3:
1. (Lean `pred_three`, `pred_three_pf`, `pred_three_fresh`, `clock_inj`, `cube_lb`.) The predecessor x of an occurrence
   of 3 with clock u (number of earlier 3s) is fresh, and every prime factor of a composite x exceeds u + 2; if x is not
   prime and not a product of two primes then x ≥ (u + 3)³. Clocks of distinct occurrences are distinct. Since
   x ≤ M, at most M^{1/3} + O(1) occurrences have such a predecessor.
2. (Lean `Ecount_bound`, with √N replaced by √M — a two-line change, since a rank-two predecessor rs ≤ M has
   r ≤ √M.) The other occurrences number ≤ π(U + V + 4) + O(1) + O(M^{1/4}).
3. Hence U ≤ M^{1/3} + π(2U + 4) + O(M^{1/4}) + O(1) ≤ U^{(1+s)/3+o(1)} + O(U/log U) + U^{(1+s)/4+o(1)}, impossible
   for large U. This uses neither the occupancy bound, nor H ≥ √N, nor Ω ≤ 3, nor ANS-035A. (The lead's chain;
   checked.) Written out in `notes/13_five_infinite.md`.

**(17), H ≥ U^{2−o(1)}.** From U^{3−o(1)} ≤ M ≤ U^{1+o(1)}H, and with ANS-039 in place of the older transfer.
CORRECT (as a consequence; not needed).

## 8. What the conclusion rests on

Paper (not Lean): (a) the unconditional prime inversion ANS-019A (12)–(13); (b) the W_2 inversion outside 3ℕ ∪ 4ℕ and
the crossing estimate, ANS-019A (14)–(16); (c) the transfer, ANS-019A Lemmas 1–2 with (17); (d) ANS-043A Lemmas 2–3,
Corollary 4, Lemmas 5–6 (this report); (e) the final count (§7) with standard π(x) = O(x/log x) and
T_N = N^{o(1)}. Lean: the recurrence facts, emitters, the W_2 prime facts, the predecessor/clock lemmas, the nonclosed
count. Refereed: (a)–(c) in ANS-024 and ANS-036 §1, (d) here.

## 9. Numerical checks (`check_ans042.py`, N up to 10⁶)

Generation from the definition (cross-checked against literal eligible-history counting for n ≤ 1001). At
N = 10³, 10⁴, 10⁵, 10⁶, all exact (integer or Fraction comparisons; float only to locate tight cases, which are then
redone exactly):

- Lemma 1: identity (2) for B = [1, 2^k] and B = 3ℕ; (3) for B = [1, 2^k]; (4) for every visited n ≥ 3; strict
  increase of outputs at every repeated visit.
- Lemma 2: (6) for G = {Ω ≤ K}, K ∈ {1, 2, 3, 4, 6}, on a grid of X up to N, including the middle term
  Σ_d C(d)⌊X/d⌋.
- Lemma 3: for every visited x, every K ∈ {1, 2, 3, 4, 6}, every Q in a grid of 25 values up to 4N: the groups formed
  explicitly; y_t distinct and ≤ X_x; t + 2 ≤ N; a(t + 2) ≤ F_N(y_t) − 1; group 1 ≤ b_K(X_x); Q·#group 2 < Σ F(y) ≤
  X_xH_K; group 3 ≤ A(Q); and (7).
- Corollary 4 with explicit G = {Ω ≤ K*}, K* the least K with T·max_{X≤N} b_K(X)/X ≤ 1/4: F(x*) ≤ τ(x*)J;
  J ≤ 2A(Q) + 6; a(j) ≤ τ(a(j − 1))J − 1 for every 3 ≤ j ≤ N + 1; M ≤ TJ; (9).

| N | U | V | M | J | x* | T | H | K* | H_{K*} | TJ | 16T²H_{K*}H |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10³ | 33 | 27 | 247 | 33 | 3 | 32 | 68.136 | 8 | 68.136 | 1,056 | 7.6·10⁷ |
| 10⁴ | 147 | 123 | 1,494 | 147 | 3 | 64 | 313.368 | 9 | 313.368 | 9,408 | 6.4·10⁹ |
| 10⁵ | 669 | 548 | 9,715 | 669 | 3 | 128 | 1,481.308 | 11 | 1,481.308 | 85,632 | 5.8·10¹¹ |
| 10⁶ | 3,455 | 2,805 | 63,231 | 3,455 | 3 | 240 | 7,630.172 | 12 | 7,630.167 | 829,200 | 5.4·10¹³ |

The 10⁵ row agrees with ANS-043A (lines 496–503). In this range the maximal counter is always 3 (J = U), so
M ≤ TJ = TU holds directly; the corollary's numerical bounds are very loose (A(Q) = N here), as the author says. Low-rank
mass: H_{Ω≤2}/U ≈ 1.67, H_{Ω≤6}/U ≈ 2.2 at every horizon, consistent with H_G ≈ U^{1+o(1)}. These are finite
unconditional checks; they do not test the W_2 regime.
