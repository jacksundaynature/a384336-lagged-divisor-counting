> **Public-export note.** This audit was written by an AI system (Claude, Anthropic), in an instance independent of the one that wrote `notes/13_five_infinite.md`, not by a human. It is the third independent check of the chain for "5 occurs infinitely often in A384336" (with ANS-042 and ANS-045). Local file links are replaced by bare file names and remarks about the computing environment are removed; the mathematics is unchanged. Since this audit, the whole chain has been formalized in Lean (`five_infinite`).

# ANS-044 — Independent adversarial audit of the chain "5 occurs infinitely often in A384336"

Auditor: Claude (Anthropic), an AI system, in an instance independent of the one that wrote note 13. Date:
2026-12-06 (JST; work started 12:24:57 JST). Labels: CONFIRMED (re-derived by me) / GAP / WRONG. Programs (not
included in this export): `seq.c`, `seqcheck.c`, `pred3.c`, `lemmas.py`; output `lemmas_1e6.out`. No Lean was run.

Method. For every link I first wrote my own proof from the definition (before reading the written proof of that
link where possible), then compared. Notation as in the request: W = W_2 = "5 occurs finitely often",
U = C_N(3), V = C_N(4), H = Σ C_N(n)/n, M = M_N = max_{j≤N+1} a(j), F_N(y) = Σ_{d|y} C_N(d),
P_N(y) = F_N(y) − C_N(y), J = max_n C_N(n), T = T_N = max_{n≤N} τ(n), S = 3ℕ ∪ 4ℕ, ζ(ρ) = 2.

## 0. Verdict

**I found no error.** Every link of the chain (A) ← (B), (C), (D) is valid as a paper proof, with the completions
listed in §5 (none of them changes a statement). The written proofs are terse in several places (squares in the
rank-two count; which W-input is used where in the crossing estimate; ineffective o(1)), but each gap is a
presentation gap that I could close from Lean-checked facts and elementary arguments.

| Link | Verdict |
|---|---|
| ANS-043A Lemma 1 (arrival accounting, (2)–(4)) | CONFIRMED (own derivation; numerically exact) |
| ANS-043A Lemma 2 (divisor-closed averaging (6)) | CONFIRMED |
| ANS-043A Lemma 3 (finite return inequality (7)) | CONFIRMED; each of the three groups re-proved and checked separately |
| ANS-043A Corollary 4 ((8), (9), (10)) | CONFIRMED (unconditional) |
| ANS-043A Lemma 5 (T_N ε_N → 0) | CONFIRMED |
| ANS-043A Lemma 6 (H_{G_N} ≤ U^{1+o(1)}) | CONFIRMED given (C) and N ≤ U^{O(1)}; the injection Σ_{d|n,Ω(d)=j} m(d) ≤ m(n) re-proved and checked |
| ANS-043A Theorem 7 and the contradiction | CONFIRMED |
| (B) ANS-033A Prop. 1, Thm 2 (M ≥ U³(1 − O(1/log U))) | CONFIRMED; the square case of "rank-two fresh ⇒ nonclosed ⇒ O(Y^{1/4})" rests in the written chain on the paper table ANS-027A Lemma 2 / ANS-029B §4; I replace it by a 5-line argument from Lean facts (§3.3) |
| (B) ANS-029B (4), (5), (8) upper half, (9) | CONFIRMED (the needed parts are Lean: `A_pq_before_B`, `pq_two_or_six`, `V_le_sqrt_U`) |
| (C) crossing C_N(n) ≤ B_N + κP_N(n) for all n, B_N ≤ (U+1)N^{o(1)} | CONFIRMED for every n ≥ 1 (including 1, 2, 3, 4, primes, unvisited n) |
| (C) transfer H ≤ (U+1)^s N^{o(1)} (s > ρ), N ≤ U^{2ρ+o(1)}, H ≤ U^{ρ+o(1)} | CONFIRMED, no circularity |
| (D) Lean statements used | CONFIRMED: statements say what the paper uses (indexing and quantifier order checked, §4) |

## 1. Link (A): ANS-043A

### 1.1 My own derivation (written before comparing)

Facts from the definition: for t ≥ 2, a(t+1) = F_t(a(t)) − 1 (F_t includes the current visit). At two visits
t₁ < t₂ of the same source y, F_{t₂}(y) ≥ F_{t₁}(y) + 1 (the own visit at t₂ is new; all other counters are
non-decreasing), so the outputs of one source are strictly increasing, hence distinct, and all ≤ F_N(y) − 1.
Also a(j) ≤ j − 2 for j ≥ 3 (a(t+1) = #{k ≤ t−1 : a(k) | a(t)}), so all values up to position N are ≤ N, and
F_N(y) ≤ N.

*Return lemma.* Fix a source x and put X = F_N(x) − 1. The visits t ∈ [2, N−2] of x (at least C_N(x) − 3 of them)
have pairwise distinct first successors y_t = a(t+1) ≤ X. Split them: (i) y_t ∉ G: at most #([1,X] \ G);
(ii) y_t ∈ G, F_N(y_t) > Q: since the y_t are distinct elements of G ∩ [1,X], Markov gives at most
Q^{-1} Σ_{y≤X, y∈G} F_N(y) ≤ X H_G / Q, where the last step needs G divisor-closed:
Σ_{y≤X,y∈G} F_N(y) = Σ_{d∈G} C_N(d)·#{y ≤ X : y ∈ G, d | y} ≤ X Σ_{d∈G} C_N(d)/d;
(iii) y_t ∈ G, F_N(y_t) ≤ Q: then a(t+2) = F_{t+1}(y_t) − 1 ≤ Q − 1 at the distinct positions t+2 ≤ N, so at most
A_N(Q). This is exactly (7). For x* with C_N(x*) = J: X < F_N(x*) ≤ τ(x*)J ≤ TJ (x* ≤ N). If #([1,X]\G) ≤ εX for
all X ≤ N and εT ≤ 1/4, and Q = ⌈4TH_G⌉, then groups (i), (ii) are each ≤ J/4, so J ≤ 6 + 2A_N(Q). Every value
a(j), 3 ≤ j ≤ N+1, is ≤ τ(a(j−1))·max_n C_{j−1}(n) ≤ TJ, so M ≤ TJ ≤ T(6 + 2(4TH_G + 1)H) using
A_N(Q) ≤ QH. This is (8)–(10). **Unconditional.** Note that with G = ℕ it is the known M ≤ O(T²H²); the content
is that one H may be replaced by H_G.

*Rank cutoff.* Take G = {Ω(n) ≤ K}, K = ⌈10 log N / log log N⌉ (divisor-closed). By Rankin with z = 3/2 < 2,
#{n ≤ X : Ω(n) > K} ≤ X z^{-K} Π_{p≤X}(1 − z/p)^{-1} ≤ X z^{-K}(log N)^{O(1)}, uniformly for X ≤ N, and
log T_N ≤ (log 2 + o(1)) log N/log log N (Wigert; ANS-043A proves the weaker 2 log 2, enough). Hence
log(T_N ε_N) ≤ (log 2 − 10 log(3/2) + o(1)) log N/log log N → −∞. So Corollary 4 applies for all large N.

*Low-rank harmonic mass.* From (C): C_N(n) ≤ B + κ Σ_{d|n,d<n} C_N(d) for every n ≥ 1 (B enlarged so that
C_N(1) = 3, C_N(2) = 2 are covered). Induction on Ω with q = 1 + κ: C_N(n) ≤ B q^{Ω(n)} m(n), where
m(n) = Ω(n)!/Π v_p(n)! counts the orderings of the prime factors; the induction needs
Σ_{d|n,Ω(d)=j} m(d) ≤ m(n) (extend an ordering of d's primes by the primes of n/d in increasing order: injective),
then C ≤ B + κB m(n) Σ_{j<r} q^j = B + B m(n)(q^r − 1) ≤ B m(n) q^r. Summing,
H_G ≤ B Σ_{r≤K} q^r Σ_{n≤N, Ω(n)=r} m(n)/n ≤ B Σ_{r≤K} (q S_N)^r, S_N = Σ_{p≤N} 1/p = log log N + O(1), and
K log(q S_N) = O(log N · log log log N / log log N) = o(log N). So H_G ≤ B_N N^{o(1)}.

With B_N ≤ (U+1)N^{o(1)} and N ≤ U^{2ρ+o(1)} (both from (C), §2), H_G ≤ U^{1+o(1)}, T = U^{o(1)}, H ≤ U^{ρ+o(1)},
so M ≤ U^{1+ρ+o(1)}. With (B), M ≥ U³(1 − o(1)), and U → ∞ (Lean `a384336_three_four_infinite`), this is
impossible because ρ < 2 (ζ(2) = π²/6 < 2 and ζ is decreasing on (1, ∞)).

### 1.2 Comparison with the text

My derivation coincides with ANS-043A lines 86–432 step by step. Specific checks:
- Line 68 "a(j) ≤ j − 2 for j ≥ 3": correct (also needed so that X_x ≤ N − 1 lies in the range of (11)).
- Lines 208–214: positions 2 ≤ t ≤ N − 2, at most three omitted (t = 1, N − 1, N): correct; t = 1 is never a
  visit with the recurrence form anyway.
- Line 228 "a(t+2) = F_{t+1}(y_t) − 1 ≤ F_N(y_t) − 1 ≤ Q": correct (it is even ≤ Q − 1).
- Line 256: uses τ(x*) ≤ T with T defined over all n ≤ N (line 60): correct since x* is a visited value ≤ N.
- Line 270 "(10) M_N ≤ TJ": correct for positions 3..N+1; positions 1, 2 carry 1, 2.
- Lines 296–309: the divisor bound with constant 2 log 2 is correct (the small-prime part is
  O(√log N · log log N) = o(L_N)).
- Lines 311–340: Rankin bound correct; the Euler product needs z < 2 (factor at p = 2 is 4).
- Lines 366–378: the injection and the induction are correct (checked numerically for all n ≤ 10⁵, §6).
- Lines 389–393: "O(K_N log log log N) = o(log N)" correct; the o(1) is extremely slow (at N = 10¹⁰⁰ the
  factor (qS_N)^{K_N} still exceeds N), but only the asymptotic statement is used, so this is not a gap.
- Lines 395–399: K_N ≤ 50 log U/log log U uses N ≤ U⁴, which follows from N ≤ U^{2ρ+o(1)}, 2ρ < 3.46: correct.
- Line 417: the description of the cubic mechanism ("fresh rank-three predecessors") is accurate, but only
  "rank ≥ 3" is needed for (16) (see §3).

**Verdict (A): CONFIRMED.** Lemmas 1–3, Corollary 4 and Lemma 5 are unconditional and elementary.

## 2. Link (C): the crossing estimate and the transfer

### 2.1 My derivation

Counter. For x ≥ 3 and t ≥ 5 put L_t(x) = F_t(x) − 1 = b_x + Σ_{d|x, d≥3} C_t(d) with b_x = 2 + 2·[2 | x]
(C(1) = 3 from t = 4 on, C(2) = 2 from t = 5 on). Each time step changes one counter by one, so L_t(x) passes each
integer level in (b_x, L_N(x)] exactly once, either at an own event (a visit of x, and then the level is the output
a(t+1)) or at a proper-divisor event (an occurrence of some d | x, 3 ≤ d < x; there are P'_N(x) ≤ P_N(x) of those).

(12)/(13), unconditional. Prime levels passed at own events are prime outputs of x; they are distinct primes that
are visited by time N+1; each visited prime p ≥ 5 has a first visit, whose output is C(1) + 0 = 3 (in general the
j-th visit of p outputs j + 2). So π(L) − π(b_x) ≤ U_{N+2} + O(1) + P, hence C_N(x) ≤ L_N(x) ≤ R(U + P + O(1)),
R = O(log N); induction gives C ≤ (U + O(1))R·w_R(x) with Σ w_R(x)x^{−z} = ζ(z)/(1 − R(ζ(z) − 1)), z = O(log log N):
A_N(X) ≤ (U + 1) exp(O((1 + log X) log log N)).

(14), under W. Let t₅ be the last occurrence of 5. A prime p's third visit outputs 5, so the primes visited
≥ 3 times form a finite set; let P₀ exceed it (Lean `primes_le_two`, uniform: ∃P ∀p ≥ P ∀n, C n p ≤ 2). Since 3
and 4 recur (Lean), they deliver every p ≥ 5 (3's outputs are U + 2, 4's are V + 4, both consecutive; Lean
`three_emits`, `four_emits`). Hence a source x ∉ {3, 4} never outputs a prime p ≥ max(P₀, 5) (Lean
`no_third_delivery`). As outputs of x are distinct, x outputs each prime < P₀ at most once. So for x ∉ {3, 4}:
π(L) ≤ π(b) + π(P₀) + P, i.e. C ≤ L ≪ (P + 1) log(P + 2), constants depending only on P₀. For x ∉ S of rank k,
all divisors d ≥ 3 of x are ∉ S (hence ∉ {3, 4}) and have rank < k, so P ≤ 2^k M_{k−1}, and
log M_k ≤ log M_{k−1} + O(k) + O(log log M_{k−1}) gives M_k ≤ exp(O(k²)): **every successor of a non-S value of
rank ≤ k is ≤ X_k = exp(O(k²)), uniformly in N.** (Finite multiplicity of small primes, ANS-036 item (ii), is not
needed here: distinctness of outputs suffices.)

(15)/(16). Occurrences (positions ≤ N + 1) of values in Φ = {n ∉ S : Ω(n) ≤ K'}, K' = c log log N, have distinct
successor positions and successors ≤ X_{K'}, so their number G ≤ A_{N+2}(X_{K'}) + 1 ≤ (U + 1) exp(O((log log N)³))
= (U + 1)N^{o(1)}.

Crossing, every x. #(Φ ∩ [1, y]) ≥ (1/2 − ε_N) y − 2 for y ≤ N (S has density 1/3 + 1/4 − 1/12 = 1/2; ε_N from the
Rankin tail with K' = c log log N). The Φ-levels in (b_x, L] are passed either at own events — then the output is an
occurrence of a Φ-value, at most G of them **in total over all sources** — or at proper-divisor events (≤ P). Hence
(1/2 − ε_N)(C + P + b) − O(1) ≤ G + P, i.e. C ≤ κP + B_N with κ = (1/2 + ε)/(1/2 − ε) → 1 and
B_N = (G + O(1))/(1/2 − ε) ≤ (U + 1)N^{o(1)}. This holds for **every** x ≥ 3 (visited or not; for x = 3 it says
U ≤ 3κ + B_N; consistent, because about half of the U consecutive outputs 4, …, U + 2 of 3 lie in Φ, so
G ≳ U/2 and B_N ≳ U), and for x = 1, 2 after enlarging B_N. It holds with P_N over all
proper divisors (including 1, 2), because that only enlarges the right side.

Transfer (ANS-019A Lemmas 1, 2). From C ≤ B w_κ with Σ w_κ(x)x^{−s} = ζ(s)/(1 − κ(ζ(s) − 1)) < ∞ for s > ρ and κ
close to 1: A_N(X) ≤ (U+1)N^{o(1)} X^s, and successors of sources of rank ≤ K' are ≤ (U + 1)N^{o(1)}(1+κ)^{K'}K'!
= (U + 1)N^{o(1)}. The weighted extraction H ≤ (4/3)W + 16/3 (I re-derived (1)–(3) of ANS-019A: the low-Ω levels
in (b, L] number ≥ (1 − ε)L − b and are passed at proper-divisor events or at own events counted by r_N(x)) and the
two-step injection give H ≤ (U + 1)^s N^{o(1)}. Lean `harm2_a384336` gives N − 3 ≤ 4𝔥_M H² with M ≤ N, so
H ≥ N^{1/2 − o(1)}; hence U ≥ N^{1/(2s) − o(1)}, N ≤ U^{2ρ + o(1)}, and H ≤ U^{ρ + o(1)}, B_N ≤ U^{1 + o(1)}.

**Circularity.** None: the transfer uses only (12)–(16) and the crossing at horizon N with explicit N^{o(1)}
factors; N ≤ U^{O(1)} is derived afterwards and only used to rename N^{o(1)} as U^{o(1)}. Neither (A) nor (B) is used.

### 2.2 Comparison with the text (ANS-019A §4.1, ANS-036 §1)

- ANS-019A lines 365–381 call (14) "prime avoidance outside S, followed by induction"; the text does not say
  that "large primes are never output by a non-emitter" requires U, V → ∞ (both emitters deliver every large
  prime). This is supplied by the Lean facts above; I record it as a completed step, not a gap in validity.
- ANS-036 line 48 phrases the crossing as "its outputs outside Φ_N number at most (1 − δ)L + O(1), its outputs in
  Φ_N at most G": identical to mine. ANS-019A line 403 "crossing its levels" is the same argument.
- ANS-019A (12) uses P over divisors 3 ≤ d < x (line 65), ANS-043A Lemma 6 over all d < x; the second is weaker,
  so it is implied.
- The answers to the request's specific questions: B_N ≤ (U + 1)N^{o(1)} is what is proved; B_N ≤ U^{1+o(1)}
  follows from N ≤ U^{2ρ+o(1)}, which is obtained without circularity (above). The prime-free output property is
  used **only** to bound successors of non-S low-rank values (14); the bound C ≤ κP + B then comes from the density
  1/2 of the complement of S, with B the total number of occurrences of low-rank non-S values (one global quantity,
  the same for all sources).

**Verdict (C): CONFIRMED**, valid for all n.

## 3. Link (B): the cubic bound M_N ≥ U³(1 − O(1/log U))

### 3.1 My derivation

(a) Predecessors of 3 (unconditional, t ≥ 5): a(t+1) = 3 iff a(t) = x is odd, x is visited for the first time at t,
and no divisor 1 < d < x of x was visited before t. (F_{t−1}-form: 3 = Σ_{d|x} C_{t−1}(d) with C(1) = 3; x even
would add C(2) = 2.) Checked on all t ≤ 10⁷ (§6).

(b) Let the event be a(t) = y, a(t+1) = x (fresh), a(t+2) = 3, u = U_t. If y = 3 then x = u + 2, and a composite
u + 2 has a prime factor ≤ (u+2)/2 already delivered by 3, so x is prime. If y = 4 then x = V + 4 ≤ U_t + 2 for large
t (Lean `lemma3`, k = 1), so x was already delivered by 3 and is not fresh. So for composite x, y ∉ {3, 4}, the
u-th visit of 3 is at time ≤ t − 1, every integer in [4, u + 2] is visited by time t, and since no prime factor of x
was visited, P⁻(x) > u + 2 and x > (u + 2)^{Ω(x)} (unconditional; checked, §6).

(c) Prime x: for x ≥ max(P₀, 5), the first visit of x is A(x) (non-emitters never output x; B(x) after A(x) since
V + 4 ≤ U eventually). So the number of 3's with prime predecessor, up to N, is ≤ π(U_N + 2) + O(1).

(d) Rank two, x = rs (r < s) or r², with r, s > u + 2, hence r ≥ P₀ and all visits of x after the last 5 and the
last 7 (they are at positions ≥ x ≥ (u + 2)²) once u is large. The compulsory arrivals A(x), B(x) are visits of x
distinct from the first visit (whose supplier is not 3, 4), so μ(x) ≥ 3.
- x = rs: Lean `pq_two_or_six` (∃P ∀ P ≤ p < q) gives μ ∈ {2, 6}, so μ = 6. The j-th visit outputs 2 + j + C(r) + C(s);
  six strictly increasing outputs ≤ 2 + 6 + 4 = 12 that avoid the eventually-forbidden values must be
  3, 4, 6, 8, 9, 12, so the second visit outputs 4 with C(r) = C(s) = 0.
- x = r²: the j-th visit outputs 2 + j + C(r). The second visit outputs 4 (C(r) = 0), 5 (forbidden) or 6 (C(r) = 2);
  in the last case the third visit, which exists, outputs ≥ 7 with C(r) = 2, i.e. exactly 7, forbidden (Lean
  `fin7`). So the second visit outputs 4 with C(r) = 0.
In both cases this occurrence of 4 precedes A(r), hence precedes A(⌈√Y⌉) when x ≤ Y; distinct x give distinct
occurrences; so the number of such x ≤ Y is ≤ V at the time U = ⌈√Y⌉ − 2, which is O(Y^{1/4}) by Lean
`V_le_sqrt_U` (2(V/4)² ≤ U + 2 for V ≥ V₀).

(e) With Y = M_N ≤ (N + T²)/2 (Lean `max_a384336`) and N ≤ U^{2ρ+o(1)}: O(M_N^{1/4}) = U^{ρ/2 + o(1)} = o(U/log U).
So all but π(U+2) + O(M^{1/4}) + O(1) = O(U/log U) of the U occurrences of 3 up to N have a fresh predecessor with
Ω ≥ 3 and P⁻ > u + 2. Take the last one: its u ≥ U − O(U/log U) and its x ≤ M_N, so
M_N > (u + 2)³ ≥ U³(1 − O(1/log U)). If there were no such event at all, the same count would give
U ≤ O(U/log U) + O(U^{0.87}), impossible as U → ∞. Ω ≥ 4 never needs to be excluded.

### 3.2 Comparison with the text (ANS-033A Prop. 1, Thm 2; ANS-029B §4–§6)

- ANS-033A lines 125–129 exclude Ω ≥ 4 with M_t ≤ u^{2ρ+o(1)}. Harmless but unnecessary: (16) needs only Ω ≥ 3.
  This answers the request's circularity question: rank ≥ 4 exclusion is not used by the cubic bound, and where it
  is used it rests on (C) + occupancy, not on (A) or (B).
- ANS-033A line 137 "A rank-two fresh composite receives an E-arrival before either compulsory arrival and hence is
  nonclosed": for semiprimes this is Lean (`pq_two_or_six`) plus the 6-output forcing above; for squares the
  written chain relies on the paper table ANS-029B §4 / ANS-027A Lemma 2 (not formalized: the LAdjoin header says
  so). **Completion:** the argument in (d) needs only `fin7`, `fin5`-cutoff and the existence of A(r²), B(r²).
- ANS-029B (9) proof (lines 280–291): correct; it uses only the upper half of (8), which is Lean.
- ANS-033A line 72 lists "V_t ∼ √U_t (ANS-010)" as an input; only V ≤ C√U is used (ANS-036 §3 is right).
- ANS-033A Thm 2 line 167 "every subsequent occurrence of 3 belongs to the prime or rank-two exceptions": correct,
  together with the O(1) early events.

**Verdict (B): CONFIRMED.**

## 4. Link (D): Lean statements (read, not run)

| Theorem (file) | Statement as written | Used as | Check |
|---|---|---|---|
| `primes_le_two` (LAdjoin:276) | under h5: ∃P ∀p prime, P ≤ p → ∀n, C n p ≤ 2 | uniform P₀ | uniform (∃P before ∀p): OK |
| `no_third_delivery` (LAdjoin:531) | given that P, prime p ≥ P, p ≥ 5, A(t+1) = p, A t ∉ {3,4} → False | non-emitters never output large primes | OK (0-based, A i = a(i+1)) |
| `fin7`, `cutoff` (LAdjoin:308, 352) | 7 finite; ∃T ∀t ≥ T, A t ∉ {5,7,10,11,13,14,17} | forbidden small outputs | OK |
| `pq_two_or_six` (LAdjoin2:113) | ∃P ∀p q primes, P ≤ p < q → eventually C(qp) ∈ {2,6} | μ(rs) ∈ {2,6}, uniform | OK |
| `A_pq_before_B` (LAdjoin2:205) | ∃P ∀ P ≤ p < q: sA(qp) < sB(q) | ANS-029B (4) | OK |
| `V_le_sqrt_U` (LAdjoin2:408) | ∃V₀ ∀n, V₀ ≤ C n 4 → 2(C n 4 / 4)² ≤ C n 3 + 2 | V ≤ C√U at every time | OK (holds at every n, as needed at time A(⌈√Y⌉)) |
| `lemma3` (LAdjoin:822) | ∀k ∃N₀ ∀n ≥ N₀, k(C n 4 + 4) ≤ C n 3 | 4 delivers only already-delivered values | OK |
| `three_emits`, `four_emits`, `sA_spec`, `sB_spec` | 3 outputs every x ≥ 3, 4 every x ≥ 5 | compulsory arrivals exist | OK, unconditional |
| `a384336_three_four_infinite` | 3, 4 occur infinitely often | U, V → ∞ | OK |
| `occupancy_a384336`, `max_a384336` (LOccupancy) | 2A(i+1) ≤ i + 1 + τ(A i)² (i ≥ 1); all A t ≤ (N + 1 + T²)/2 for t ≤ N+1 | M ≤ (N + T²)/2 in 1-based form | OK (0-based i = t − 1) |
| `harm2_a384336` (LHarm2) | N − 2 ≤ 4𝔥_M H², H = Σ_{d≤M} #{j ≤ N : A j = d}/d (0-based) | H ≥ N^{1/2−o(1)} | OK (1-based N' − 3 ≤ 4𝔥_M H_{N'}²) |
| `emitter_general`, `no_new_emitter` | recurring v with finite proper divisors ≥ 3 outputs all large integers; contradiction with h5 for v ≥ 5 | finite multiplicity of fixed non-S values | OK; not actually needed for the chain beyond `fin7`, `cutoff` |

The hypothesis `h5 : ¬ {i | A i = 5}.Infinite` is exactly W.

## 5. Places where the written proofs were incomplete, and how I completed them

1. ANS-019A (14) / ANS-036 item 3(i): "a large prime is never output by a non-emitter" needs both emitters to
   deliver every large prime (U, V → ∞). Completed from `three_emits`, `four_emits`, `no_third_delivery`.
2. ANS-036 item 3(ii) ("small primes ≥ 5 have finite multiplicity") is cited as a W-input of the crossing; it is
   not needed: a source outputs each value at most once, so small-prime own crossings are ≤ π(P₀).
3. ANS-033A Prop. 1 line 137 for prime squares: completed in §3.1(d) from `fin7` and `cutoff` without the paper table.
4. ANS-033A Prop. 1 lines 125–129: the Ω ≥ 4 exclusion is not needed for Theorem 2; Ω ≥ 3 suffices.
5. ANS-033A Prop. 1 line 121 "its supplier is not 3 or 4, eventually": the y = 4 case needs V + 4 ≤ U + 2
   (Lean `lemma3`), the y = 3 case the remark that u + 2 is then prime (written out in §3.1(b)).
6. ANS-043A Lemma 6 and Theorem 7: all o(1) are asymptotic in N only (no uniformity in other parameters is
   required); the convergence is ineffective and very slow (log log log N/log log N), which is irrelevant for a
   proof by contradiction at some (unspecified) large N.
7. ANS-043A line 395: N ≤ U⁴ eventually, from N ≤ U^{2ρ+o(1)}; stated, correct.

None of these is an error; items 1, 3, 5 are steps the text asserts without proof.

## 6. Numerical tests (all unconditional; they do not and cannot test the W-regime)

Own generator `seq.c` from the definition; first terms 1, 2, 1, 1, 2, 4, 5, 3, 3, 4, 6, 7, 3, 5, …; a(10⁶ + 1) =
8192, U_{10⁶} = 3455, V = 2805 (agrees with the independent values in ANS-029B §13).

`seqcheck 10000000` (all t ≤ 10⁷, 0 failures in every row):

| Check | Checks | Failures |
|---|---:|---:|
| recurrence recomputed by trial-division divisor sums (t ≤ 2·10⁵) | 199,999 | 0 |
| a(t+1) = 3 ⟺ a(t) odd, fresh, no visited divisor 1 < d < a(t) (t ≥ 5, both directions) | 9,999,996 | 0 |
| prime p at its j-th visit outputs j + 2 | 1,219,441 | 0 |
| 3 outputs C_t(3) + 2, 4 outputs C_t(4) + 4 | 33,923 | 0 |
| strict increase of outputs of every source | 9,792,203 | 0 |
| occupancy 2a(t+1) ≤ t + τ(a(t))² | 9,999,999 | 0 |
| a(t+1) ≤ τ(a(t))·max_n C_t(n) (the step behind (10)) | 9,999,999 | 0 |
| unconditional prime crossing π(L) − π(b) ≤ #(primes visited) + P (ANS-019A (12)) | 9,999,995 | 0 |

`pred3` (t ≤ 10⁷): every composite fresh predecessor of 3 with supplier ≠ 3 has P⁻(x) > U_t + 2 — vacuous in the
real sequence: all 18,642 predecessors of 3 after t = 5 are primes (in reality U grows like N^{0.7}, far from the
W-regime U ≤ N^{1/3}).

`lemmas.py` at N = 10⁵ and N = 10⁶, exact integer/rational arithmetic, G = {Ω ≤ K}:

| Check (G = {Ω ≤ K}, K ∈ {1,2,3,4,6}; Q = 2^e, 0 ≤ e ≤ 20) | checks N = 10⁵ | checks N = 10⁶ | failures |
|---|---:|---:|---:|
| Lemma 1 (4): C_N(n) ≤ #{y : c_y > 0, F_N(y) > n}, all visited n ≥ 3 | 5,158 | 32,145 | 0 |
| Lemma 1 (2): exact set-arrival identity (B = {Ω≤1}, {Ω≤2}, 3ℕ, [1,1000]) | 4 | 4 | 0 |
| Lemma 2 (6): Σ_{y≤X, y∈G} F_N(y) ≤ X H_G for **every** X ≤ N (K ∈ {1,2,3,4,6,99}) | 600,000 | 6,000,000 | 0 |
| Lemma 3, group (i) ≤ b_G(X_x), per source x | 541,800 | 3,375,435 | 0 |
| Lemma 3, group (ii) ≤ X_x H_G/Q, per source x | 541,800 | 3,375,435 | 0 |
| Lemma 3, group (iii): every second successor ≤ Q, and total ≤ A_N(Q) | 105 + 105 | 105 + 105 | 0 |
| Lemma 3 (7) as stated | 541,800 | 3,375,435 | 0 |
| Corollary 4 (8), (9), (10) at the least K with ε_K·T ≤ 1/4 (K = 11 resp. 12; ε_K = max_X b_G(X)/X exact) | 3 | 3 | 0 |
| Lemma 6 injection Σ_{d|n, Ω(d)=j} m(d) ≤ m(n), all n ≤ 10⁵, all j | 99,999 | — | 0 |

Measured: N = 10⁵: U = 669, J = 669 (attained at 3), M = 9715, H = 1481.31; N = 10⁶: U = 3455, V = 2805, J = 3455
(at 3), M = 63231, H = 7630.17. At N = 10⁶ Corollary 4 is applicable from K = 12 (ε·T = 0.172) but then
Q = 7,324,961 > N, so (8)–(9) are numerically trivial there; the lemma itself (7) is the informative finite test.
These finite checks test only the unconditional statements; the W-regime is not reachable numerically.

## 7. Toy-world test: where does the argument use features specific to A384336?

The chain uses three A384336-specific inputs, and I checked whether the same reasoning would "prove" too much in the
parent A124056 (b(t+1) = #{j ≤ t : b(j) | b(t)}; 5 infinitely often is a Lean theorem there, 7 is open).

- Corollary 4 is generic: it holds for any sequence with b(t+1) ≤ F_t(b(t)) and strictly increasing outputs per
  source (the parent included, with X_x = F_N(x)).
- The crossing constant κ comes from the density δ of the complement of the multiples of the emitters. In
  A384336 under W the emitters are exactly 3, 4, δ = 1/2, κ → 1 and ζ(ρ) = 2, ρ = 1.72865, so 1 + ρ = 2.729 < 3.
  In the parent under "7 finite" a prime may be visited four times, the emitters include 3, 4, 5 (δ = 0.4,
  κ = 1.5, ζ(ρ') = 5/3, ρ' = 1.9774, 1 + ρ' = 2.977 < 3 — barely) and possibly a fourth emitter e coprime to 60
  (δ = 0.4(1 − 1/e): e = 7 gives 1 + ρ' = 3.153, e = 11 gives 3.086, e = 13 gives 3.068 > 3). So the closing
  inequality 1 + ρ < 3 is specific: it fails for the parent's four-emitter scenario, and the analogue of the
  rank-two count (V ≤ C√U and the μ ∈ {2, 6} tables) would also have to be redone with four compulsory streams.
  The argument therefore does not "prove" the open parent statement by the same lines; the places where it would
  stop are the exponent comparison and the semiprime tables. (Computed with mpmath, 30 digits.)

## 8. Final statement

**I found no error.** Every link — ANS-043A Lemmas 1–3, Corollary 4, Lemma 5, Lemma 6, Theorem 7; the cubic bound
ANS-033A Prop. 1/Thm 2 with ANS-029B (8), (9); the crossing estimate and transfer of ANS-019A §4 as re-derived in
ANS-036 — is correct under W, with the completions of §5. The Lean statements used say what the paper uses. Hence,
as a paper proof, W (5 occurs only finitely often) is refuted: **5 occurs infinitely often in A384336**, subject to
the usual caveat that this audit is by another instance of the same model family, and that the paper parts of (B)
and (C) are not formalized.
