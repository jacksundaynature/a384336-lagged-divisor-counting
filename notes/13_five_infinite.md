# 13. The value 5 occurs infinitely often in A384336

**Theorem.** In OEIS A384336 (a(1) = 1, a(2) = 2, a(t+1) = #{1 ≤ j ≤ t−1 : a(j) | a(t)}), the value 5 occurs
infinitely often.

Status (2026-12-06 JST): a complete paper proof, in one document. Each step is marked **[Lean: name]** (proved in
the Lean development `lean/Landing/`, 0-based: `A i = a(i+1)`, `C n v = #{j ≤ n : A j = v}`) or **[paper]** (proved
here in full). Its new ingredient is the return lemma of ANS-043A, refereed in ANS-042 and audited independently in
ANS-044 and ANS-045 (three independent checks, all by AI systems; no error found). Proof, refereeing and formalization are by AI systems; no human has checked them.

**Lean status (2026-12-06, 14:08 JST): complete.** The theorem is `FactorCounting.five_infinite :
{i : ℕ | A i = 5}.Infinite` (`lean/Landing/LFinal.lean`), for the official sequence `OMA.S_oeis_a384336.a`. It
depends only on the axioms propext, Classical.choice and Quot.sound. The steps marked [paper] below were proved
in Lean in explicit finite form, with the asymptotics isolated at the end; §9 maps each step to its Lean theorem.
The Lean route differs from the text in a few explicit choices, listed in §9 (for example s = 19/10 instead of an
arbitrary s ∈ (ρ, 2)).

The proof is by contradiction. **W_2** denotes the hypothesis "5 occurs only finitely often". Every statement marked
"under W_2" uses it; all others are unconditional.

---

## 0. Notation

Fix a horizon N (large). 1-based positions.

| Symbol | Meaning |
|---|---|
| C(n) = C_N(n) | #{1 ≤ j ≤ N : a(j) = n}; C_t is the same with t in place of N |
| F(y) = F_N(y) | Σ_{d|y} C(d), the **counter** of y |
| P(y) | F(y) − C(y) = Σ_{d|y, d<y} C(d) |
| U, V | C(3), C(4) |
| H | Σ_n C(n)/n |
| A(Q) = A_N(Q) | Σ_{n≤Q} C(n) = #{j ≤ N : a(j) ≤ Q} |
| J | max_n C(n) |
| M | max_{j≤N} a(j) (§5 also uses positions ≤ N+1; both are ≤ N) |
| T | max_{1≤n≤N} τ(n) |
| S | 3ℕ ∪ 4ℕ |
| Ω(n), τ(n) | Number of prime factors with multiplicity; number of divisors |
| m(n) | Ω(n)!/Π_p v_p(n)!, the number of prime words of n |
| L_N, h_N | L_N = log N/log log N; h_N = Σ_{n≤N} 1/n ≤ 1 + log N |
| π(y) | The prime-counting function |

"X ≤ Y·N^{o(1)}" means X ≤ Y·e^{f(N)}, with f an explicit function of N alone and f(N)/log N → 0. Every o(1) below is
of this kind, so every estimate holds at **every** sufficiently large horizon N.

---

## 1. Recurrence facts (unconditional)

**1.1** [Lean: `succ_Cs`] For t ≥ 2, a(t+1) = F_t(a(t)) − 1. The counted j ≤ t−1 are those with a(j) | a(t); adding
j = t gives F_t(a(t)).

**1.2** [paper, one line] For j ≥ 3, a(j) = F_{j−1}(a(j−1)) − 1 ≤ (j−1) − 1. So every value at a position ≤ N+1
is ≤ N (N ≥ 2), and every visited value n satisfies n ≤ M.

**1.3** [Lean: `A_eq_one_iff`, `A_eq_two_iff`, `C_one`, `C_two_val`] The sequence begins 1, 2, 1, 1, 2, 4, … . The
value 1 occurs exactly at positions 1, 3, 4, and 2 exactly at positions 2, 5. So C_t(1) = 3 for t ≥ 4 and
C_t(2) = 2 for t ≥ 5.

**1.4 Counter lemma** [paper; Lean partially: `rank_occ`, `rank_lt`, `rank_eq`] Fix y. At each position t with
a(t) | y, the counter F_t(y) exceeds F_{t−1}(y) by exactly 1: one count C(a(t)) grows by one, and a(t) is a single
divisor. Call such t an **event** of y. It is an **own event** if a(t) = y and a **proper-divisor event**
otherwise. Its **pre-value** is F_{t−1}(y). Consequences:

- (a) The pre-values of the events up to N are exactly 0, 1, …, F(y) − 1, each once.
- (b) For an own event at t ≥ 2, the output a(t+1) = F_t(y) − 1 equals its pre-value. So the outputs of y at its own
  events t ∈ [2, N] are **distinct** and lie in [1, F(y) − 1]. The own event at t = 1 occurs only for y = 1 and has
  pre-value 0.
- (c) There are C(y) own events and P(y) proper-divisor events. Every value v ∈ [1, F(y) − 1] is either an output of
  y (at an own event at time 2 ≤ t ≤ N, landing at position t+1 ≤ N+1) or the pre-value of one of the P(y)
  proper-divisor events.

**1.5 Emitters** [Lean: `three_emits`, `four_emits`, `sA_spec`, `sB_spec`, `C_three_sA`, `C_four_sB`] For t ≥ 5,
F_t(3) = C_t(1) + C_t(3) = 3 + C_t(3). So the k-th visit of 3 (k large) outputs k + 2. Likewise F_t(4) = 3 + 2 + C_t(4),
so the k-th visit of 4 outputs k + 4. Hence 3 occurs infinitely often and delivers every value x ≥ 3 exactly once,
at a position written sA(x). Likewise 4 delivers every x ≥ 5 once, at sB(x). In particular U = C_N(3) → ∞.

**1.6 Prime visits** [Lean: `prime_succ_C`] For a prime p ≥ 3 visited at a position t ≥ 6, F_t(p) = 3 + C_t(p). So
the k-th visit of p outputs k + 2. In particular **the first visit of a prime p ≥ 3 at a position ≥ 6 is
immediately followed by a 3**.

## 2. Consequences of W_2 for primes

**2.1** [Lean: `primes_le_two`] Under W_2 there is P such that every prime p ≥ P has C_t(p) ≤ 2 for all t. *Proof:*
by 1.6 the third visit of a prime outputs 5, and distinct primes give distinct positions (`ranked_successor`).

**2.2** [Lean: `no_third_delivery`] Under W_2, a prime p ≥ max(P, 5) is never the output of a source other than 3 and
4. *Proof:* 3 and 4 each deliver p once (1.5). A third delivery would give C(p) ≥ 3 eventually, contradicting 2.1.

**2.3 Corollary** [paper, from 2.2] Under W_2, every source y ∉ {3, 4} has at most c₁ := π(max(P, 5)) prime outputs
in total. Its outputs are distinct (1.4b), and all of them are primes below max(P, 5).

(Not needed below: the finiteness of each small prime ≥ 5 [Lean: `no_new_emitter`], the forbidden set and cutoff
[Lean: `cutoff`], and the visit tables of p² and pq. They enter only inside the Lean proofs of §6.)

## 3. Prime inversion and the envelopes

**3.1 Elementary prime bounds** [paper; standard]
- (i) π(y) ≥ y/(3 log y) for y ≥ 2. This is Chebyshev's bound: from 4^n/(2n+1) ≤ binom(2n, n) ≤ (2n)^{π(2n)}; small y
  are checked directly.
- (ii) Hence, if π(y) ≤ m with m ≥ 1, then y ≤ 6m log(6m). *Proof:* y/log y is increasing for y ≥ e. At
  y₀ = 6m log(6m), y₀/log y₀ = 6m log(6m)/(log 6m + log log 6m) ≥ 3m. So y > y₀ would give
  π(y) ≥ y/(3 log y) > m.
- (iii) π(x) ≤ 2x/log x for x ≥ 2; only π(x) = o(x) is used.

**3.2 Unconditional inversion** [paper] For every y and every N ≥ 3,
C(y) ≤ F(y) ≤ R_N·(U + 3 + P(y)), with R_N = 1 + 6 log(12N + 18).

*Proof.* Every prime v ∈ [1, F(y) − 1] is either an output of y or a proper-divisor pre-value (1.4c). Outputs of y
are distinct (1.4b), and each is a prime visited at a position ≤ N+1. Count the distinct primes visited at positions
≤ N+1: the prime 2, plus primes ≥ 3 whose first visit is at a position ≥ 6 (positions ≤ 5 carry only 1 and 2). By 1.6
each of the latter is followed by a 3 at a position ≤ N+2, and distinct first visits give distinct 3s. So there are
at most 1 + U_{N+2} ≤ U + 3 of them. Hence π(F(y) − 1) ≤ U + 3 + P(y) =: m ≤ 2N + 3, and 3.1(ii) gives
F(y) − 1 ≤ 6m log(6m) ≤ (R_N − 1)m. ∎

**3.3 Unconditional occupancy envelope** [paper] For every N ≥ 3 and X ≥ 1,
A_N(X) ≤ 4R_N(U + 3)·X^{z_N}, with z_N = 2 + ⌈log₂(6R_N)⌉ = O(log log N).

*Proof.* Put D = U + 3, and define w(1) = R and w(x) = R(1 + Σ_{d|x,d<x} w(d)), with R = R_N. Induction on x with
3.2 gives C(x) ≤ D·w(x). The base case is C(1) = 3 ≤ DR, and the step is C(x) ≤ RD + RΣ C(d) ≤ RD + RΣ Dw(d) = Dw(x).
Unfolding the recursion, w(x) = Σ_{k≥0} R^{k+1}·#{(f₁, …, f_k, e) : f_i ≥ 2, e ≥ 1, f₁⋯f_k·e = x}. All terms are
nonnegative, so for real z ≥ 2,
Σ_x w(x)x^{−z} = Σ_k R^{k+1}ζ(z)(ζ(z) − 1)^k = Rζ(z)/(1 − R(ζ(z) − 1)),
provided R(ζ(z) − 1) < 1. Now ζ(z) − 1 ≤ 2^{−z} + ∫_2^∞ t^{−z}dt ≤ 3·2^{−z} ≤ 1/(8R) at z = z_N. So the sum is
≤ 2Rζ(z) ≤ 4R. Finally Σ_{x≤X} w(x) ≤ X^z Σ_x w(x)x^{−z}. ∎

**3.4 Inversion outside S under W_2** [paper] Let Λ_k = sup{F_t(x) : t ≥ 1, x ∉ S, Ω(x) ≤ k}. Then Λ_k is finite
and log Λ_k ≤ c₂(k + 1)², with c₂ independent of N and k.

*Proof.* If x ∉ S, then 3 ∤ x and 4 ∤ x, so x ∉ {3, 4}; every divisor of x is also ∉ S and has smaller Ω. As in
3.2, but with 2.3 in place of "visited primes": π(F_t(x) − 1) ≤ c₁ + P_t(x). For Ω(x) = k ≥ 1,
P_t(x) ≤ (τ(x) − 1)Λ_{k−1} ≤ 2^kΛ_{k−1}. So with m = c₁ + 2^kΛ_{k−1}, 3.1(ii) gives
Λ_k ≤ 1 + 6m log(6m). Base case: Λ_0 = F(1) = 3. With λ_k = log Λ_k:
λ_k ≤ λ_{k−1} + k log 2 + log log(6m) + c ≤ λ_{k−1} + 3k + c′, using log log(6m) ≤ log(c″ + k + λ_{k−1}) and the
induction hypothesis λ_{k−1} ≤ c₂k². So λ_k ≤ c₂(k+1)² once c₂ ≥ max(3, c′, λ_0). ∎

**3.5 Low-rank non-S occurrences** [paper] Let Φ_K = {x ∉ S : Ω(x) ≤ K} and
G_K(N) = #{j ≤ N : a(j) ∈ Φ_K}. Under W_2,
G_K(N+1) ≤ 1 + 4R_{N+2}(U + 5)Λ_K^{z_{N+2}}.

*Proof.* For 2 ≤ j ≤ N+1 with a(j) ∈ Φ_K, the successor is a(j+1) = F_j(a(j)) − 1 ≤ Λ_K. The positions j+1 ≤ N+2
are distinct. Apply 3.3 at horizon N+2, where U_{N+2} ≤ U + 2. ∎

With K = K′_N := ⌈11 log log N⌉, log(Λ_K^{z_{N+2}}) = O((log log N)³) = o(log N). So **G_{K′_N}(N+1) ≤ (U + 1)N^{o(1)}**.

## 4. The crossing estimate and its envelope (under W_2)

**4.1 Rank tail** [paper; standard] For 1 ≤ X ≤ N and every K,
#{n ≤ X : Ω(n) > K} ≤ ε(N, K)·X, with ε(N, K) = (2/3)^K·Π_{p≤N}(1 − 3/(2p))^{−1} ≤ c₃(2/3)^K(1 + log N)^{e·3/2}.

*Proof.* Rankin's trick with z = 3/2: #{…} ≤ z^{−K}Σ_{n≤X} z^{Ω(n)} ≤ Xz^{−K}Σ_{n≤X} z^{Ω(n)}/n ≤ Xz^{−K}Π_{p≤N}(1 − z/p)^{−1}.
Since z/p ≤ 3/4, log Π ≤ zΣ_{p≤N} 1/p + c. For Σ_{p≤N} 1/p, take σ = 1 + 1/log N. Then p^{−1} ≤ e·p^{−σ} for
p ≤ N, Σ_p p^{−σ} ≤ log ζ(σ) (Euler product), and ζ(σ) ≤ σ/(σ − 1) ≤ 1 + 2 log N; so Σ_{p≤N} 1/p ≤ e·log(1 + 2 log N).
For X < 2 the left side is 0. ∎

**4.2 Crossing estimate** [paper; ANS-019A §4.1, refereed in ANS-024, ANS-036 §1, ANS-042 §7] Fix δ ∈ (0, 1/2) and
put κ = (1 − δ)/δ. Under W_2, for all large N and **every** n ≥ 1:
C(n) ≤ κP(n) + B_N, with B_N = (G_{K′_N}(N+1) + 3)/δ ≤ (U + 1)N^{o(1)}.

*Proof.* Let ε_N = ε(N, K′_N). By 4.1, ε_N ≤ c₃(1 + log N)^{4.08}(2/3)^{11 log log N} → 0, so ε_N ≤ 1/2 − δ for
large N. In [1, y] (y ≤ N) the non-S integers number ≥ y/2 − 2, so #([1, y] ∩ Φ_{K′_N}) ≥ (1/2 − ε_N)y − 2. Take
y = F(n) − 1 ≤ N. By 1.4(b, c), the outputs of n at own events with t ∈ [2, N] are distinct elements of [1, y]:
- those outside Φ number ≤ y − ((1/2 − ε_N)y − 2) = (1/2 + ε_N)y + 2;
- those inside Φ are occurrences of Φ-values at distinct positions ≤ N+1, so they number ≤ G_{K′_N}(N+1).

Together with the possible own event at t = 1: C(n) ≤ 1 + (1/2 + ε_N)(C(n) + P(n)) + 2 + G. So δC(n) ≤ (1 − δ)P(n) + G + 3.
The case n unvisited is trivial; the cases n = 1, 2, 3, 4 need nothing special. ∎

**4.3 Envelope** [paper] Define W(1) = 1 and W(n) = 1 + κΣ_{d|n,d<n} W(d). Under the hypotheses of 4.2:
- (a) C(n) ≤ B_N·W(n) for all n (induction on n).
- (b) W(n) ≤ q^{Ω(n)}m(n), with q = 1 + κ. Induction: Σ_{d|n, Ω(d)=j} m(d) ≤ m(n) for j ≤ Ω(n), because appending the
  primes of n/d in increasing order to a prime word of d injects the words of the divisors of rank j into the words
  of n. Then W(n) ≤ 1 + κm(n)Σ_{j<r} q^j = 1 + m(n)(q^r − 1) ≤ m(n)q^r, with r = Ω(n).
- (c) Σ_n W(n)n^{−s} = ζ(s)/(1 − κ(ζ(s) − 1)) =: Z_{s,κ} whenever κ(ζ(s) − 1) < 1. The proof is the same chain
  expansion as in 3.3.
- (d) F(y) = Σ_{d|y} C(d) ≤ B_N(Ω(y) + 1)q^{Ω(y)}Ω(y)!, by (a), (b) and m(d) ≤ m(y) ≤ Ω(y)!.

**Choice of constants.** ζ(2) < 1 + Σ_{n≥2} 1/(n(n−1)) = 2, and ζ decreases, so ρ (ζ(ρ) = 2) is < 2. Fix s with
ρ < s < 2, for example s = 1.9 (ζ(1.9) < 1.75). Then fix δ < 1/2 so close to 1/2 that κ(ζ(s) − 1) < 1. From here on
s, δ, κ, q, Z := Z_{s,κ} are absolute constants.

## 5. Harmonic masses

**5.1 Transfer** [paper; ANS-019A Lemmas 1–2, refereed in ANS-024; simplified here] Under W_2,
H ≤ (U + 1)^s N^{o(1)}.

*Proof.* Let K″ = ⌈A log log N⌉, with A fixed so that ε″ := ε(N, K″) ≤ 1/(4h_N) for large N (by 4.1, A = 13 works).
Put r(x) = #{2 ≤ t ≤ N : a(t) = x, Ω(a(t+1)) ≤ K″}.

*Extraction.* For visited x, put y = F(x) − 1 ≤ N. At least (1 − ε″)y values v ∈ [1, y] have Ω(v) ≤ K″. By 1.4(c)
each is an output counted by r(x) or a proper-divisor pre-value. So (1 − ε″)(C(x) + P(x) − 1) ≤ r(x) + P(x), i.e.
(1 − ε″)C(x) ≤ ε″P(x) + r(x) + 1. Divide by x and sum over visited x ≤ N. Since
Σ_{x≤N} P(x)/x = Σ_d (C(d)/d)Σ_{k≥2, dk≤N} 1/k ≤ h_N·H, this gives (1 − ε″ − ε″h_N)H ≤ R_w + h_N, where
R_w = Σ_x r(x)/x. The coefficient is ≥ 1/2, so **H ≤ 2R_w + 2h_N**.

*Return.* An event counted by r(x) is t ↦ y_t = a(t+1) with Ω(y_t) ≤ K″. By 1.1, a(t+2) = F_{t+1}(y_t) − 1 ≤ Q, where
Q := B_{N+1}(K″ + 1)q^{K″}K″! = (U + 1)N^{o(1)} by 4.3(d) at horizon N+1. The positions t+2 ≤ N+2 are distinct, so
Σ_x r(x) ≤ A_{N+2}(Q). Hence
R_w ≤ Σ_{x≤Q} C(x)/x + (1/Q)Σ_{x>Q} r(x) ≤ 2Σ_{x≤Q} C_{N+2}(x)/x ≤ 2Q^{s−1}Σ_x C_{N+2}(x)x^{−s} ≤ 2Q^{s−1}B_{N+2}Z,
by 4.3(a, c). With B_{N+2}, Q ≤ (U + 1)N^{o(1)} (U_{N+2} ≤ U + 2) this is ≤ (U + 1)^s N^{o(1)}. ∎

**5.2 Low-rank mass** [paper; ANS-043A Lemma 6, refereed in ANS-042] Let G_N = {n : Ω(n) ≤ K_N}, with
K_N = ⌈10L_N⌉. Under W_2,
H_{G_N} := Σ_{n∈G_N} C(n)/n ≤ (U + 1)N^{o(1)}.

*Proof.* By 4.3(a, b), H_{G_N} ≤ B_N Σ_{r≤K_N} q^r Σ_{n≤N, Ω(n)=r} m(n)/n. The inner sum is ≤ (Σ_{p≤N} 1/p)^r = S_N^r
(multinomial expansion), and S_N = O(log log N) by 4.1. So H_{G_N} ≤ B_N(K_N + 1)(qS_N)^{K_N}, and
log[(K_N + 1)(qS_N)^{K_N}] = O(L_N log log log N) = o(log N). ∎

**5.3 Divisor bound** [paper; standard; ANS-043A (12)] log T ≤ (2 log 2 + o(1))L_N; in particular T = N^{o(1)}.
*Proof.* Let n ≤ N. The primes p ≤ √(log N) number ≤ √(log N), and each contributes log(v_p + 1) = O(log log N). The
other primes have Σv_p ≤ 2L_N, and log(v + 1) ≤ v log 2. ∎

## 6. The return lemma (unconditional) [ANS-043A Lemmas 2–3, Corollary 4, Lemma 5; refereed in ANS-042]

**6.1 Divisor-closed averaging** [Lean: `Return.avg`, `Return.HX_le`]. Let G be divisor-closed and H_G = Σ_{d∈G} C(d)/d. Then for X ≥ 1,
Σ_{y≤X, y∈G} F(y) ≤ X·H_G.
*Proof.* The left side is Σ_{d∈G} C(d)·#{y ≤ X : y ∈ G, d | y} ≤ Σ_{d∈G} C(d)⌊X/d⌋. ∎

**6.2 Finite return inequality** [Lean: `Return.return_ineq`; counter facts `F_lt`, `out_lt`, `succ_F`]. Let b_G(X) = #{1 ≤ n ≤ X : n ∉ G}. For every visited x and every integer Q ≥ 1,
with X_x = F(x) − 1:
C(x) ≤ 3 + b_G(X_x) + X_xH_G/Q + A(Q).

*Proof.* Consider the positions t ∈ [2, N−2] with a(t) = x. At most three visits are lost (t = 1, N−1, N). Their
successors y_t = a(t+1) are distinct and lie in [1, X_x] (1.4b). Split them into three groups:
- y_t ∉ G: at most b_G(X_x) of them.
- y_t ∈ G with F(y_t) > Q: each contributes more than Q to the sum in 6.1, so there are fewer than X_xH_G/Q.
- y_t ∈ G with F(y_t) ≤ Q: then a(t+2) = F_{t+1}(y_t) − 1 ≤ F(y_t) − 1 < Q. This uses t+1 ≤ N. The positions
  t+2 ≤ N are distinct, so there are at most A(Q) of these. ∎

**6.3 Maximal-counter bound** [Lean: `Return.max_counter`, `Return.max_le_TJ`, `Return.max_bound`, `Return.tau_of_max`]. Suppose 1 ∈ G, G is divisor-closed, and b_G(X) ≤ X/(4T) for 1 ≤ X ≤ N. Then
J ≤ 2A(⌈4TH_G⌉) + 6 and **M ≤ 16T²H_GH**.

*Proof.* Choose x* with C(x*) = J. It is a value at a position ≤ N, so x* ≤ N and τ(x*) ≤ T (1.2). Then
X_{x*} < F(x*) ≤ τ(x*)J ≤ TJ, and X_{x*} ≤ N − 1. With Q = ⌈4TH_G⌉:
b_G(X_{x*}) ≤ J/4 and X_{x*}H_G/Q ≤ J/4. So 6.2 gives J ≤ 3 + J/2 + A(Q).

Next, every a(j) with 3 ≤ j ≤ N+1 equals F_{j−1}(a(j−1)) − 1 ≤ τ(a(j−1))J − 1 ≤ TJ, since a(j−1) ≤ N and its
counters at time j−1 are ≤ J. So M ≤ TJ. Also A(Q) ≤ QH and Q ≤ 4TH_G + 1. Hence
M ≤ T(2QH + 6) ≤ 8T²H_GH + 2TH + 6T ≤ 16T²H_GH, using H, H_G ≥ C(1) = 3. ∎

**6.4 The cutoff fits** [paper]. With G_N = {Ω ≤ ⌈10L_N⌉} (divisor-closed, contains 1), 4.1 gives
b_{G_N}(X) ≤ ε(N, K_N)X for X ≤ N. By 5.3,
log(T·ε(N, K_N)) ≤ (2 log 2 − 10 log(3/2) + o(1))L_N → −∞.
So the hypothesis of 6.3 holds for all large N. ∎

## 7. The polynomial bound for the maximum (under W_2) [paper]

**7.1** For every large N, M ≤ 16T²H_{G_N}H ≤ (U + 1)^{1+s}N^{o(1)}. (6.3, 6.4, 5.1, 5.2, 5.3.)

**7.2** log N ≤ (1 + 2s + o(1))log(U + 1). *Proof.* Every visited value is ≤ M (1.2), so N = Σ_n C(n) ≤ M·H. By 7.1
and 5.1, N ≤ (U + 1)^{1+2s}N^{o(1)}. ∎ (This replaces the lower bound H ≥ N^{1/2−o(1)}; that bound is in Lean as
`harm2_a384336`, but it is not needed.)

**7.3 Consequence.** N^{o(1)} = U^{o(1)}, so **M ≤ U^{1+s+o(1)}**. Here 1 + s < 3.

## 8. The count of 3s and the contradiction (under W_2)

Call x **of rank ≥ 3** if x ≥ 2, x is not prime, and x is not a product of two primes. For an occurrence of 3 at
position j, its **predecessor** is a(j−1) and its **clock** is the number of 3s at positions ≤ j−2.

**8.1** [Lean: `three_late`, `pred_three`, `pred_three_ge_two`, `pred_three_fresh`] If a(j) = 3, then j ≥ 6, and the
predecessor x = a(j−1) ≥ 2 has F_{j−1}(x) = 4 = C(1) + 1. So x is fresh (first visit), and no proper divisor > 1
of x has occurred before j−1.

**8.2** [Lean: `pred_three_pf`] If x is not prime, every prime factor r of x is ≥ u + 3, where u is the clock. If
r = 2, then 2 occurred at position 2. If 3 ≤ r ≤ u + 2, then 3 has delivered r before j−1 (1.5). Either way this
contradicts 8.1.

**8.3** [Lean: `cube_lb`, `clock_inj`] A number of rank ≥ 3 whose prime factors are all ≥ B is ≥ B³. Distinct
occurrences of 3 whose predecessors are ≠ 3 have distinct clocks.

**8.4 Cubic count** [Lean: `cubic_bound_max`] Let E = E_N be the number of occurrences of 3 at positions ≤ N whose predecessor is not of rank ≥ 3. The
other U − E occurrences have distinct clocks in [0, U), so one of them has clock u ≥ U − E − 1. Its predecessor is
x ≥ (u + 3)³ (8.2, 8.3) and x ≤ M. Hence **(U − E + 2)³ ≤ M**.

**8.5 Exceptional occurrences** [Lean: `Ecount_bound_max`] Under W_2 there
is K such that for all N ≥ 16:
E ≤ π(U + V + 4) + K + n_M, with n_M = #{non-closed rough semiprimes rs ≤ M} ≤ max(V₀, 4√((⌊√M⌋ + 1)/2) + 4).

The cases are as follows.
- **Prime predecessor p (large).** Its visit is a first visit (8.1). By 2.2 it was delivered by 3 or 4, so
  p ≤ U + 2 or p ≤ V + 4.
- **Predecessor rs (primes r ≤ s, large clock).** By 8.2, r ≥ u + 3. The first visit of rs was delivered neither by
  3 (that would need rs = u + 2) nor by 4 (that would need rs = V′ + 4 with V′ ≤ 4√((u+2)/2) + 4 < (u + 3)² − 4;
  [Lean: `V_le_sqrt_U`]). Since 3 and 4 deliver rs later, rs is **not closed**: its count is not eventually 2.
- **Counting the non-closed rough semiprimes** [Lean: `sq_second_visit`, `pq_second_visit`, `nonclosed_count`,
  `nonclosed_count_sqrt`]. Their second visits output 4 while r is still unseen, hence before 3 delivers r ≤ √M.
  These are distinct occurrences of 4 before sA(⌊√M⌋) + 1, and there V ≤ 4√((⌊√M⌋ + 1)/2) + 4.
- **Remaining cases** (small clock or small predecessor): at most K.

**8.6** [Lean: `lemma3`] For every k, eventually k(V + 4) ≤ U.

**8.7 Contradiction.** For large N, 8.4–8.6 and 3.1(iii) give
U ≤ M^{1/3} + π(2U) + K + n_M ≤ M^{1/3} + 4U/log U + O(M^{1/4}) + O(1).
By 7.3, M^{1/3} ≤ U^{(1+s)/3+o(1)} and M^{1/4} ≤ U^{(1+s)/4+o(1)}, with (1 + s)/3 < 1. So the right side is o(U).
But U → ∞ (1.5), a contradiction. Hence W_2 is false: **5 occurs infinitely often.** ∎

**8.7′ The Lean form** [Lean: `five_of_max_bound`, `pi_half`, `w_small`]. Lean uses a hypothesis with a constant in
place of 7.3: "for all large N, 64·a(j) ≤ U_N³ for j ≤ N" (7.3 implies it, since 1 + s < 3). It needs no
π(x) = o(x). With Y = ⌊U³/64⌋, 8.4 gives 4(U − E + 2) ≤ U, i.e. 4E ≥ 3U + 8. On the other side:
- π(n) ≤ n/2 + 2 (Mathlib `primeCounting_add_le` with modulus 2);
- 8(V + 4) ≤ U (8.6 with k = 8);
- the non-closed count is ≤ U/8 + V₀ + 7 once U ≥ 16384, from 2⌊v/4⌋² ≤ ⌊√Y⌋ + 1.
Together these give 4E ≤ 2.75U + O(1), a contradiction for large U.

---

## Remarks from the third audit (ANS-044)

ANS-044 re-derived every link and found no error. Four of its completions sharpen steps of this note.
1. **2.2.** "Never output by a non-emitter" uses that 3 and 4 both deliver every large prime eventually
   (1.5: U, V → ∞). This is how `no_third_delivery` is proved.
2. **2.3.** Only the large-prime fact is needed: a source outputs each value at most once, so small primes
   contribute ≤ π(P₀) per source. The finiteness of small primes ≥ 5 is not used.
3. **8.5, squares.** For x = r² with r > u + 2, the j-th visit outputs 2 + j + C(r). The visit after the first
   is not by 3 or 4, so x has at least three visits. The second output is then 4 (with C(r) = 0), 5, or 6. In the
   last case the third visit outputs exactly 7. Both 5 and 7 are eventually forbidden (`fin7`, `cutoff`). So the
   second visit outputs 4 before r appears. In Lean this case is `sq_second_visit`.
4. **8.4.** Only Ω ≥ 3 is used, through x ≥ (u + 3)³. Predecessors with Ω ≥ 4 need not be excluded.

## Which earlier results the chain uses

**Used:**
- recurrence facts (Lean);
- the W_2 prime facts 2.1, 2.2 (Lean);
- the predecessor/clock lemmas and the non-closed count (Lean);
- V ≤ C√U and V + 4 ≤ U (Lean);
- prime inversion, the envelopes, the crossing estimate and the transfer (paper: ANS-019A §§2–4, refereed);
- the return lemma (paper: ANS-043A, refereed in ANS-042);
- standard analytic facts: Chebyshev, Rankin, Euler product, the divisor bound.

**Not used:**
- the occupancy bound 2a(t+1) ≤ t + τ(a(t))² (`occupancy_a384336`);
- H ≥ N^{1/2−o(1)} (`harm2_a384336`);
- the cubic theorem in its asymptotic form M ≥ U^{3−o(1)} (only the finite count 8.4 is used);
- Ω ≤ 3 for predecessors and ANS-035A;
- V ∼ √U (only V ≤ C√U);
- M ≤ TH²;
- the finiteness of small primes ≥ 5 (except inside Lean proofs);
- ANS-039 (it would improve 1 + s to 1 + (ρ + γ)/2 + ε; not needed).

## Steps where I added or changed an argument while re-verifying

1. **3.2/3.4.** The explicit inversion y ≤ 6m log(6m) from π(y) ≥ y/(3 log y) replaces "C ≪ (P+1)log(P+2)", and the
   recursion λ_k ≤ λ_{k−1} + 3k + c′ is written out.
2. **2.3.** Only 2.2 is needed for the per-source prime-output bound: outputs are distinct, so the small primes
   contribute ≤ π(P) per source. ANS-036 also listed the finiteness of small primes (`no_new_emitter`); it is not
   needed.
3. **4.2.** The crossing estimate is proved in counting form for every n ≥ 1 at once. No enlargement of B_N for
   n = 1, …, 4 is needed (cf. ANS-043A line 357).
4. **5.1.** The weighted extraction is redone with constant 2 instead of 4/3. The partial summation of ANS-019A
   Lemma 2 is replaced by Σ_{x≤Q} C(x)/x ≤ Q^{s−1}Σ C(x)x^{−s} together with the Dirichlet envelope 4.3(c). This
   removes the separate occupancy statement (11) of ANS-019A.
5. **7.2.** log N = O(log U) is obtained from N ≤ MH and 7.1, not from `harm2_a384336`.
6. **8.4/8.5.** The final count uses M directly: x ≤ M instead of 2x ≤ N + T², and r ≤ √M instead of r ≤ √N. With
   M ≤ U^{1+s+o(1)}, the M^{1/3} and M^{1/4} terms are o(U). No asymptotic cubic theorem is needed.
7. **3.3/4.3(c).** The Dirichlet-series identities are justified by the nonnegative chain expansion, so no
   convergence or analytic-continuation argument is needed.

---


## 9. The Lean proof: map and choices

**Choices.** The Lean proof follows §§3–8 with these explicit choices.
- **Constants.** s = 19/10 and κ = 9/8 (δ = 8/17). The bound Σ_{n≥2} n^{−s} ≤ 2^{−s}(1 + 2/(s − 1)) and
  2^{19/10} > 29/8 give κζ₁ < 1. The final exponent is 1 + s = 2.9 < 3.
- **Majorant.** The word bound W ≤ q^Ω m of 4.3(b) is replaced by the majorant Y(1) = 1,
  Y(n) = (17/4)Σ_{p | n} Y(n/p). Then C ≤ B·Y, and Σ_{Ω(n)=r, n ≤ X} Y(n)/n ≤ ((17/4)S_X)^r.
- **Dirichlet bounds.** The bounds of 3.3 and 4.3(c) are proved by induction on X, with no series.
- **Σ1/p and the divisor bound.** Σ_{p≤N} 1/p ≤ 9/2 + 4 log(log₂ N + 1) comes from dyadic primorial blocks. The
  divisor bound is τ(n) ≤ (log₂ n + 1)^y·2^{log_{y+1} n} with y = ⌊√(log₂ N)⌋ + 1.
- **Rank cutoffs.** They are explicit functions of N, and each of the three rank tails holds at **every** N with
  concrete constants (`eps_Kc`, `eps_K5`, `eps_Kx`):
  - K5 = 2⌊log_{y+1} N⌋ + 3y(ℓ₂ + 1) + 36(ℓ₂ + 1) + 50,
  - Kc = 36(ℓ₂ + 1) + 64,
  - Kx = 40(ℓ₂ + 1) + 80,
  where ℓ₂ = ⌊log₂(⌊log₂ N⌋ + 1)⌋.
- **Asymptotics.** "N^{o(1)}" is the predicate `Small` (≤ N^δ eventually, for every δ > 0).
- **Bootstrap.** The bootstrap 7.2 is N + 1 ≤ M·H (`boot`); `harm2_a384336` is not used.

**Map.**

| Note | Lean (namespace `FactorCounting`) | Module |
|---|---|---|
| 1.4 counter, events, distinct outputs | `Return.F_lt`, `Return.out_lt`, `Cross.first_time`, `Cross.event_count` | LReturn, LCross |
| 2.2, 2.3 prime outputs | `Cross.prime_outputs_W2` (and `prime_outputs_uncond`) | LCross |
| 3.1 Chebyshev inversion | `Num.le_of_primeCounting_le` | LNumA |
| 3.2, 3.3 unconditional inversion and envelope | `Cross.inv_uncond`, `Cross.AN_le_uncond` | LCross2, LCross3 |
| 3.4 Λ_k | `Cross.F_le_Lam`, `Final.Lam_le` | LCross2, LAsym |
| 3.5, 4.2 crossing estimate | `Cross.Gcount_le`, `Cross.crossing` | LCross3 |
| 4.1 rank tail, Σ1/p | `Num.rankin_tail`, `Num.sum_inv_primes_le`, `Final.tail_eps` | LNumB, LTails |
| 4.3 envelope, Dirichlet bound, successor bound | `Final.env`, `Final.dir19`, `Final.F_lowrank`; `Num.dirichlet_induction`, `Num.zeta_tail`, `Num.le_majorant` | LTransfer, LNumC, LNumD |
| 5.1 transfer | `Final.extraction`, `Final.transfer` | LTransfer2 |
| 5.2 low-rank mass | `Final.HG_le`; `Num.sum_Omega_le_le` | LTransfer2, LNumD |
| 5.3 divisor bound | `Num.card_divisors_le_split`, `Final.tau_le_Tb` | LNumA, LParams |
| 6.1–6.3 return lemma | `Return.avg`, `Return.return_ineq`, `Return.max_counter`, `Return.max_bound` | LReturn |
| 6.4 cutoff | `Final.eps_K5` | LTails |
| 7.1–7.3 polynomial bound | `Final.bounds_at`, `Final.boot`, `Final.abstract_end`, `Final.glue`, `Final.Tb_small`, `Final.lowrank_small`, `Final.Lam_small`, `Final.Kx_small`, `Final.RN_small`, `Final.log_small` | LFinal, LEnd, LGlue, LAsym |
| 8.1–8.7′ the ending | `Adjoin.cubic_bound_max`, `Adjoin.Ecount_bound_max`, `Adjoin.five_of_max_bound` | LCubic, LFive |
| Theorem | `five_infinite`, via `Final.hM_of_h5` | LFinal |
