# Referee report on ANS-039 (chronological extraction at the V-scale: H ≤ U^{(ρ+γ)/2+o(1)})

Referee: Claude (Anthropic), an AI system; the report refereed here was written by OpenAI Codex, also an AI system. No human has checked this review. Date: 2026-12-06. W_2 = "5 occurs finitely often". Notation of ANS-039: U = C_N(3),
V = C_N(4), H = Σ C_N(n)/n, D_s = Σ C_N(n)n^{−s}, ζ(ρ) = 2, ζ(γ) = 3. Program: `programs/check_ans040.py`.

## Verdict

| Item | Verdict |
|---|---|
| Lemma 1: sources y with 3 ∤ y, Ω(y) ≤ K = O(log log N) have successors ≤ (V+1)N^{o(1)} ≤ U^{1/2+o(1)} | **CORRECT** (uses only V ≤ C√U, Lean `V_le_sqrt_U`) |
| (3), (4): the level set G_N = {3 ∤ m, Ω(m) ≤ K_N} has density ≥ 2/3 − o(1) uniformly on [1, N+2] | **CORRECT** |
| Lemma 2, (5) (pointwise crossing through G_N) | **CORRECT** (pure counting, unconditional) |
| (6), (7): extracted events inject into visits of values ≤ Q = U^{1/2+o(1)}, R ≤ U^{s/2+o(1)}(D_s+1) | **CORRECT** |
| (8)–(10), ζ(γ) = 3 | **CORRECT**: the kernel is the plain divisor kernel Σ_{m≥2} m^{−s} = ζ(s) − 1, with coefficient 1 − d = 1/3 + o(1); positivity 1 − ζ(s)/3 > 0 iff s > γ |
| Theorem 3: D_s ≤ U^{1+(ρ−s)/2+o(1)} (γ < s < ρ); H ≤ U^{(ρ+γ)/2+o(1)}; N, M ≤ U^{ρ+γ+o(1)} | **CORRECT** |
| Window 1/(ρ+γ) = 0.3178 ≤ θ ≤ 1/3 | **CORRECT** (with the refereed cubic bound) |
| Numerics: γ = 1.4178459357873573, (ρ+γ)/2 = 1.5732465873927705, 1/(ρ+γ) = 0.3178141328935691, (14) 1.1393236194990918 | **CORRECT** (mpmath, 30 digits) |
| §5: J(t) = ζ(t)(1 − 3^{−t}), β = 1.5456666471659407 (the abscissa on the 3-free lattice, hence on 4ℕ \ 3ℕ); (16)–(21); η* = 0.0020325733303836 | **CORRECT**; J(31/20) = 1.99056 < 2 (also by the author's rational certificate) |
| (22), (23): the 1.45-moment concentrates on R_U ∩ 12ℕ | **CORRECT** given ANS-037 (9), (10) (refereed in ANS-038) |

No WRONG, no GAP.

## 1. The extraction (§3)

- **Which events are extracted.** r_N(x) counts the source positions t (after the initial segment, t ≤ N − 1) with
  a(t) = x and a(t+1) ∈ G_N = {m : 3 ∤ m, Ω(m) ≤ K_N}. These are completed events: a(t+2) exists by N + 1.
- **Lemma 1.** For y ∉ {3, 4}, the non-emitter inversion (ANS-036 §1 (14); its W_2 inputs, closed large primes and
  finite small primes, are in Lean) gives C_N(y) ≤ R_N(1 + Σ_{d|y,d<y} C_N(d)) with R_N = O(log N). The set
  {y : 3 ∤ y} is divisor-closed; its only unfrozen values with an emitter formula are 1, 2 (frozen) and 4 (count V).
  Expanding the recursion: C_N(y) ≤ O(V + 1)(1 + R_N)^{Ω(y)}Ω(y)!, and F_N(y) ≤ 2^{Ω(y)}·max, which is
  (V + 1)exp(O((log log N)²)) = (V + 1)N^{o(1)} for Ω(y) ≤ K_N. With V ≤ C√U (now Lean) and N^{o(1)} = U^{o(1)}: U^{1/2+o(1)}.
  **CORRECT.** Only the upper bound on V is used.
- **The injection.** If a(t+1) ∈ G_N then a(t+1) is a 3-free low-rank source, so a(t+2) ≤ Q = U^{1/2+o(1)};
  t ↦ t + 2 is injective; so R ≤ A_{N+1}(Q) ≤ Q^s D_s(N+1) ≤ U^{s/2+o(1)}(D_s + 1). **CORRECT.**
- **(5).** The outputs of x are distinct integers ≤ L_N(x) = b_x + P_N(x) + C_N(x); those outside G_N number at most
  (1 − d_N)L_N(x) + O(1); those in G_N are counted by r_N(x). So d_N C ≤ (1 − d_N)P + r + O(1). **CORRECT**, and in fact
  unconditional.
- **(8)–(10).** Σ_x P_N(x)x^{−s} = (ζ(s) − 1)D_s; so [1 − (1 − d_N)ζ(s)]D_s ≤ R_s + O_s(1). With d_N → 2/3 the
  coefficient tends to 1 − ζ(s)/3, positive exactly for s > γ, ζ(γ) = 3. **CORRECT.** (This is where 3 enters: the
  extracted levels have density 2/3, so the uncontrolled ones 1/3.)

## 2. Theorem 3 (§4)

- Hölder with exponents t/s and t/(t − s): R_s = Σ (r x^{−t})^{s/t} r^{1−s/t} ≤ D_t^{s/t}R^{1−s/t}, with r ≤ C and
  D_t ≤ U^{1+o(1)} for fixed t > ρ (crossing consequence). With X = D_s + 1:
  X ≪ 1 + U^{s/t+(s/2)(1−s/t)+o(1)}X^{1−s/t}, hence X ≤ U^{(t/s)[s/t+(s/2)(1−s/t)]+o(1)} = U^{1+(t−s)/2+o(1)}.
  The direction is right (an upper bound on R_s by the unknown X to a power < 1), so the inequality closes.
  **CORRECT.** t ↓ ρ gives (11).
- H ≪ (D_s + 1)U^{s−1+o(1)} (ANS-037 (3), refereed in ANS-038; extraction with successor bound Q ≤ U^{1+o(1)}):
  H ≤ U^{1+(ρ−s)/2+s−1} = U^{(ρ+s)/2}; s ↓ γ. The "geometric mean" is this sum of exponents, legitimately.
  N ≤ 4𝔥_M H² (Lean) and M ≤ (N + T²)/2 (Lean). **CORRECT.**
- Quantifiers: every step is "for every fixed s, t and every large horizon", with o(1) functions of the horizon only;
  the conversions N^{o(1)} = U^{o(1)} use the polynomial relation N ≤ U^{O(1)}, which holds a priori (ρ-transfer)
  and is not circular. **CORRECT.**

## 3. §5

J(t) = Σ_{3∤n} n^{−t}; restricting the crossing estimate to the divisor-closed 3-free set gives (16) for t > β,
J(β) = 2; restricting (5) to 3-free sources gives the coefficient 1 − (1 − d)J(s), positive for J(s) < 3
(J(1.45) = 2.256). The ratio (19) has exponent (s/(2t))(t + s − 3), negative for β < t < 3 − s = 1.55; β = 1.54567 < 1.55
(numerically, and by the author's rational certificate J(31/20) ≤ 65701422/33000000 < 2; mpmath: 1.99056). (21) and
η* = 0.0020326 follow. (22): δ = 1/(120 log 10), and n ≥ 2^{v₂(n)}5^{k(n)} > U^{δ(log 2 + log 5)} = U^{1/120} on R_U;
R_U ⊂ 4ℕ for large U. (23). **CORRECT.**

## 4. Attempts to break it

- **Real sequence (N = 10⁶, no W_2).** U = 3455, V = 2805, H = 7630: H ≤ U^{1.573} (= 3.7·10⁵) and N ≤ U^{3.146}
  hold with huge slack; uninformative. The unconditional analogue of Lemma 1: the largest successor of a 3-free
  source with Ω ≤ 2, 3, 4, 6 is 2.18V, 3.90V, 6.22V, 11.45V (for 3-divisible sources 2.26U, …, 13.0U): successors of
  3-free low-rank sources do scale with V. In the real sequence V ≈ 0.8U, so the √U scale separation that the proof
  exploits is not visible there.
- **Relaxations.** ANS-023A Proposition 2: V ≍ U, violating V ≤ C√U (and the words are not W_2 configurations).
  ANS-025A §6: N = U^{5/2+o(1)} < 2U³, violating the cubic bound. ANS-037 §5: the author shows it fails the pointwise
  extraction (5)–(7); the ANS-039 §7.2 relaxation satisfies the aggregate inequalities but not the pointwise one
  (I did not re-check these two constructions). Each relaxation violates a hypothesis used here.

## 5. Input chain and status

| Input | Status |
|---|---|
| Recurrence facts; large primes closed; small primes ≥ 5 finite | Lean |
| Non-emitter inversion; crossing estimate C ≤ B + κΣC(d), B ≤ U^{1+o(1)}; D_t ≤ U^{1+o(1)} (t > ρ) | refereed paper (ANS-036 §1) |
| V ≤ C√U | Lean (`Adjoin.V_le_sqrt_U`) |
| Uniform rank tail (3) | refereed paper (ANS-019A Lemma 1, ANS-024) |
| Extraction H ≪ (D_s + 1)U^{s−1+o(1)} | refereed paper (ANS-037 (3), ANS-038; ANS-019A (17)) |
| N ≤ 4𝔥_M H², occupancy | Lean |
| Cubic bound N ≥ (2 − o(1))U³ | refereed paper (ANS-033A, ANS-034, ANS-036); inputs partly Lean (`notes/12_adjoin.md` §9) |
| ANS-037 complement estimate (9) | refereed paper (ANS-038) |
| Lemmas 1–2, Theorems 3–4 of ANS-039 | refereed paper (this report) |

**Window under W_2:** N^{1/(ρ+γ)−o(1)} ≤ U_N ≤ (N/2)^{1/3}(1 + o(1)), 1/(ρ+γ) = 0.3178 < 1/3. Still open.

## Not refereed

ANS-039 §6 (exact two-type kernels), §7 (relaxations), §8, §9.
