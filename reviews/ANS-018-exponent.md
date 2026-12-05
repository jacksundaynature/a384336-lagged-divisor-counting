> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2–§5 and §6 Proposition 4 were checked by Claude (`ANS-020-claude-referee-of-ANS-017-018.md`): correct (Proposition 4(2) conditional on the unrefereed ANS-010 §3). Lemma 1 is machine-checked in Lean for the parent sequence (`harmonic_pairs`, `lean/Landing/PHarm.lean`). **§6 beyond Proposition 4, §7 and §8 have not been refereed.** Line references to the request
> and to earlier reports refer to their first versions. References to the request are replaced by short
> descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-018 — Recovering exponent losses in saturated counter-worlds**

**Status: partial positive result.** I obtain stronger conditional power bounds, but do **not** exclude \(W_2\), prove recurrence of \(5\) in A384336, or exclude the parent’s saturated \(W_4\) branch.

The main improvement is to retain a harmonic weight when counting multiples of heavily visited divisors. This replaces the old E/F lower bound
\[
N^{1/6-o(1)}
\]
for the number of low-\(\Omega\) positions by
\[
\boxed{N^{1/4-o(1)}}.
\]

Combining this with optimized positive-density crossings gives:

| Setting | Proved conditional lower bound |
|---|---|
| A384336 under \(W_2\) | \(U_N\ge N^{a_*-o(1)}\), where \(a_*=\dfrac1{4(1+\rho)}=0.09162049\ldots\) and \(\zeta(\rho)=2\) |
| Parent, saturated \(W_4\) | \(U_N\ge N^{0.07929221\ldots-o(1)}\) |
| Parent, saturated \(W_4\), with \(e\ge11\) | \(U_N\ge N^{0.08102279\ldots-o(1)}\) |

The constants defined by zeta equations are exact; their displayed decimal evaluations are **numerical**.

A further consequence of the first bound is:

> **PROVED under \(W_2\):** every sufficiently late fresh-composite predecessor of \(3\) has \(2\le\Omega(x)\le10\). Every sufficiently late predecessor of \(4\) has \(\Omega(x)\le21\).

The requested high-\(\Omega\) occupancy contradiction remains unresolved. Below I distinguish the improvements from the precise missing steps.

---

**1. Notation and established inputs**

For A384336, use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
U_N=C_N(3),\qquad V_N=C_N(4).
\]

For the parent, use
\[
F(0)=1,\qquad
F(t+1)=\sum_{d\mid F(t)}D_t(d),\qquad U_N=D_N(3).
\]

The following established results are inputs, rather than new claims of this answer:

- Consecutive pairs are distinct, apart from the prescribed initial transition in the lagged sequence.
- All terms through horizon \(N\) are at most \(N+O(1)\).
- The finite low-\(\Omega\) density and window inequalities in `08_paper.md`, lines 268–335.
- Under lagged \(W_2\), the emitters are \(3,4\),
  \[
  U_N\le(1+o(1))\sqrt N,\qquad V_N\sim\sqrt{U_N},
  \]
  and sufficiently large primes receive exactly their two emitter deliveries.
- In a saturated parent world, the emitters are \(\{3,4,5,e\}\), and sufficiently large primes receive exactly those four deliveries.
- The local classifications and fresh-composite accounting in ANS-007, ANS-008, and ANS-010.

Endpoint shifts by a bounded number of positions do not affect any exponent below. At an arbitrary lagged horizon, the \(3\)-stream guarantees coverage through \(U_N+1\). Coverage through \(U_N+2\) is guaranteed one position later, and already holds at a non-\(3\) source time. This is the endpoint qualification needed in the request.

All logarithms are natural.

---

**2. A stronger replacement for the E/F counting step — PROVED**

The loss at \(1/6\) can be reduced. The improvement changes a counting inequality; it is not a reparameterization of the old finite Theorem F.

Consider \(N\) transitions
\[
z_0\to z_1\to\cdots\to z_N
\]
of either sequence. Define source counts
\[
h(d)=\#\{0\le t<N:z_t=d\},
\]
and put
\[
\mathcal H=\sum_d\frac{h(d)}d,\qquad
M=\max_{0\le t\le N}z_t,\qquad
T=\max_{0\le t<N}\tau(z_t).
\]

**Lemma 1.** For every real \(R>0\),
\[
\boxed{
N-O(1)\le 2R\mathcal H+
\left(\frac{MT\mathcal H}{R}\right)^2.
}
\tag{1}
\]

Consequently,
\[
\boxed{
\mathcal H\gg \frac{N^{3/4}}{\sqrt{MT}}.
}
\tag{2}
\]

**Proof.** Set \(H=R/T\), and call a divisor value \(d\) heavy if \(h(d)>H\).

If \(z_{t+1}>R\), the recurrence gives
\[
\sum_{d\mid z_t}h(d)>R.
\]
There are at most \(T\) divisors, so some \(d\mid z_t\) is heavy. This applies to lag one as well, because subtracting one from the divisor counter only strengthens the implication.

Thus every predecessor of a value exceeding \(R\) belongs to
\[
\mathcal B=\{dk\le M:d\text{ heavy},\ k\ge1\}.
\]
Retaining the harmonic weight gives
\[
\begin{aligned}
|\mathcal B|
&\le \sum_{d\text{ heavy}}\left\lfloor\frac Md\right\rfloor\\
&\le M\sum_{d\text{ heavy}}\frac1d\\
&\le \frac MH\sum_{d\text{ heavy}}\frac{h(d)}d\\
&\le \frac{MT\mathcal H}{R}.
\end{aligned}
\tag{3}
\]

On the other hand,
\[
\#\{t<N:z_t\le R\}\le R\mathcal H.
\]
Shifting source positions to target positions changes this count by at most one. Hence at least
\[
N-O(1)-2R\mathcal H
\]
adjacent pairs have both members in \(\mathcal B\): use two consecutive transitions whose targets exceed \(R\).

Pair injectivity bounds their number by \(|\mathcal B|^2\). This proves (1), including the bounded initialization exception.

Choose
\[
R=(MT)^{2/3}\mathcal H^{1/3}.
\]
Then (1) becomes
\[
N-O(1)\le3(MT)^{2/3}\mathcal H^{4/3},
\]
which proves (2). ∎

Since \(M\le N+O(1)\) and \(T=N^{o(1)}\),
\[
\boxed{\mathcal H\ge N^{1/4-o(1)}.}
\tag{4}
\]

For completeness, the divisor estimate used here costs no fixed power. Given \(\varepsilon>0\), for sufficiently large primes \(p\),
\[
a+1\le2^a\le p^{\varepsilon a}.
\]
For each of the finitely many remaining primes,
\[
\sup_{a\ge0}(a+1)p^{-\varepsilon a}<\infty.
\]
Multiplication over the prime powers dividing \(n\) gives
\[
\tau(n)\le C_\varepsilon n^\varepsilon.
\]

**Proposition 2.** For either sequence, there is \(K_N=O(\log\log N)\) such that
\[
\boxed{
L_N:=\#\{t\le N:\Omega(z_t)\le K_N\}
\ge N^{1/4-o(1)}.
}
\tag{5}
\]

**Proof.** Take a fixed initial cutoff after the counts of \(1,2\) stabilize. The established density lemma supplies
\[
E_N=N^{1/100+o(1)},\qquad K_N=O(\log\log N),
\]
and a window recursion
\[
h(v)\le \kappa_N\sum_{\substack{d\mid v\\2\le d<v}}h(d)
       +E_N+2b(v),
\]
where \(b(v)\) counts own events with low-\(\Omega\) successors and
\[
\kappa_N\sum_{m\le N+O(1)}\frac1m\le\frac12.
\]

Multiply by \(1/v\) and sum. Interchanging the divisor sums and absorbing the proper-divisor term gives
\[
\mathcal H
\le O(1)+2E_N\sum_{m\le N+O(1)}\frac1m
       +4\sum_v\frac{b(v)}v.
\]
The successor-position map is injective, so
\[
\sum_v\frac{b(v)}v\le L_N+O(1).
\]
Therefore
\[
\mathcal H\ll E_N\log N+L_N+1.
\tag{6}
\]

Combine (4) and (6). The \(E_N\log N=N^{1/100+o(1)}\) term is negligible compared with \(N^{1/4-o(1)}\). ∎

The lagged window argument uses the shifted counter interval, exactly as recorded in `03_theorem.md`, lines 63–65.

**Exact improvement over the previous proof.** In `08_paper.md`, lines 203–210, the covering set was bounded by
\[
\frac NH\frac ND.
\]
Equation (3) instead bounds it by
\[
\frac{M\mathcal H}{H}.
\]
The old estimate discards the distribution of heavy divisors; the new estimate retains information already present in the harmonic inequality.

Thus the \(1/6\) ceiling in ANS-017A, lines 274–278, remains **CORRECT for its stated parameter scheme**, but does not apply to this replacement.

More generally, if \(M\le N^{m+o(1)}\) and \(T\le N^{r+o(1)}\), the same proof gives
\[
L_N\ge N^{\,3/4-m/2-r/2-o(1)}
\]
whenever this exponent exceeds the density-error exponent. With the available \(m=1,r=0\), it is \(1/4\).

---

**3. Optimizing the positive-density transfer — PROVED**

I give the transfer explicitly, including why its rare-set input remains valid.

Let \(\mathcal E\) be the saturated emitter set, and write
\[
S_{\mathcal E}=\bigcup_{e\in\mathcal E}e\mathbb N.
\]

**Rare-set preparation.** Saturation prohibits sufficiently large prime outputs from nonemitters. For \(x\notin S_{\mathcal E}\), prime crossings consequently give
\[
D_N(x)\le A(P_N(x)+1)\log(P_N(x)+2),
\tag{7}
\]
with a world-dependent constant \(A\), where \(P_N(x)\) is the proper-divisor visit count. The lagged version uses the shifted counter.

The complement of \(S_{\mathcal E}\) is divisor-closed. Induction on \(k=\Omega(x)\), using \(\tau(x)\le2^k\), therefore gives
\[
\mu(x)\le \exp(O((k+1)^2)),
\qquad
\text{successor of }x\le R_k:=\exp(O((k+1)^2)).
\tag{8}
\]
Indeed, if \(M_{k-1}\) bounds the preceding levels, the proper-divisor count is at most \(2^kM_{k-1}\). Substitution in (7) increases \(\log M_k\) by \(O(k+\log(k+1))\), whose sum is \(O(k^2)\).

The unconditional prime-crossing envelope also gives
\[
\sum_{y\le X}D_N(y)
\le (U_N+3)\exp\!\bigl(O((1+\log X)\log\log(N+3))\bigr).
\tag{9}
\]
One way to obtain (9) is the recursion in ANS-017A, lines 93–178, with coefficient \(R=O(\log N)\) and weight exponent \(s_N=O(\log\log N)\).

Every source outside \(S_{\mathcal E}\) with \(\Omega\le k\) has successor at most \(R_k\). Equations (8), (9), and injectivity of successor positions imply
\[
G_k(N):=\#\{t\le N:z_t\notin S_{\mathcal E},\ \Omega(z_t)\le k\}
\le (U_N+3)\exp(O((k+1)^2\log\log(N+3))).
\tag{10}
\]

Hence, for \(K_N=O(\log\log N)\),
\[
\boxed{G_{K_N}(N+O(1))\le(U_N+1)N^{o(1)}.}
\tag{11}
\]

The standard prime estimates underlying prime-count inversion are recorded in [NIST DLMF §27.12](https://dlmf.nist.gov/27.12).

Choose \(K_N\) at least as large as the cutoff in Proposition 2 and sufficiently large that
\[
\#\{n\le Y:\Omega(n)>K_N\}=o(Y)
\]
uniformly for \(1\le Y\le N+O(1)\). The initial-segment Rankin bound in ANS-017A, lines 374–406, provides this.

If \(\delta_0\) is the density of the complement of \(S_{\mathcal E}\), then, for every fixed \(\delta<\delta_0\),
\[
\Phi_N=\{x\notin S_{\mathcal E}:\Omega(x)\le K_N\}
\]
satisfies
\[
|\Phi_N\cap[1,y]|\ge\delta y-C_0,
\qquad
G_N\le(U_N+1)N^{o(1)}.
\tag{12}
\]

**Lemma 3: transfer with a general low-\(\Omega\) exponent.** Suppose
\[
L_N\ge N^{\gamma-o(1)}
\]
and (12) holds. Set
\[
\kappa=\frac{1-\delta}{\delta}.
\]
For every \(s>1\) satisfying
\[
\kappa(\zeta(s)-1)<1,
\]
one has
\[
\boxed{U_N\ge N^{\gamma/(s+1)-o(1)}.}
\tag{13}
\]

**Proof.** For a counter \(x\), let \(b_N(x)\) count own crossings whose outputs belong to \(\Phi_N\). Unit-step crossings give
\[
\delta A_N(x)-C_0\le P_N(x)+b_N(x),
\]
with a bounded adjustment in the lagged setting. Since \(b_N(x)\le G_N\),
\[
D_N(x)\le\kappa P_N(x)+B_N,
\qquad B_N\le(U_N+1)N^{o(1)}.
\tag{14}
\]

Define
\[
w_\kappa(1)=1,\qquad
w_\kappa(x)=1+\kappa\sum_{\substack{d\mid x\\d<x}}w_\kappa(d).
\]
Induction yields \(D_N(x)\le B_Nw_\kappa(x)\).

Expanding into ordered proper-factor steps gives the nonnegative Dirichlet series
\[
\sum_{x\ge1}\frac{w_\kappa(x)}{x^s}
=\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
\]
Therefore
\[
\sum_{x\le X}D_N(x)\le C_{\kappa,s}B_NX^s.
\tag{15}
\]

For \(k=\Omega(x)\),
\[
w_\kappa(x)\le(1+\kappa)^k k!.
\tag{16}
\]
For example, the stronger bound replaces \(k!\) by the number of orderings of the prime multiset of \(x\): append unused factors in a fixed order to inject the words associated with each divisor level into full words, then induct in the recursion.

Also,
\[
\sum_{d\mid x}w_\kappa(d)
=\left(1+\frac1\kappa\right)w_\kappa(x)-\frac1\kappa.
\]
Thus all low-\(\Omega\) sources have successors at most
\[
Q_N\le B_N\exp(O(K_N\log(K_N+2)))
       \le(U_N+1)N^{o(1)}.
\tag{17}
\]

Counting their successor positions and using (15),
\[
N^{\gamma-o(1)}
\le 1+C_{\kappa,s}B_NQ_N^s
\le(U_N+1)^{s+1}N^{o(1)}.
\]
This proves (13). ∎

Under \(W_2\), the complement of \(3\mathbb N\cup4\mathbb N\) has density \(1/2\). Let
\[
\rho>1,\qquad \zeta(\rho)=2.
\tag{18}
\]
Taking \(\delta\uparrow1/2\), \(s\downarrow\rho\), and using Proposition 2 gives
\[
\boxed{
W_2\Longrightarrow
U_N\ge N^{a_*-o(1)},\qquad
a_*=\frac1{4(1+\rho)}.
}
\tag{19}
\]

The notation means that every fixed exponent smaller than \(a_*\) holds eventually. It does not require a uniform bound on the Dirichlet-series constant at its pole.

Numerically,
\[
\rho=1.728647238998\ldots,\qquad
a_*=0.091620491072\ldots.
\]

---

**4. Where the exponent is lost, and the scope of the ceiling**

The transfer formula is
\[
\alpha=\frac{\gamma}{s+1}.
\]

| Stage | What it supplies | Exponent consequence |
|---|---|---|
| Original finite E/F parameters | \(\gamma=1/10\) | With \(s=2\): \(1/30\) |
| Optimized old E/F parameters | \(\gamma\uparrow1/6\) | With \(s=2\): \(1/18\) |
| Optimize \(s\), retaining \(\delta=4/9\) | \(s\downarrow1.859128775\ldots\) | \(0.05829281\ldots\) |
| Also optimize density to \(1/2\) | \(s\downarrow\rho\) | \(0.06108032\ldots\) |
| Replace the heavy-divisor covering estimate | \(\gamma\uparrow1/4\) | With \(s=2\): \(1/12\) |
| Optimize the replacement and transfer | \(\gamma\uparrow1/4,\ s\downarrow\rho\) | \(0.09162049\ldots\) |

There are three distinct limitations.

**The E/F loss.** The old inequalities
\[
h+d\ge\frac32,\quad h\ge d+\gamma,\quad v\ge h,\quad v+\gamma\le1
\]
give \(\gamma\le1/6\). These remain correct, but equation (3) removes that particular covering estimate. The replacement gives \(1/4\) using \(M\le N^{1+o(1)}\).

**The density and weight loss.** The supplied rare set has limiting density \(1/2\), so its limiting recursion coefficient is \(1\). It does not permit \(\kappa\to0\).

Moreover, \(\rho\) is a real obstruction for this particular recursion envelope. If
\[
\sum_{n\le X}w_1(n)=O(X^a)
\]
held with \(a<\rho\), partial summation would make its Dirichlet series converge at some \(s\) with
\[
\max\{1,a\}<s<\rho.
\]
But the nonnegative ordered-factor expansion diverges there, because
\[
\zeta(s)-1>1.
\]
Thus optimizing this envelope cannot replace \(s\) by \(1\).

This establishes a limitation of the envelope, not of every possible use of \(W_2\).

**The transfer loss.** Equation (15) contributes \(B_NX^s\), while (17) has \(X=Q_N\) of order \(U_N\) up to subpower factors. These produce \(U_N^{s+1}\). Removing that loss would require a different estimate for the actual small-value occupancy; it does not follow from visitation coverage.

For comparison:

- The optimized **old** chain has supremum \(0.06108032\ldots\).
- The **replacement proved here**, followed by the same envelope transfer, has supremum \(a_*=0.09162049\ldots\).
- Even a hypothetical maximal input \(L_N=N^{1-o(1)}\), with this same \(W_2\) transfer, would give only
  \[
  \frac1{1+\rho}=0.36648196\ldots<\frac12.
  \tag{20}
  \]

Thus perfecting only the low-\(\Omega\) count would still not reach the requested contradiction through this transfer.

Finally, \(\tau(x)\le N^{o(1)}\) loses **no fixed exponent** asymptotically. In the replacement, a hypothetical bound \(T=N^{r+o(1)}\) would reduce \(\gamma\) by \(r/2\). The actual \(r=0\) already removes that fixed-power loss.

---

**5. The proposed bootstrap and its fixed point**

Assume
\[
U_N\ge N^{\alpha-o(1)}.
\tag{21}
\]
Then the \(3\)-stream supplies coverage through \(N^{\alpha-o(1)}\), and under \(W_2\),
\[
V_N\ge N^{\alpha/2-o(1)}.
\]

These facts do not improve the existing transfer inputs in the suggested ways:

- **Density:** having visited more integers does not enlarge the complement of \(3\mathbb N\cup4\mathbb N\). Its density remains \(1/2\).
- **Range of the arithmetic tail bound:** the initial-segment \(\Omega\)-tail estimate already holds uniformly through \(N+O(1)\), well beyond the guaranteed coverage frontier.
- **Multiplicity:** “visited at least once” is a lower bound. It does not provide a stronger upper bound for small-value occupancy or for the heavy-divisor covering set.
- **Harmonic mass from coverage:** one guaranteed visit to each \(n\le Y\) contributes only
  \[
  \sum_{n\le Y}\frac1n=\log Y+O(1),
  \]
  a subpower contribution.

There is a useful additional low-\(\Omega\) count. At a sufficiently late fresh-composite source time \(t\), every prime factor exceeds \(U_t+2\). Consequently,
\[
\Omega(a(t))<
\frac{\log(t+O(1))}{\log(U_t+2)}
\le\frac1\alpha+o(1).
\tag{22}
\]
Almost all \(3\)'s have such predecessors, so these supply at least \(N^{\alpha-o(1)}\) bounded-\(\Omega\) source positions.

Including these positions, the available low-\(\Omega\) input exponent is
\[
\gamma(\alpha)=\max\{1/4,\alpha\}.
\]
The resulting bootstrap map, while retaining an already established bound, is
\[
\boxed{
\mathcal F(\alpha)
=\max\left\{\alpha,\frac{\max\{1/4,\alpha\}}{1+\rho}\right\}
=\max\{\alpha,a_*\}.
}
\tag{23}
\]

Starting from \(1/18\), it reaches \(a_*\) in one step and remains there.

This is the fixed point of the explicitly derived inequalities. It is **not** a theorem that every possible dynamical bootstrap stops there.

---

**6. Consequences of the \(W_2\) rigidity — PROVED**

First, the exponent in (19) is strictly greater than \(1/11\). An elementary certificate is
\[
\begin{aligned}
\zeta(7/4)
&\le \sum_{n=1}^{5}n^{-7/4}
      +\int_5^\infty x^{-7/4}\,dx\\
&<1+\frac3{10}+\frac3{20}+\frac9{100}
       +\frac3{50}+\frac25\\
&=2.
\end{aligned}
\]
Each strict bound can be verified by raising positive quantities to the fourth power. Hence \(\rho<7/4\), so
\[
a_*>\frac1{11}.
\tag{24}
\]

**Proposition 4: bounded complexity of the sources of \(3,4\).**

Under \(W_2\):

1. Every sufficiently late fresh-composite predecessor of \(3\) has \(2\le\Omega(x)\le10\).
2. Every sufficiently late predecessor of \(4\) has \(\Omega(x)\le21\).

**Proof.** Choose \(a\) with \(1/11<a<a_*\), so \(U_t\ge t^a\) eventually.

For a fresh composite, every prime factor exceeds \(U_t+2\). If \(k=\Omega(x)\), then
\[
t+O(1)\ge x>(U_t+2)^k\ge t^{ak}.
\]
Thus \(k<11\) eventually, proving the first assertion.

For a composite predecessor of \(4\), the exact local profiles are
\[
(j,s)=(1,1)\quad\text{or}\quad(2,0),
\]
where \(s\) is the proper nontrivial divisor visit count. Every prime at most \(V_t-O(1)\) has already received both emitter deliveries. Such a prime cannot divide this composite source, since it would contribute at least two to \(s\).

Hence every prime factor exceeds \(V_t-O(1)\). Since
\[
V_t=t^{a/2-o(1)}\ \text{or larger},
\]
we obtain \(k<22\) eventually. Prime predecessors already have \(k=1\). ∎

This reduces the complexity of the late source classifications to finite ranges. It does not classify all patterns through those ranges, and does not eliminate them.

**Quantitative lower bounds for some small divisors.** The local \(2p\) classification gives
\[
\boxed{
C_N(6)\gg\frac{U_N}{\log U_N},\qquad
C_N(8)\gg\frac{V_N}{\log V_N}.
}
\tag{25}
\]

Indeed, for every sufficiently large prime \(p\), the first two occurrences of \(2p\) output \(6,8\). The \(3\)-stream has delivered \(2p\) for all \(2p\le U_N+O(1)\), forcing the first output. Both streams have delivered \(2p\) for all \(2p\le V_N+O(1)\), forcing the second. Distinct primes give distinct predecessor values and therefore distinct successor positions. Bounded horizon shifts are harmless.

Together with the earlier upper bounds, this yields
\[
\frac{U_N}{\log U_N}\ll C_N(6)\ll U_N\log U_N,
\qquad
\frac{V_N}{\log V_N}\ll C_N(8)\ll V_N\log V_N.
\tag{26}
\]
The supplied results also give \(C_N(9)=O(U_N\log U_N)\), but no comparable lower rate for \(9\) is established here. Recurrence of \(12\) must not be assumed.

These estimates help only when the corresponding integers divide the source. Large \(\Omega(x)\) alone does not ensure this.

**Counting small terms in two ways.** Put
\[
A_N(X)=\sum_{x\le X}C_N(x).
\]
Coverage gives \(A_N(X)\ge X-O(1)\) for \(X\le U_N+O(1)\), while the transfer envelope gives
\[
A_N(X)\le (U_N+1)N^{o(1)}X^s.
\tag{27}
\]

If \(U_N=N^{u+o(1)}\) and \(X=N^\beta\) lies within the covered range, comparison gives
\[
\beta\le u+s\beta,
\]
which imposes no improvement.

Restricting to the growing-cutoff rare set gives instead
\[
(\tfrac12-o(1))X\le G_{K_N}(N)\le U_NN^{o(1)}.
\]
This only recovers \(X\le U_NN^{o(1)}\), already built into the coverage premise.

At \(X=N^{2\alpha}\), coverage is unavailable. The restrictions on terms below \(U_t^2\) constrain their possible small successors; they do not bound all such terms’ occupancy. Also, an early \(U_t\) cannot be replaced by the final \(U_N\) in those restrictions.

**Counting rare-level crossings.** If a family \(\mathcal C\) of counters reaches level \(Y\), then
\[
\boxed{
|\mathcal C|(\delta Y-C_0)
\le
\sum_{x\in\mathcal C}P_N(x)+G_N.
}
\tag{28}
\]
This follows by summing the individual crossing inequalities. Own rare-output events sum to at most \(G_N\).

Two obstacles remain:

1. For \(Y\le U_N\), the bound \(G_N\le U_NN^{o(1)}\) does not make own crossings negligible for a single counter.
2. Proper crossings are divisor incidences, not distinct time positions.

For example, summing proper budgets over all counters through \(Z\) gives
\[
\sum_{x\le Z}\sum_{\substack{d\mid x\\d<x}}C_N(d)
=
\sum_{d\le Z}C_N(d)
\left(\left\lfloor\frac Zd\right\rfloor-1\right).
\tag{29}
\]
A single visit to \(3\) contributes to about \(Z/3\) counters. Equation (28) therefore does not close by assigning one unit of budget to each sequence position.

---

**7. The high-\(\Omega\) alternative: stronger quantification, no exclusion**

The constant-coefficient envelope improves the threshold in ANS-017B.

**Proposition 5.** Under \(W_2\), suppose along unbounded horizons that
\[
U_N\le N^\theta,\qquad \theta<\frac12.
\]
For every fixed
\[
0<\eta<\frac12-\theta,
\qquad
K=\left\lfloor\eta\frac{\log N}{\log\log N}\right\rfloor,
\]
one has
\[
\boxed{
\#\{t<N:\Omega(a(t))>K\}\ge(1/2-o(1))N.
}
\tag{30}
\]

**Proof.** Fix the rare set with cutoff \(K_N^{(0)}=O(\log\log N)\). Its crossing recursion bounds **all** source values, so it can subsequently be applied at the larger complexity threshold \(K\).

Equations (14), (16) give
\[
\Omega(x)\le K
\Longrightarrow
\text{successor of }x
\le (U_N+1)N^{\eta+o(1)}
\le N^{\theta+\eta+o(1)}=:Q.
\]
Here \(\log K!=\eta\log N+o(\log N)\). Our choice of \(\eta\) makes \(Q^2=o(N)\).

If \(H\) counts high-\(\Omega\) sources, at most \(H+O(1)\) terms exceed \(Q\). At most \(2H+O(1)\) transitions have an endpoint exceeding \(Q\). All remaining pairs lie in \([1,Q]^2\), so pair injectivity gives
\[
N\le Q^2+2H+O(1).
\]
This proves (30). ∎

The admissible coefficient \(\eta\) is twice the range directly obtained from the logarithmic-coefficient envelope in ANS-017B, lines 511–524. This strengthens the alternative; it does not refute it.

**What guaranteed visits imply for a high-\(\Omega\) successor.**

Let \(x=a(t)\), \(k=\Omega(x)\), and order its prime factors with multiplicity:
\[
q_1\le\cdots\le q_k,\qquad d_j=q_1\cdots q_j.
\]
Then
\[
d_j\le x^{j/k}.
\tag{31}
\]

The \(3\)-stream guarantees a delivery of every integer from \(3\) through \(U_t+1\), and the \(4\)-stream guarantees a separate delivery from \(5\) through \(V_t+3\). Therefore
\[
a(t+1)\ge
2+2\mathbf1_{2\mid x}
+\#\{d\mid x:3\le d\le U_t+1\}
+\#\{d\mid x:5\le d\le V_t+3\}.
\tag{32}
\]

Using the chain \(d_j\), with \(j\) capped at \(k\), gives
\[
a(t+1)\ge
\min\!\left\{k,\left\lfloor\frac{k\log(U_t+1)}{\log x}\right\rfloor\right\}
+
\min\!\left\{k,\left\lfloor\frac{k\log(V_t+3)}{\log x}\right\rfloor\right\}
-O(1).
\tag{33}
\]

Consequently, for every fixed \(a<a_*\),
\[
\boxed{
a(t+1)\ge(3a/2-o(1))\,\Omega(a(t))-O(1).
}
\tag{34}
\]

Thus a source at the threshold in (30) has successor at least a constant multiple of
\[
\frac{\log N}{\log\log N}.
\]
It cannot produce a fixed bounded successor at arbitrarily late times.

This is still far too weak to bound its aggregate occupancy.

The proposed stronger inference in the request, has an arithmetic gap: high \(\Omega(x)\) does not ensure many divisors among \(3,4,6,8,9,12,\ldots\) with known large counts. For example, \(x=5^k\) has arbitrarily large \(\Omega\) and none of those six divisors. This is an arithmetic counterexample to the inference, not a claimed trajectory in \(W_2\).

When \(3\mid x\), the successor is at least \(U_t\); when \(4\mid x\), it is at least \(V_t\). Equation (25) supplies additional contributions for multiples of \(6,8\). But lower bounds on the successor’s **size** do not determine its divisibility or its \(\Omega\).

The missing dynamical implication is therefore
\[
\text{high-\(\Omega\) source}
\quad\Longrightarrow\quad
\text{a quantitatively frequent low-\(\Omega\), \(S\)-free successor},
\tag{35}
\]
or a suitable bounded-iteration version. Neither (32) nor prime avoidance proves (35).

**Why the quadratic mass inequality does not close the argument.** With the initialization allowance,
\[
\frac12\sum_xC_N(x)(C_N(x)+1)
\le \sum_t a(t+1)+O(1)
\le NM+O(1).
\]
For a set of \(b\) possible values, this implies only
\[
\sum_{x\in E}C_N(x)\le\sqrt{2bNM+O(b)}.
\tag{36}
\]
At the threshold in (30), the high-\(\Omega\) class below \(M\) contains at least
\[
\left\lfloor\frac{M}{2^{K+1}}\right\rfloor
\]
values. For polynomial \(M\), this is \(M N^{-o(1)}\). With only \(M\le N+O(1)\), (36) does not contradict occupancy \(N/2\).

In particular, no bound proved here forces that mass onto a single value.

---

**8. The parent’s saturated \(W_4\) world**

The harmonic counting improvement applies unchanged. There is also an avoidable density loss in ANS-017A.

An emitter \(e\) cannot be divisible by \(3,4,\) or \(5\), since otherwise it has a recurring proper divisor. Hence
\[
\gcd(e,60)\in\{1,2\}.
\]

The exact density of the complement of
\[
3\mathbb N\cup4\mathbb N\cup5\mathbb N\cup e\mathbb N
\]
is
\[
\boxed{
\delta_e=
\begin{cases}
\displaystyle \frac25-\frac{2}{5e},&e\text{ odd},\\[5pt]
\displaystyle \frac25-\frac{4}{15e},&e\text{ even}.
\end{cases}
}
\tag{37}
\]

**Proof.** The complement of the first three sets has density \(2/5\).

If \(e\) is odd, it is coprime to \(60\), so the fraction of its multiples avoiding \(3,4,5\) is \(2/5\). Their density is \(2/(5e)\).

If \(e\) is even, its \(2\)-adic valuation is exactly one. A multiple \(em\) avoids \(4,3,5\) precisely when \(m\) is odd and divisible by neither \(3\) nor \(5\). Those multipliers have density \(4/15\), giving the second formula. ∎

For all admissible \(e\ge7\),
\[
\delta_e\ge\frac{12}{35}.
\]
If \(e\ge11\),
\[
\delta_e\ge\frac4{11}.
\]

Let
\[
\kappa_e=\frac{1-\delta_e}{\delta_e},
\qquad
\kappa_e(\zeta(\rho_e)-1)=1.
\]
Lemma 3 gives
\[
\boxed{
U_N\ge N^{\,1/[4(1+\rho_e)]-o(1)}.
}
\tag{38}
\]

The worst-case numerical values are:

| Branch | Density lower bound | \(\kappa\) | Root \(\rho\) | Lower exponent |
|---|---:|---:|---:|---:|
| Saturated \(W_4\) | \(12/35\) | \(23/12\) | \(2.1528947447\ldots\) | \(0.0792922125\ldots\) |
| Saturated, \(e\ge11\) | \(4/11\) | \(7/4\) | \(2.0855513022\ldots\) | \(0.0810227980\ldots\) |

These improve the quoted \(1/24\) and \(1/21\), but remain compatible with
\[
U_N=O\!\left(\frac{N(\log\log N)^3}{(\log N)^2}\right).
\]

They also do not supply a lower bound for the fourth emitter contradicting
\[
D_N(e)=O(\sqrt{U_N}\log^4 U_N).
\]
ANS-017C improves the latter logarithmic power to \(3\); that improvement still creates no contradiction.

The coverage bootstrap again stabilizes at the exponent supplied by (38). A lower bound for \(U_N\) cannot be substituted for a lower bound for \(D_N(e)\).

The divisor-chain argument transfers too. ANS-017C proves
\[
D_N(4)\gg U_N/\log^2(U_N+2).
\]
Thus both the \(3\)- and \(4\)-streams cover an initial segment of exponent \(a\) whenever \(U_t\ge t^{a-o(1)}\). The parent analogue of (34) is
\[
F(t+1)\ge(2a-o(1))\Omega(F(t))-O(1).
\]
Again, this forces large successors of high-\(\Omega\) terms, but gives no useful control of their successor classes or aggregate occupancy.

All these parent statements require saturation where prime avoidance is used. They do not resolve the unsaturated three-emitter branch.

---

**9. Referee verdicts and exact failing lines**

| Location | Verdict | Explanation |
|---|---|---|
| ANS-017A, lines 274–278: \(1/6\) ceiling | **CORRECT for the stated scheme** | The inequalities imply \(1/6\). Lemma 1 replaces the covering estimate, giving \(1/4\). |
| `08_paper.md`, lines 203–210: heavy-multiple covering bound | **CORRECT but lossy** | Retaining \(\sum h(d)/d\) gives (3). |
| ANS-017A, lines 651–656: \(\delta=4/9,\ s=2\) | **CORRECT but lossy** | Optimize to \(\delta\uparrow1/2,\ s\downarrow\rho\). |
| ANS-017A, lines 479–485: \(L_N\le U_N^{s+1}N^{o(1)}\) | **CORRECT** | This remains a substantial transfer loss; no stronger replacement is proved here. |
| ANS-017A, lines 576–585 and 609–613: parent density lower bounds | **CORRECT but lossy** | Exact periodic counting gives (37). |
| the request: coverage improves the tail range or density | **GAP** | The tail bound already covers all initial segments through \(N\); coverage does not change the rare set’s arithmetic density. |
| the request: use constraints below \(U_t^2\) to bound all small-term occupancy | **GAP** | The cited constraints concern small-output profiles, not every visit below that size. Contemporaneous \(U_t\) also cannot be replaced by \(U_N\). |
| the request: rare levels are crossed “mostly at proper-divisor events” | **GAP as stated** | At levels \(Y\le U_N\), the own-hit budget need not be negligible. Summed proper budgets also count repeated incidences, as in (29). |
| the request: high \(\Omega\) ensures many specified heavily visited small divisors | **WRONG as a general inference** | \(5^k\) has none of \(3,4,6,8,9,12\) as divisors. Guaranteed coverage yields (32), a weaker statement. |
| the request: large successors force enough low-\(\Omega\), \(S\)-free terms | **GAP; unresolved** | Size does not determine divisibility or factor complexity. The needed transition estimate is (35). |
| the request: quadratic mass excludes the alternative | **GAP; unresolved** | Equation (36) allows mass spread across a large high-\(\Omega\) class. |

---

**10. Numerical audit and measured slack**

**Numerical only.** The independent program `audit_exponent.py` generates both sequences from their defining divisor-count recurrences. Its results are in `audit_exponent_results.json`, (not included here).

The completed run used \(20{,}000\) source positions and one additional successor for each sequence.

| Check | Range | Result |
|---|---|---|
| Divisor-sum generator versus direct history counting | First \(1{,}001\) terms of each sequence | Exact agreement |
| Pair injectivity | \(20{,}000\) parent transitions; \(19{,}999\) lagged transitions after the seed exception | Passed |
| Weighted heavy-cover and pair inequalities | Nine cutoffs for each sequence | Passed |
| Guaranteed-divisor lower bound (32) | \(19{,}995\) lagged source positions | Passed |
| Exact parent density formula | All 198 admissible \(7\le e\le500\) | Passed |
| Rational certificate for \(\zeta(7/4)<2\) | Finite sum plus integral tail | Passed |

Selected measurements:

| Quantity | Parent | Lagged |
|---|---:|---:|
| Visits to \(3\) | 237 | 233 |
| Visits to \(4\) | 198 | 187 |
| Maximum term | 2,650 | 2,703 |
| Harmonic occupancy \(\mathcal H\) | 499.280 | 495.005 |
| \(\mathcal H/N^{1/4}\) | 41.98 | 41.62 |
| Maximum source divisor count | 40 | 36 |
| Sources with \(\Omega>6\) | 297 | 299 |
| Mean successor of those sources | 957.29 | 892.71 |
| Median successor | 921 | 815 |
| Such successors outside \(3\mathbb N\cup4\mathbb N\), with \(\Omega\le6\) | 156 | 160 |

For the heavy threshold \(H=30\):

| Cover quantity | Parent | Lagged |
|---|---:|---:|
| Actual union of heavy-divisor multiples through \(M\) | 2,154 | 2,189 |
| Incidence sum \(\sum_{d\text{ heavy}}\lfloor M/d\rfloor\) | 11,725 | 11,894 |
| Harmonic upper bound \(M\mathcal H/H\) | 44,103.05 | 44,599.92 |
| Crude bound \(\#\{\text{heavy }d\}\lfloor M/\min d\rfloor\) | 198,675 | 199,121 |

The harmonic cover is substantially smaller, but still loose. The pair-capacity step is also very loose in these prefixes.

The successor-sum/triangular-count ratios were \(11.56\) and \(11.77\). The maximum-based bound on the successor sum introduced further factors \(9.45\) and \(9.55\). These measurements explain why the moment bound alone gives little finite-prefix control.

The \(\Omega>6\) statistics concern actual finite prefixes. They do **not** test the growing asymptotic threshold in (30), establish a transition law in \(W_2\), or verify any conditional exponent.


---

**11. Search scope, limitations, and remaining target**

The external search began at **2026-12-05 22:56:27 JST**; the final verification timestamp was **2026-12-05 23:03:28 JST**. Both timestamps were read using `TZ=Asia/Tokyo date`.

Searches included:

- `site:arxiv.org "A384336" OR "A124056"`;
- `site:github.com/the-omega-institute/trureturing "A384336" OR "A124056"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "A384336" OR "A124056"`;
- `"A124056" "harmonic" "1/4"`;
- ordered-factorization references concerning the root \(\zeta(\rho)=2\).

The first three searches returned no results. Direct attempts to open the two OEIS entries failed through the web tool. The standard zeta definition was accessible in [NIST DLMF §25.2](https://dlmf.nist.gov/25.2). These limited searches establish no absence of prior work; **no priority claim is made**.

I did not read the requesting team's status files, run Lean, perform outward writes, or write the answer file manually.

The remaining mathematical requirement is stronger than a further optimization of constants: one needs either a substantially better bound on actual small-value occupancy than (15), or an estimate controlling the occupancy and transitions of the high-\(\Omega\) class. Equations (19), (24), (25), and (30) sharpen the constraints on that class, but do not eliminate it.

**The proved outcome is the improved exponent \(a_*=0.09162049\ldots\), its parent analogues, and bounded-complexity source restrictions. The requested recurrence conclusions remain unproved.**