> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2–§4 were checked by Claude (`ANS-024-claude-referee-of-ANS-019-022.md`): correct; inequality (14) in §4.1 rests on earlier inputs under W_2 that were not re-derived. **§5–§9 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-019A — Actual occupancy, harmonic mass, and a stronger weighted transfer

**Status: partial positive result.** I obtain a stronger conditional lower bound,
\[
\boxed{
W_2\Longrightarrow
U_N\ge N^{\,1/(4\rho)-o(1)},
\qquad \zeta(\rho)=2,
}
\]
where
\[
\frac1{4\rho}=0.1446217564578904\ldots.
\]
This improves the exponent \(0.091620491\ldots\) in ANS-018, but **does not exclude \(W_2\)** or prove recurrence of \(5\).

The improvement comes from retaining the harmonic weight through the transfer. It does not require the conjectural bound
\[
\sum_{x\le X}C_N(x)\le U_NX^{1+o(1)}.
\]

The principal proved results are:

| Result | Status |
|---|---|
| \(H_N\le U_N^{\rho+o(1)}\) under \(W_2\) | **PROVED** |
| \(U_N\ge N^{1/(4\rho)-o(1)}\) under \(W_2\) | **PROVED** |
| For every fixed \(s>\rho\), \(\sum_{x\le X}C_N(x)\le N^{o(1)}\min\{U_NX^s,U_N^sX\}\), uniformly in \(X\ge1\) | **PROVED** |
| Exact prime-budget bounds and leading divisor-chain coefficients for fixed \(x\in S\) | **PROVED upper bounds**, not asymptotics for actual counts |
| Every sufficiently late fresh-composite predecessor of \(3\) has \(\Omega\le6\); every sufficiently late predecessor of \(4\) has \(\Omega\le13\) | **PROVED under \(W_2\)** |
| \(U_NX^{1+o(1)}\) occupancy throughout a polynomial range | **UNRESOLVED** |
| \(H_N\ge N^{1/2-o(1)}\) | **UNRESOLVED** |
| Contradiction in \(W_2\), or in the parent’s saturated \(W_4\) | **NOT OBTAINED** |

All decimal evaluations below are **numerical**. The exponents defined by zeta equations are exact.

## 1. Notation and established inputs

For A384336, use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_N(x)=\#\{t\le N:a(t)=x\}.
\]
This agrees with the defining eligible-history recurrence in [OEIS A384336](https://oeis.org/A384336).

Write
\[
U=U_N=C_N(3),\qquad V=V_N=C_N(4),
\]
\[
S=3\mathbb N\cup4\mathbb N,
\qquad
A_N(X)=\sum_{x\le X}C_N(x),
\qquad
H_N=\sum_x\frac{C_N(x)}x.
\]

For \(N\ge5\), the counts of \(1,2\) are \(3,2\). For \(x\ge3\), put
\[
b_x=2+2\mathbf1_{2\mid x},\qquad
P_N(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d),
\]
\[
L_N(x)=b_x+P_N(x)+C_N(x).
\]
An own event at time \(t\) outputs \(L_t(x)\).

The conditional inputs supplied by the request are:

- the emitters are precisely \(3,4\);
- every sufficiently large prime receives exactly its two emitter deliveries;
- every recurring value belongs to \(S\);
- \(V_N\sim\sqrt{U_N}\);
- \(U_N\le\sqrt N(1+O(1/\log N))\);
- lifetime multiplicities outside \(S\) are bounded uniformly in terms of \(\Omega\).

Bounded horizon changes will be displayed where they matter. They do not affect the exponents.

## 2. Retain the harmonic weight when extracting low-\(\Omega\) outputs

The following lemma is unconditional.

### Lemma 1 — Weighted extraction

There is a cutoff
\[
K_N=O(\log\log N)
\]
such that, on defining
\[
r_N(x)=
\#\{6\le t\le N:a(t)=x,\ \Omega(a(t+1))\le K_N\},
\]
and
\[
W_N=\sum_{x\ge3}\frac{r_N(x)}x,
\]
one has
\[
\boxed{
H_N\le \frac43W_N+\frac{16}{3}.
}
\tag{1}
\]

Thus a lower bound for harmonic occupancy gives a lower bound for the **reciprocal-predecessor-weighted** count of low-\(\Omega\) outputs.

### Proof

Let
\[
\mathfrak h_N=\sum_{n=1}^N\frac1n,
\qquad
\varepsilon_N=\frac1{4\mathfrak h_N}.
\]
We first choose \(K_N=O(\log\log N)\) so that
\[
\#\{n\le y:\Omega(n)>K_N\}\le\varepsilon_N y
\qquad(1\le y\le N).
\tag{2}
\]

Here is an elementary uniform tail estimate sufficient for this choice. Set \(z=3/2\). Then
\[
\begin{aligned}
\#\{n\le y:\Omega(n)>K\}
&\le z^{-K}\sum_{n\le y}z^{\Omega(n)}\\
&\le yz^{-K}\sum_{n\le y}\frac{z^{\Omega(n)}}n\\
&\le yz^{-K}\prod_{p\le N}(1-z/p)^{-1}.
\end{aligned}
\]
The logarithm of the product is
\[
z\sum_{p\le N}\frac1p+O(1).
\]
For completeness, with \(\sigma=1+1/\log N\),
\[
\sum_{p\le N}\frac1p
\le e\sum_p p^{-\sigma}
\le e\log\zeta(\sigma)
\le e\log(1+\log N).
\]
Consequently,
\[
\prod_{p\le N}(1-z/p)^{-1}\ll(\log(N+3))^5.
\]
Taking \(K_N\) to be a sufficiently large constant times \(\log\log(N+3)\) proves (2).

Now fix \(3\le x\le N\). From time \(5\) onward, its counter crosses every integer in
\[
(b_x,L_N(x)]
\]
exactly once.

At least
\[
(1-\varepsilon_N)L_N(x)-b_x
\]
of these levels have \(\Omega\le K_N\). Such a crossing occurs either at a proper-divisor event or at an own event counted by \(r_N(x)\). Therefore
\[
(1-\varepsilon_N)L_N(x)-b_x
\le P_N(x)+r_N(x).
\]
Substituting the definition of \(L_N(x)\) gives
\[
(1-\varepsilon_N)C_N(x)
\le \varepsilon_NP_N(x)+r_N(x)+\varepsilon_Nb_x.
\tag{3}
\]

Put
\[
H_N^*=\sum_{x\ge3}\frac{C_N(x)}x=H_N-4.
\]
The proper-divisor sum satisfies
\[
\begin{aligned}
\sum_{3\le x\le N}\frac{P_N(x)}x
&=
\sum_{d\ge3}\frac{C_N(d)}d
\sum_{\substack{m\ge2\\dm\le N}}\frac1m\\
&\le(\mathfrak h_N-1)H_N^*.
\end{aligned}
\]
Also
\[
\sum_{3\le x\le N}\frac{b_x}{x}\le4\mathfrak h_N.
\]
Multiply (3) by \(1/x\), sum, and rearrange:
\[
(1-\varepsilon_N\mathfrak h_N)H_N^*
\le W_N+4\varepsilon_N\mathfrak h_N=W_N+1.
\]
The coefficient on the left is \(3/4\). Adding back the frozen contribution \(4\) proves (1). ∎

**The loss repaired here is explicit:** ANS-018, lines 200–206, replaced a reciprocal-predecessor-weighted count by the unweighted low-\(\Omega\) count. That replacement is valid, but unnecessary.

## 3. The weighted occupancy transfer

### Lemma 2 — Transfer from actual occupancy

Suppose, for some fixed \(s>1\), that uniformly in \(X\ge1\),
\[
A_{N+2}(X)\le (U_N+1)F_NX^s,
\qquad F_N=N^{o(1)},
\tag{4}
\]
and that every low-\(\Omega\) source through the required horizon has successor at most
\[
Q_N\le (U_N+1)G_N,
\qquad G_N=N^{o(1)}.
\tag{5}
\]
Then
\[
\boxed{
H_N\le (U_N+1)^sN^{o(1)}.
}
\tag{6}
\]

### Proof

Each event counted by \(r_N(x)\) is a transition
\[
a(t)=x\longrightarrow a(t+1)=y
\]
with \(\Omega(y)\le K_N\). Its next successor satisfies
\[
a(t+2)\le Q_N.
\]
The map \(t\mapsto t+2\) is injective. Hence
\[
\sum_x r_N(x)\le A_{N+2}(Q_N).
\tag{7}
\]
Also \(r_N(x)\le C_{N+2}(x)\). Splitting at \(Q=Q_N\),
\[
\begin{aligned}
W_N
&\le
\sum_{x\le Q}\frac{C_{N+2}(x)}x
+\frac1Q\sum_{x>Q}r_N(x)\\
&\le
\sum_{x\le Q}\frac{C_{N+2}(x)}x
+\frac{A_{N+2}(Q)}Q.
\end{aligned}
\tag{8}
\]
Partial summation and (4) give
\[
\sum_{x\le Q}\frac{C_{N+2}(x)}x
=
\frac{A_{N+2}(Q)}Q+
\int_1^Q\frac{A_{N+2}(t)}{t^2}\,dt
\ll_s (U_N+1)F_NQ^{s-1}.
\]
Thus
\[
W_N\ll_s (U_N+1)F_NQ^{s-1}
\le (U_N+1)^sN^{o(1)}.
\]
Apply Lemma 1. ∎

### General exponent formula

More generally, suppose
\[
A_N(X)\le U_N^aX^bN^{o(1)},\qquad
Q_N\le U_N^cN^{o(1)}.
\]
For \(b>1\), the same proof gives
\[
H_N\le U_N^{a+c(b-1)}N^{o(1)}.
\]
Therefore
\[
\boxed{
H_N\ge N^{\eta-o(1)}
\quad\Longrightarrow\quad
U_N\ge
N^{\,\eta/[a+c(b-1)]-o(1)}.
}
\tag{9}
\]
For \(b=1\), partial summation introduces only a logarithm, and the denominator is \(a\).

Compare this with the unweighted transfer:
\[
\boxed{
L_N\ge N^{\gamma-o(1)}
\quad\Longrightarrow\quad
U_N\ge N^{\,\gamma/(a+bc)-o(1)}.
}
\tag{10}
\]

In the requested case \(a=c=1\), occupancy exponent \(b=\sigma\ge1\) gives:

| Input | Resulting lower exponent for \(U_N\) |
|---|---:|
| Unweighted low-\(\Omega\) count \(N^{\gamma-o(1)}\) | \(\gamma/(1+\sigma)\) |
| Harmonic mass \(N^{\eta-o(1)}\) | \(\eta/\sigma\) |

In particular, the hypothetical bound
\[
A_N(X)\le U_NX^{1+o(1)}
\]
would give **\(U_N\ge N^{1/4-o(1)}\)** through the harmonic transfer, rather than the \(N^{1/8-o(1)}\) obtained by transferring the \(N^{1/4-o(1)}\) unweighted count.

The range qualification matters: the occupancy estimate must hold through \(Q_N=U_NN^{o(1)}\). An unspecified, smaller polynomial range does not suffice.

## 4. Applying the transfer under \(W_2\)

I record why the two inputs of Lemma 2 hold without assuming the desired stronger occupancy estimate.

### 4.1 Recovering the available uniform occupancy estimate

For every fixed \(s>\rho\), where \(\zeta(\rho)=2\), the established crossing argument gives
\[
\boxed{
A_N(X)\le (U_N+1)N^{o(1)}X^s
}
\tag{11}
\]
uniformly in \(X\).

The following derivation also specifies the uniformity needed here.

First, unconditional prime crossings give, with \(R=O(\log N)\),
\[
C_N(x)\le R\left(U_N+O(1)+
\sum_{\substack{d\mid x\\d<x}}C_N(d)\right).
\tag{12}
\]
An own prime crossing is charged to that prime’s first visit and hence to a subsequent \(3\); proper crossings are charged to proper-divisor events.

Define
\[
w_R(1)=1,\qquad
w_R(x)=1+R\sum_{\substack{d\mid x\\d<x}}w_R(d).
\]
Induction and expansion into ordered factor chains give
\[
w_R(x)\le(1+R)^{\Omega(x)}\Omega(x)!,
\]
and
\[
\sum_{x\ge1}\frac{w_R(x)}{x^z}
=
\frac{\zeta(z)}{1-R(\zeta(z)-1)}
\]
where the denominator is positive. Choosing \(z=O(\log\log N)\) yields
\[
A_N(X)
\le (U_N+1)
\exp\!\bigl(O((1+\log X)\log\log(N+3))\bigr).
\tag{13}
\]

Under saturation, prime avoidance outside \(S\), followed by induction on \(\Omega\), gives
\[
x\notin S,\quad \Omega(x)\le k
\quad\Longrightarrow\quad
\mu(x),\ \text{every successor of }x
\le \exp(O((k+1)^2)).
\tag{14}
\]
Indeed, prime inversion bounds a nonemitter’s count by
\[
C_N(x)\ll (P_N(x)+1)\log(P_N(x)+2).
\]
The complement of \(S\) is divisor-closed. If \(M_{k-1}\) bounds the preceding complexity levels, then
\[
P_N(x)\le2^kM_{k-1},
\]
and the resulting recursion has \(\log M_k=O(k^2)\).

Every occurrence counted in
\[
G_k(N)=\#\{t\le N:a(t)\notin S,\ \Omega(a(t))\le k\}
\]
has a successor bounded by the right side of (14). Applying (13) at that successor bound gives
\[
G_k(N)\le
(U_N+1)\exp(O((k+1)^2\log\log(N+3))).
\tag{15}
\]
Thus, for the cutoff \(K_N=O(\log\log N)\) in Lemma 1,
\[
G_{K_N}(N+O(1))\le(U_N+1)N^{o(1)}.
\tag{16}
\]

The set
\[
\Phi_N=\{x\notin S:\Omega(x)\le K_N\}
\]
has initial-segment density at least any fixed \(\delta<1/2\), with a bounded additive error. Crossing its levels gives
\[
C_N(x)\le \kappa\sum_{\substack{d\mid x\\d<x}}C_N(d)+B_N,
\qquad
\kappa=\frac{1-\delta}{\delta},
\]
where
\[
B_N\le(U_N+1)N^{o(1)}.
\]
For its constant-coefficient envelope,
\[
\sum_{x\ge1}\frac{w_\kappa(x)}{x^s}
=
\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
\]
Given \(s>\rho\), choose \(\delta<1/2\) sufficiently close to \(1/2\) that the denominator is positive. This proves (11).

The same pointwise envelope gives, for \(\Omega(x)\le K_N\),
\[
L_N(x)\le
(U_N+1)N^{o(1)}
(1+\kappa)^{K_N}K_N!
=(U_N+1)N^{o(1)}.
\tag{17}
\]
This is the successor bound required in Lemma 2.

There is no circular use of the new lower bound in this preparation.

### 4.2 Harmonic lower bound

For clarity, the harmonic lemma can be reproved briefly.

Consider \(N\) transitions, let \(h(d)\) be their source counts, and put
\[
H=\sum_d\frac{h(d)}d,\qquad
M=\max\{\text{source and target values}\},\qquad
T=\max\{\tau(\text{source})\}.
\]

For \(R>0\), call \(d\) heavy if \(h(d)>R/T\). A target exceeding \(R\) must have a predecessor divisible by a heavy \(d\). The possible predecessor set \(\mathcal B\) satisfies
\[
|\mathcal B|
\le\sum_{d\text{ heavy}}\left\lfloor\frac Md\right\rfloor
\le\frac{MTH}{R}.
\]
At most \(RH\) source positions have value at most \(R\). Apart from bounded endpoint exceptions, at least \(N-2RH\) consecutive pairs therefore have both entries in \(\mathcal B\). Pair injectivity gives
\[
N-O(1)\le2RH+\left(\frac{MTH}{R}\right)^2.
\]
Choosing \(R=(MT)^{2/3}H^{1/3}\) yields
\[
H\ge 3^{-3/4}\frac{(N-O(1))^{3/4}}{\sqrt{MT}}.
\tag{18}
\]
Since \(M\le N+O(1)\) and \(T=N^{o(1)}\),
\[
\boxed{H_N\ge N^{1/4-o(1)}.}
\tag{19}
\]

The divisor estimate costs no fixed power: for every \(\epsilon>0\), the inequalities \(a+1\le2^a\le p^{\epsilon a}\) handle sufficiently large primes, and the finitely many remaining primes contribute a fixed multiplicative constant.

### 4.3 Improved exponent and full occupancy consequence

Apply Lemma 2 using (11) and (17). For every fixed \(s>\rho\),
\[
H_N\le(U_N+1)^sN^{o(1)}.
\]
Combining with (19),
\[
U_N\ge N^{1/(4s)-o(1)}.
\]
Letting \(s\downarrow\rho\) proves
\[
\boxed{
U_N\ge N^{1/(4\rho)-o(1)}.
}
\tag{20}
\]

As usual, this means that every fixed exponent below \(1/(4\rho)\) holds eventually; no uniform constant at the Dirichlet-series pole is asserted.

The positive power bound also allows \(N^{o(1)}\) factors to be absorbed into \(U_N^{o(1)}\), giving
\[
\boxed{H_N\le U_N^{\rho+o(1)}.}
\tag{21}
\]

Since \(A_N(X)\le XH_N\), there is a further full-occupancy improvement:
\[
\boxed{
A_N(X)\le N^{o(1)}
\min\{U_NX^s,\ U_N^sX\}
\qquad(s>\rho).
}
\tag{22}
\]
The trivial bound \(A_N(X)\le N\) can also be imposed.

The second bound improves the first when \(X\) is larger than \(U_N\). At the crucial scale \(X\asymp U_N\), both still have size \(U_N^{s+1}N^{o(1)}\). Thus (22) does **not** prove \(U_NX^{1+o(1)}\): it trades the extra power of \(X\) for an extra power of \(U_N\).

### 4.4 Stronger source-complexity restrictions

The elementary estimate
\[
\zeta(7/4)
\le \sum_{n=1}^{5}n^{-7/4}+\int_5^\infty t^{-7/4}\,dt
<1+\frac3{10}+\frac3{20}+\frac9{100}+\frac3{50}+\frac25
=2
\]
shows that \(\rho<7/4\). Hence
\[
\frac1{4\rho}>\frac17.
\]

Choose \(a>1/7\) below the exponent in (20), so \(U_t\ge t^a\) eventually.

At a late fresh-composite predecessor \(x=a(t)\) of \(3\), every prime factor exceeds \(U_t+2\). If \(\Omega(x)\ge7\), then
\[
t+O(1)\ge x>(U_t+2)^7\ge t^{7a},
\]
a contradiction. Therefore
\[
\boxed{2\le\Omega(x)\le6.}
\tag{23}
\]

A late composite predecessor of \(4\) has proper nontrivial divisor-count sum \(0\) or \(1\). Every prime below \(V_t-O(1)\) has already appeared twice, so none can divide this composite. Since \(V_t\sim\sqrt{U_t}\), fourteen prime factors would again give
\[
x\ge t^{7a-o(1)}>t+O(1).
\]
Including prime predecessors,
\[
\boxed{\Omega(a(t))\le13
\quad\text{at every sufficiently late transition }a(t)\to4.}
\tag{24}
\]

## 5. Actual divisor budgets and fixed-value occupancy

### 5.1 Exact finite prime-budget bound

Choose a fixed \(q_0\ge5\) beyond the exceptional primes in \(W_2\).

For \(x\notin\{3,4\}\),
\[
\pi_{q_0}(L_N(x))
=
\#\{6\le t\le N:
3\le a(t)<x,\ a(t)\mid x,\ L_t(x)>q_0\text{ prime}\}.
\tag{25}
\]
In particular,
\[
\pi(L_N(x))\le P_N(x)+\pi(q_0).
\]
If \(p_j\) denotes the \(j\)-th prime, then
\[
\boxed{
C_N(x)\le
p_{P_N(x)+\pi(q_0)+1}-1-b_x-P_N(x).
}
\tag{26}
\]

This retains coefficient \(1\) for each actual proper divisor. It also retains the subtraction of the proper-event budget after prime inversion.

Given only the proper-event budget and the prohibition on own prime crossings, the bound is sharp: assign the prime levels above \(q_0\) to proper events and all remaining levels to own events, stopping immediately before the next prohibited prime. This is a **single-counter relaxation**, not a trajectory of A384336.

The asymptotic input \(p_m\sim m\log m\) is the standard prime-number-theorem consequence recorded in [NIST DLMF §27.12](https://dlmf.nist.gov/27.12).

### 5.2 Leading coefficients along the actual divisor lattice

Let
\[
\mathfrak m(n)=\frac{\Omega(n)!}{\prod_p v_p(n)!},
\qquad \mathfrak m(1)=1.
\]
This counts orderings of the prime multiset of \(n\).

For every fixed \(x\), the following upper bounds hold under \(W_2\):
\[
\boxed{
3\mid x
\quad\Longrightarrow\quad
C_N(x)\le
\bigl(\mathfrak m(x/3)+o(1)\bigr)
U_N(\log U_N)^{\Omega(x)-1},
}
\tag{27}
\]
and
\[
\boxed{
4\mid x,\ 3\nmid x
\quad\Longrightarrow\quad
C_N(x)\le
\bigl(\mathfrak m(x/4)+o(1)\bigr)
V_N(\log V_N)^{\Omega(x)-2}.
}
\tag{28}
\]

These are upper bounds; no matching asymptotic is claimed.

**Proof.** Induct on \(\Omega(x)\). The emitter cases are exact.

For \(3\mid x\), proper divisors outside \(S\) contribute bounded counts. Proper divisors divisible by \(4\) but not \(3\) contribute only \(V\) times fixed powers of \(\log V\), which is negligible compared with \(U\) times any fixed nonnegative power of \(\log U\).

Among the divisors divisible by \(3\), only those with \(\Omega(d)=\Omega(x)-1\) contribute to the highest logarithmic degree. Their leading coefficients sum to
\[
\sum_{p\mid x/3}\mathfrak m\bigl((x/3)/p\bigr)
=\mathfrak m(x/3).
\]
Applying (26) adds one power of \(\log U\), proving (27).

If \(4\mid x\) and \(3\nmid x\), all divisors also avoid \(3\). The same induction starts at \(4\) and proves (28). ∎

Here are explicit instances. Write \(W_d=C_N(d)\), \(\ell=\log U\), and \(v=\log V\).

| \(x\) | Exact \(P_N(x)\) | Proved upper bound for \(C_N(x)\) |
|---:|---|---|
| \(6\) | \(U\) | \((1+o(1))U\ell\) |
| \(8\) | \(V\) | \((1+o(1))Vv\) |
| \(9\) | \(U\) | \((1+o(1))U\ell\) |
| \(12\) | \(U+V+W_6\) | \((1+o(1))U\ell^2\) |
| \(16\) | \(V+W_8\) | \((1+o(1))Vv^2\) |
| \(18\) | \(U+W_6+W_9\) | \((2+o(1))U\ell^2\) |
| \(24\) | \(U+V+W_6+W_8+W_{12}\) | \((1+o(1))U\ell^3\) |
| \(27\) | \(U+W_9\) | \((1+o(1))U\ell^2\) |
| \(36\) | \(U+V+W_6+W_9+W_{12}+W_{18}\) | \((3+o(1))U\ell^3\) |

No recurrence of \(12\), or of every divisor in the table, is assumed.

The supplied \(2p\) classification also gives
\[
C_N(6)\ge\left(\frac12+o(1)\right)\frac{U_N}{\log U_N},
\qquad
C_N(8)\ge\left(\frac12+o(1)\right)\frac{V_N}{\log V_N}.
\tag{29}
\]
Indeed, first visits to \(2p\) delivered through the \(3\)-frontier supply \(6\), while second visits delivered through the \(4\)-frontier supply \(8\). Bounded endpoint shifts affect only \(O(1)\) events.

Thus the available upper and lower bounds for these two values still differ by approximately two logarithmic powers. No comparable lower rate for \(9\) is proved here.

### 5.3 What can be summed uniformly

The divisor induction, retaining the uniform outside-\(S\) bound, gives for \(\Omega(x)\le k\):
\[
C_N(x)\le
\begin{cases}
(U_N+1)\exp(O(k^2+k\log\log(N+3)+k\log(k+2))),&3\mid x,\\
(V_N+1)\exp(O(k^2+k\log\log(N+3)+k\log(k+2))),&4\mid x,\ 3\nmid x,\\
\exp(O((k+1)^2)),&x\notin S.
\end{cases}
\tag{30}
\]
One obtains this by using the coefficient \(O(\log N)\) in prime inversion, bounding the outside-\(S\) leaves by \(\exp(O(k^2))\), and expanding the remaining divisor chains.

Consequently, for \(K_N=O(\log\log N)\),
\[
\boxed{
\sum_{\substack{x\le X\\\Omega(x)\le K_N}}C_N(x)
\le (U_N+1)XN^{o(1)}.
}
\tag{31}
\]

This is **restricted occupancy**, not the requested full occupancy. It cannot replace \(A_N(X)\) in (8): \(r_N(x)\) restricts the complexity of the **successor**, whereas its predecessor \(x\) may have arbitrarily large \(\Omega\).

The unconditional envelope also shows that
\[
X=\exp\!\left(o\!\left(\frac{\log N}{\log\log N}\right)\right)
\quad\Longrightarrow\quad
A_N(X)\le(U_N+1)N^{o(1)}.
\tag{32}
\]
Indeed, every \(x\le X\) then has sufficiently small \(\Omega(x)\) for the logarithmic-coefficient chain bound to be subpower in \(N\).

Neither (31) nor (32) supplies the desired estimate for all values through \(X=N^\beta\).

### 5.4 Why deleting nonrecurring divisors does not remove the envelope obstruction

Even chains starting only at emitter \(3\) retain the ordered-factorization kernel.

Define
\[
q_\kappa(1)=1,\qquad
q_\kappa(n)=\kappa\sum_{\substack{d\mid n\\d<n}}q_\kappa(d).
\]
Every chain \(3d\mid3n\) remains entirely inside \(S\), and
\[
\sum_{n\ge1}\frac{q_\kappa(n)}{n^s}
=
\frac1{1-\kappa(\zeta(s)-1)}.
\tag{33}
\]
This follows by summing the nonnegative series over ordered factorizations.

Thus restricting the coarse recursion to multiples of a genuine emitter does not, by itself, lower its abscissa. This is a limitation of that recursion, **not** a lower bound for actual occupancy and not a countermodel to \(W_2\).

The new weighted transfer avoids one loss after the occupancy estimate; it does not prove that the remaining envelope exponent describes the real sequence.

## 6. Where harmonic mass can sit, and what pair injectivity still loses

### 6.1 Harmonic classes

The emitters contribute exactly
\[
\frac U3+\frac V4.
\]

After separating the recurring prime \(3\), all remaining prime contributions satisfy
\[
\sum_{\substack{p\text{ prime}\\p\ne3}}\frac{C_N(p)}p
\le2\sum_{p\le N}\frac1p+O(1)
=O(\log\log N).
\tag{34}
\]
The \(O(1)\) absorbs finitely many exceptional primes and their finite lifetime multiplicities.

For fixed \(k\), outside-\(S\) values satisfy
\[
\sum_{\substack{x\notin S\\\Omega(x)\le k}}\frac{C_N(x)}x
\ll_k(1+\log\log N)^k.
\tag{35}
\]
To see this, use the lifetime bound and dominate the reciprocal sum over \(\Omega(x)=j\) by the sum over ordered \(j\)-tuples of primes:
\[
\sum_{\substack{x\le N\\\Omega(x)=j}}\frac1x
\le\left(\sum_{p\le N}\frac1p\right)^j.
\]

For a growing cutoff \(K_N=O(\log\log N)\), (30) similarly gives
\[
\boxed{
\sum_{\Omega(x)\le K_N}\frac{C_N(x)}x
\le U_NN^{o(1)}.
}
\tag{36}
\]
The outside-\(S\) part alone is \(N^{o(1)}\).

Therefore, if along some horizons
\[
U_N\le N^{1/4-\epsilon},
\]
then (19) and (36) force
\[
\boxed{
\sum_{\Omega(x)>K_N}\frac{C_N(x)}x
\ge N^{1/4-o(1)}.
}
\tag{37}
\]
The missing harmonic mass is allowed to move to the growing-complexity class. The bounds do not force it onto finitely many small values of \(S\).

A dyadic pigeonhole argument only supplies some scale \(Y\) with
\[
\sum_{Y<x\le2Y}\frac{C_N(x)}x
\ge N^{1/4-o(1)},
\]
and hence occupancy at least \(YN^{1/4-o(1)}\). It implies \(Y\le N^{3/4+o(1)}\), not that \(Y\) is fixed or subpower.

### 6.2 An actual-counter refinement of pair capacity

For the heavy-divisor cover \(\mathcal B\), every observed transition \(x\to y\) satisfies
\[
y=L_t(x)\le L_N(x).
\]
Thus, allowing bounded initialization exceptions,
\[
\#\{\text{transitions inside }\mathcal B\}
\le
\sum_{x\in\mathcal B}
\#\bigl(\mathcal B\cap[1,L_N(x)]\bigr).
\tag{38}
\]
This improves the raw bound \(|\mathcal B|^2\), sometimes substantially numerically.

But the identity is \(y=L_t(x)\), with a changing time index. It is **not** a static rule giving one possible target per source value.

There is also a precise limitation to using only pair injectivity and increasing own outputs. In the relaxed system
\[
z_{t+1}=\#\{j\le t:z_j=z_t\},
\]
start at \(z_0=b\), and stop before the first output exceeding \(b\). The walk uses all \(b^2\) directed pairs in \(\{1,\ldots,b\}^2\), exactly once.

**Proof.** Each vertex outputs \(1,2,\ldots\) in order, so directed pairs never repeat. At stopping, let \(x\) be the current vertex. Its completed outdegree is \(b\). Flow balance gives
\[
\operatorname{indeg}(x)
=\operatorname{outdeg}(x)+1-\mathbf1_{x=b}.
\]
Every indegree is at most \(b\), so \(x=b\). Its indegree is then \(b\), meaning every vertex has output \(b\). Since outputs are increasing, every vertex has already output all of \(1,\ldots,b\). ∎

This relaxed system omits proper-divisor contributions and does not satisfy \(W_2\). It proves only that increasing, count-determined outputs and pair injectivity do not by themselves improve quadratic pair capacity.

I obtain no uniform estimate from (38) strong enough to replace the harmonic exponent \(1/4\) by \(1/2\).

### 6.3 What a square-root harmonic bound would imply

With current occupancy exponent \(\rho\), even
\[
H_N\ge N^{1/2-o(1)}
\]
would give only
\[
U_N\ge N^{1/(2\rho)-o(1)}
=N^{0.2892435129\ldots-o(1)}.
\]
A square-root harmonic bound becomes a square-root \(U\)-bound only if the occupancy exponent is also reduced to \(1\).

Moreover,
\[
U_N\ge N^{1/2-o(1)}
\]
alone would not contradict
\[
U_N\le\sqrt N(1+O(1/\log N)).
\]
For example, \(\sqrt N/(\log N)^{100}\) satisfies both exponent statements. A contradiction at the boundary requires quantitative constants or lower-order information not obtained here.

## 7. The parent’s saturated \(W_4\) world

The weighted extraction lemma also applies to
\[
F(t+1)=\sum_{d\mid F(t)}D_t(d).
\]
After its seed counts stabilize, the counter base is \(2+\mathbf1_{2\mid x}\). The proof of Lemma 1 changes only its bounded additive constant. Pair injectivity and the harmonic lower bound apply as before.

Let the saturated emitter set be
\[
\{3,4,5,e\}.
\]
Its complement density is
\[
\delta_e=
\begin{cases}
\displaystyle\frac25-\frac{2}{5e},&e\text{ odd},\\[5pt]
\displaystyle\frac25-\frac{4}{15e},&e\text{ even}.
\end{cases}
\tag{39}
\]
Indeed, \(e\) has no recurring proper divisor, so it is divisible by none of \(3,4,5\). If odd, it is coprime to \(60\); if even, its \(2\)-adic valuation is exactly one. Counting its multiples that avoid \(3,4,5\) gives (39).

Set
\[
\kappa_e=\frac{1-\delta_e}{\delta_e},
\qquad
\kappa_e(\zeta(\rho_e)-1)=1.
\]
The outside-emitter-multiples lifetime argument and the rare-set preparation in §4 give, for every \(s>\rho_e\),
\[
A_N(X)\le(U_N+1)N^{o(1)}X^s,
\qquad
Q_N\le(U_N+1)N^{o(1)}.
\]
The required control by \(U_N=D_N(3)\) also follows from the unconditional fixed-value crossing bounds for the finitely many emitters.

Therefore
\[
\boxed{
U_N\ge N^{1/(4\rho_e)-o(1)}
}
\tag{40}
\]
in the saturated parent world.

Using the worst-case densities gives:

| World | Density lower bound | Root | New lower exponent |
|---|---:|---:|---:|
| Saturated \(W_4\) | \(12/35\) | \(2.15289474468751\ldots\) | \(0.116122722960284\ldots\) |
| Saturated \(W_4\), \(e\ge11\) | \(4/11\) | \(2.08555130217222\ldots\) | \(0.119872380861411\ldots\) |

These improve the respective ANS-018 exponents \(0.07929221\ldots\) and \(0.08102279\ldots\). They neither contradict the available upper bound for \(U_N\) nor provide the missing lower bound for \(D_N(e)\).

## 8. Numerical audit and measured slack

**Numerical only.** The independent program `occupancy_audit.py` generated the first \(20{,}001\) terms and used \(20{,}000\) source positions.

A separate implementation of the literal eligible-history definition agreed for the first \(1{,}001\) terms.

| Verification | Executed range |
|---|---:|
| Literal definition versus divisor-counter generator | \(1{,}001\) terms |
| Pair injectivity after the seed exception | \(19{,}999\) transitions |
| Exact decomposition of prime crossings into proper and own crossings | \(2{,}519{,}370\) assertions: \(3\le x\le128,\ 6\le N\le20000\) |
| Weighted extraction inequality | Cutoffs \(K=2,\ldots,9\) |
| Heavy-cover and final-counter pair-capacity inequalities | Seven thresholds |
| Relaxed quadratic-capacity walk | \(b=2,3,5,10,20\) |

All assertions passed in the final run.

The actual prefix has
\[
U=233,\qquad V=187,\qquad M=2703,\qquad T=36,
\]
\[
H=495.0046772804812.
\]

This prefix is **not a \(W_2\) simulation**. In particular, the many own prime outputs below must be retained in unconditional numerical comparisons.

### Local crossing slack

For each displayed source, the numerical inversion bound retains the measured own-prime count:
\[
C_N(x)\le
p_{P_N(x)+E_N(x)+\pi(b_x)+1}-1-b_x-P_N(x),
\]
where \(E_N(x)\) counts own prime outputs.

| \(x\) | Actual count | Proper-event budget | Proper prime crossings | Own prime crossings | Inversion bound / actual count |
|---:|---:|---:|---:|---:|---:|
| \(6\) | 172 | 233 | 41 | 37 | 8.81 |
| \(8\) | 151 | 187 | 43 | 23 | 7.36 |
| \(9\) | 145 | 233 | 42 | 32 | 10.16 |
| \(12\) | 131 | 592 | 106 | 21 | 30.15 |
| \(36\) | 75 | 974 | 162 | 13 | 91.33 |

The replacement of actual prime-crossing events by all proper-divisor events is already substantially lossy before iterating along the divisor lattice.

### Actual small-value occupancy

| \(X\) | \(A_N(X)\) | \(A_N(X)/(UX)\) |
|---:|---:|---:|
| 10 | 1,370 | 0.5880 |
| 100 | 6,940 | 0.2979 |
| 233 | 11,644 | 0.2145 |
| 1,000 | 19,181 | 0.0823 |

These finite observations are consistent with inexpensive actual occupancy, but do not establish a uniform asymptotic estimate.

The harmonic contributions were:

| Class | Harmonic contribution |
|---|---:|
| Emitters \(3,4\) | 124.4167 |
| Other values in \(S\) | 174.4350 |
| Values outside \(S\), including the seeds | 196.1530 |

### Weighted-transfer slack

For \(K=7\), the computed maximal initial-segment high-\(\Omega\) proportion was
\[
0.0210849436\ldots,
\]
and its product with \(\mathfrak h_{20000}\) was \(0.22098556\ldots<1/4\). Thus this finite cutoff satisfies the absorption requirement of Lemma 1.

The measured quantities were
\[
W=489.83643746\ldots,\qquad Q=2646.
\]
The right side of the split bound (8) was
\[
502.56326424\ldots,
\]
only \(1.0260\) times \(W\). The weighted split itself was relatively tight in this experiment.

### Pair-capacity slack

At \(R=800\):

| Quantity | Value |
|---|---:|
| Actual heavy-multiple union size | 2,215 |
| Harmonic cover bound \(MTH/R\) | 60,209.89 |
| Observed transitions inside the union | 17,590 |
| Raw capacity \(|\mathcal B|^2\) | 4,906,225 |
| Final-counter capacity from (38) | 1,171,666 |

The raw capacity exceeds the observed count by a factor \(278.92\); using actual final counters reduces that to \(66.61\). The harmonic cover itself loses a factor \(27.18\).

Among these measured steps, pair capacity is considerably looser than the weighted split. This is finite-prefix evidence, not a proof that its asymptotic exponent can be improved.

The referee also wrote these programs and results (not included here):

- `occupancy_audit.py`
- `occupancy_audit_results.json`
- `exponent_constants.py`
- `exponent_constants_results.json`

## 9. Referee verdicts and exact remaining gaps

| Location or proposed inference | Verdict | Explanation |
|---|---|---|
| ANS-015, lines 106–130: exact proper prime-crossing identity | **CORRECT** | Reproved in (25); inversion gives the explicit finite bound (26). |
| ANS-015, lines 138–150: budgets for \(6,8,9,12\) | **CORRECT** | Their coefficients are retained. The leading coefficient for the \(12\) upper bound can be made \(1\). |
| ANS-015, lines 160–192: exact emitter-clock identities | **CORRECT** | They still contain evolving shifts such as \(C_{t_k}(6)\); the emitter clock does not determine which shifted levels are prime. |
| ANS-018, lines 194–206: harmonic extraction followed by an unweighted count | **CORRECT BUT LOSSY** | Keep the reciprocal predecessor weight. Lemmas 1–2 remove one power of \(U\) from the subsequent transfer. |
| ANS-018, lines 366–370: \(L_N\le U_N^{s+1}N^{o(1)}\) | **CORRECT** | It remains an unweighted bound. It does not prevent the stronger estimate \(H_N\le U_N^sN^{o(1)}\). |
| The request: fixed-value \(U\)-polylog bounds imply polynomial-range \(UX^{1+o(1)}\) occupancy | **GAP; unresolved** | The dependence on divisor depth is not uniform over all \(x\le N^\beta\). Equations (27)–(32) state the ranges actually proved. |
| The request: bounded-complexity classes leave harmonic mass on a few small values of \(S\) | **GAP; unresolved** | The growing-complexity harmonic remainder can carry the missing mass; (37) quantifies this alternative. |
| The request: \(y=L(x)\) makes pair capacity essentially linear | **GAP** | The actual identity is \(y=L_t(x)\). Equation (38) is valid, but no sufficient uniform bound for its right side is obtained. |
| The request: compare constants at exponent \(1/2\) | **NOT REACHED** | The new exponent is \(0.144621756\ldots\). Even a future \(N^{1/2-o(1)}\) lower bound would need finer information for a contradiction. |

### Search scope and execution record

The prescribed system clock was read at **2026-12-05 23:08:41 JST** before the external checks and at **2026-12-05 23:15:55 JST** after the final numerical verification.

The bounded external search included:

- OEIS A384336, whose definition was accessible;
- separate arXiv-indexed searches for `"A384336"` and `"A124056"`;
- indexed searches for both identifiers in `the-omega-institute/trureturing`;
- indexed searches for both identifiers in `lefttosolve2/open-math-agents/pull`;
- the standard prime asymptotics in NIST DLMF.

The focused arXiv and GitHub-indexed searches returned no matching results. These searches do not establish absence of prior work; **no priority claim is made**.

**The proved advance is the weighted transfer and the conditional exponent \(1/(4\rho)\). The requested contradiction remains unresolved: neither full \(U_NX^{1+o(1)}\) occupancy nor a sufficient strengthening of the harmonic lower bound has been established.**