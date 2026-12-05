> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. **It has not been refereed.** Line references to the request
> and to earlier reports refer to their first versions. References to the request are replaced by short
> descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-017B: Global counter accounting and the remaining rate obstruction

**Main target unresolved.** I do not obtain a power-law lower bound for \(U_N\), the slowest emitter, or prime completions that contradicts either counter-world. Thus this report does not prove recurrence of \(7\) in A124056 or recurrence of \(5\) in A384336.

The investigation does give the following **proved** results:

1. Exact accounting of all nonemitter counters, including the additional prime-output budget in the unsaturated parent world.
2. An improved uniform multiplicity estimate:
   \[
   D_N(x)\le (U_N+3)
   \exp\!\left(O\!\left((\Omega(x)+1)
   [\log\log(N+3)+\log(\Omega(x)+2)]\right)\right).
   \]
   This replaces the quadratic dependence on \(\Omega(x)\) in ANS-016.
3. In either saturated counter-world, an improved lifetime bound outside the emitter multiples:
   \[
   \mu(x)\le \exp\!\bigl(O((\Omega(x)+1)\log(\Omega(x)+2))\bigr).
   \]
4. Consequently, under \(W_2\), writing \(S=3\mathbb N\cup4\mathbb N\),
   \[
   \#\{t\le N:a(t)\notin S,\ \Omega(a(t))\le k\}
   \le C(U_N+1)
   \exp\!\bigl(C(k+1)\log(k+2)\log\log(N+3)\bigr).
   \]
5. Global counting forces a moving value \(d_N\le\sqrt N+O(1)\) with at least \(N^{1/2-o(1)}\) visits. The unresolved step is transferring this bound to an emitter.
6. A precise version of the proposed bootstrap: if \(U_N\le N^\theta\), \(\theta<1/2\), then at least \((1/2-o(1))N\) terms must have
   \[
   \Omega\gg_\theta \frac{\log N}{\log\log N}.
   \]
   This is a necessary consequence of slow growth, not a contradiction.

No novelty claim is made for these refinements.

## 1. Definitions and corrections to the request

For the parent sequence, use
\[
F(0)=1,\qquad
F(n+1)=\sum_{d\mid F(n)}D_n(d),
\]
where
\[
D_N(x)=\#\{0\le t\le N:F(t)=x\},\qquad U_N=D_N(3).
\]

For the lagged sequence,
\[
a(1)=1,\quad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2).
\]

The initial counts stabilize at
\[
(\mu(1),\mu(2))=
\begin{cases}
(2,1),&\text{parent},\\
(3,2),&\text{lagged}.
\end{cases}
\]

An emitter is a recurring value with no recurring proper divisor. Write
\[
\mathcal E=\{\text{emitters}\},\qquad
S_{\mathcal E}=\bigcup_{e\in\mathcal E}e\mathbb N.
\]

The parent counter-world relevant to recurrence of \(7\) includes the assumption \(\mu(7)<\infty\). Its emitter set is
\[
\{3,4,5\}\quad\text{or}\quad\{3,4,5,e\}.
\]
In the second case it is saturated under \(W_4\). The lagged \(W_2\) world is saturated, with emitters \(\{3,4\}\).

Two corrections matter.

- **the request: GAP.** “Only emitters cross large prime levels at own events” requires saturation. With three parent emitters under \(W_4\), one nonemitter occurrence per sufficiently large prime remains possible.
- **the request: WRONG literally, repairable.** “Every value occurs infinitely often” must mean every value at least \(3\). The values \(1,2\) have the finite lifetime counts displayed above.

The previously established occurrence, emitter, crossing, and counter-world theorems are inputs here. The arguments below prove the refinements from those inputs.

## 2. Exact accounting over all counters

For this section, write \(z_t\) for either sequence, using zero-based indexing for both. Put \(\delta=0\) for the parent and \(\delta=1\) for the lagged sequence. Away from the prescribed initial lagged transition,
\[
z_{t+1}=K_t(z_t),\qquad
K_t(x)=\sum_{d\mid x}D_t(d)-\delta.
\]

Choose \(T\) after the last occurrences of \(1,2\), and after the proper-divisor counts of all emitters have stabilized. For \(N>T\), define
\[
h(x)=D_N(x)-D_T(x),\qquad
P(x)=\sum_{\substack{d\mid x\\3\le d<x}}h(d).
\]
Then
\[
K_N(x)-K_T(x)=h(x)+P(x).
\tag{2.1}
\]

Each level in
\[
J_x=(K_T(x),K_N(x)]\cap\mathbb Z
\]
is crossed exactly once.

For a set \(\Phi\) of possible output values, let
\[
X_\Phi(x)=
\#\{T<t\le N:z_t=x,\ z_{t+1}\in\Phi\}.
\]
Partitioning crossings into own and proper events gives
\[
|\Phi\cap J_x|
=
X_\Phi(x)+
\#\{\text{proper crossings of levels in }\Phi\}.
\tag{2.2}
\]
In particular,
\[
|\Phi\cap J_x|\le X_\Phi(x)+P(x).
\tag{2.3}
\]

These are exact finite identities and inequalities.

### 2.1 Saturated and unsaturated prime accounting

Choose \(Q\) beyond the finite exceptional primes, and let
\[
\pi_Q(y)=\#\{q:Q<q\le y,\ q\text{ prime}\}.
\]

In a saturated world, a nonemitter cannot output a prime above \(Q\). Hence, for every \(x\notin\mathcal E\),
\[
\pi_Q(K_N(x))-\pi_Q(K_T(x))
=
\#\{\text{proper prime-level crossings of }x\}.
\tag{2.4}
\]

In the parent world with only three emitters, the correct identity includes an own-prime term:
\[
\pi_Q(K_N(x))-\pi_Q(K_T(x))
=
\#\{\text{proper prime-level crossings}\}+L_{T,N}(x),
\tag{2.5}
\]
where \(L_{T,N}(x)\) counts own outputs that are primes above \(Q\).

Moreover,
\[
\boxed{\sum_{x\notin\mathcal E}L_{T,N}(x)\le U_{N+2}.}
\tag{2.6}
\]

**Proof.** Three emitter deliveries leave at most one nonemitter delivery for each sufficiently large prime. Thus the events counted on the left output distinct primes. Each such prime has appeared by \(N+1\), and its first occurrence produces a distinct \(3\) by \(N+2\). ∎

The right side of (2.6) is cumulative. It cannot generally be replaced by the number of threes in the same window: a prime’s first occurrence may precede the window.

### 2.2 Summing proper events counts incidences

For every integer \(W\ge3\),
\[
\boxed{
\sum_{x=3}^{W}P(x)
=
\sum_{d=3}^{W}h(d)
\left(\left\lfloor\frac Wd\right\rfloor-1\right).
}
\tag{2.7}
\]

**Proof.** A visit to \(d\) is a proper event for exactly
\[
2d,3d,\ldots,\left\lfloor W/d\right\rfloor d.
\]
Interchange the finite sums. ∎

Our choice of \(T\) gives \(P(e)=0\) for every emitter. Therefore excluding emitter counters from the left of (2.7) leaves it unchanged.

If \(W\) bounds all terms in the window, the total own-event count is
\[
\sum_xh(x)=N-T.
\tag{2.8}
\]
But one visit to \(3\) contributes about \(W/3\) proper events to (2.7).

**Exact failing line of the direct global argument:** replacing
\[
\sum_{x\notin\mathcal E}P(x)
\]
by \(O(N-T)\), or by a quantity comparable to the emitter counts, is unjustified. The exact replacement is (2.7).

This does not rule out a more selective global argument. It identifies the multiplicity that such an argument must control.

## 3. Improving the uniform multiplicity estimate

### Proposition 3.1 — PROVED

For the parent sequence, there is an absolute constant \(C\) such that, with
\[
B_N=U_N+3,\qquad R_N=C\log(N+3)\ge1,
\]
and \(k=\Omega(x)\),
\[
\boxed{
D_N(x)\le B_N[R_N(k+1)]^{k+1}.
}
\tag{3.1}
\]
Consequently,
\[
\boxed{
A_N(x):=\sum_{d\mid x}D_N(d)
\le 2^k B_N[R_N(k+1)]^{k+1}.
}
\tag{3.2}
\]

Under lagged \(W_2\), the same conclusions hold with constants depending on the counter-world and \(B_N=C_0(U_N+1)\).

**Proof.** The parent crossing inequality gives, after increasing \(C\),
\[
D_N(x)\le R_N\left(B_N+\sum_{\substack{d\mid x\\d<x}}D_N(d)\right).
\tag{3.3}
\]
This is ANS-016, lines 528–532.

Let \(c_j(x)\) count strict divisor chains
\[
x=d_0>d_1>\cdots>d_j\ge1,\qquad d_i\mid d_{i-1},
\]
with \(c_0(x)=1\). Such a chain corresponds to an ordered factorization
\[
x=b_1\cdots b_jd_j,\qquad b_i\ge2.
\]

Label the \(k\) prime factors of \(x\), counting multiplicity. Assigning them to \(j+1\) boxes represents every such factorization, so
\[
c_j(x)\le(j+1)^k,\qquad c_j(x)=0\quad(j>k).
\tag{3.4}
\]

Define
\[
g(x)=\sum_{j=0}^{k}R_N^j c_j(x).
\]
The chain recursion gives
\[
g(x)=1+R_N\sum_{\substack{d\mid x\\d<x}}g(d).
\]
Induction in (3.3), including \(D_N(1)\le B_N\), yields
\[
D_N(x)\le B_NR_Ng(x).
\]
Using (3.4),
\[
g(x)\le(k+1)R_N^k(k+1)^k,
\]
which proves (3.1).

Every divisor of \(x\) has at most \(k\) prime factors, and \(\tau(x)\le2^k\). Summing (3.1) proves (3.2).

Under \(W_2\), the saturated crossing inequality gives
\[
C_N(x)\le R_N\left(1+
\sum_{\substack{d\mid x\\3\le d<x}}C_N(d)\right)
\quad(x\notin\{3,4\}).
\]
The emitter counts and initial counts are bounded by \(C_0(U_N+1)\), because \(V_N=O(U_N+1)\). The same induction applies, treating emitters as base cases. ∎

Thus, uniformly for \(\Omega(x)\le K\),
\[
D_N(x),A_N(x)
\le (U_N+3)
\exp\!\left(
O((K+1)[\log\log(N+3)+\log(K+2)])
\right).
\tag{3.5}
\]

In particular, the factor multiplying \(U_N+3\) is \(N^{o(1)}\) whenever
\[
K=o\!\left(\frac{\log N}{\log\log N}\right).
\tag{3.6}
\]

This enlarges the uniform range in ANS-016, lines 552–563. The discarded information in its earlier induction was the distribution of proper divisors among their different \(\Omega\)-levels.

## 4. Improved lifetime and aggregate bounds in saturated worlds

Assume saturation and put \(S=S_{\mathcal E}\). Its complement is divisor-closed.

### Proposition 4.1 — PROVED

There is a constant \(B\), depending only on the counter-world, such that
\[
\boxed{
x\notin S,\quad \Omega(x)=k
\quad\Longrightarrow\quad
\mu(x)\le B^{k+1}(k!)^3.
}
\tag{4.1}
\]
Every occurrence of such an \(x\), apart from fixed initial exceptions, has successor at most \(R_k\), where
\[
\boxed{\log R_k=O((k+1)\log(k+2)).}
\tag{4.2}
\]

**Proof.** Saturated prime avoidance and inversion of the prime-counting lower bound give a uniform constant \(A\) such that
\[
D_N(x)\le A(P_N(x)+1)\log(P_N(x)+2),
\tag{4.3}
\]
for nonemitters \(x\ge3\), where \(P_N(x)\) counts proper-divisor visits with divisors at least \(3\).

The prime estimate used here follows, for example, from the standard asymptotics recorded in [NIST DLMF §27.12](https://dlmf.nist.gov/27.12).

Set
\[
M_j=B^{j+1}(j!)^3.
\]
The number of divisors \(d\mid x\) with \(\Omega(d)=j\) is at most \(\binom{k}{j}\): select \(j\) of the labeled prime factors of \(x\).

Assuming the assertion for smaller \(k\),
\[
P_\infty(x)\le
\sum_{j=0}^{k-1}\binom{k}{j}M_j.
\]
For \(B\ge1\), writing \(j=k-r\),
\[
\begin{aligned}
\frac1{M_{k-1}}
\sum_{j=0}^{k-1}\binom{k}{j}M_j
&=
\sum_{r=1}^{k}
\frac{kB^{1-r}}
{r!\,[(k-r+1)\cdots(k-1)]^2}\\
&\le k\sum_{r=1}^{\infty}\frac1{r!}
<2k.
\end{aligned}
\tag{4.4}
\]
Therefore \(P_\infty(x)\le2kM_{k-1}\).

For a sufficiently large fixed \(B\),
\[
A(2kM_{k-1}+1)\log(2kM_{k-1}+2)
\le Bk^3M_{k-1}=M_k
\tag{4.5}
\]
for all \(k\ge1\). To verify that one choice suffices, use
\[
\log(2kM_{k-1}+2)
\le k[\log B+6\log(k+1)+2],
\]
and \(\log(k+1)/k\le\log2\). The required condition is of the form \(B\ge C_A(1+\log B)\), which holds for sufficiently large \(B\). Enlarge \(B\) also to cover the finite counts of \(1,2\).

Applying (4.3) and taking \(N\to\infty\) proves (4.1).

A successor is bounded by the sum of the lifetime counts of the divisors of \(x\), plus a fixed initialization allowance. Hence it is at most
\[
O(1)+2^kM_k,
\]
whose logarithm is \(O((k+1)\log(k+2))\). ∎

This improves the \(\exp(O(k^2))\) estimate in ANS-015, lines 218–279. It applies to the saturated parent world as well as lagged \(W_2\). It is not established here for the unsaturated parent world.

### Proposition 4.2 — PROVED

Let
\[
E_N=1+\sum_{e\in\mathcal E}D_N(e).
\]
In either saturated world,
\[
\boxed{
G_k(N):=
\#\{t\le N:z_t\notin S,\ \Omega(z_t)\le k\}
\le
CE_{N+1}
\exp\!\bigl(C(k+1)\log(k+2)\log\log(N+3)\bigr).
}
\tag{4.6}
\]

**Proof.** Put \(\alpha=C_1\log(N+3)\), large enough that
\[
D_N(x)\le\alpha\left(1+
\sum_{\substack{d\mid x\\3\le d<x}}D_N(d)\right)
\]
for every nonemitter \(x\ge3\).

Choose
\[
s=\left\lceil\log_2(12\alpha)\right\rceil,\qquad
M=4\alpha E_N.
\]
Since
\[
\sum_{m=2}^{\infty}m^{-s}\le3\cdot2^{-s},
\]
induction gives
\[
D_N(x)\le Mx^s\qquad(x\ge3).
\tag{4.7}
\]
Indeed, emitters satisfy the bound directly, while for another \(x\),
\[
D_N(x)
\le\alpha+\alpha Mx^s\sum_{m=2}^{\infty}m^{-s}
\le\alpha+\tfrac14Mx^s
\le Mx^s.
\]

Every source counted by \(G_k(N)\) has successor at most \(R_k\) from Proposition 4.1. Distinct source positions have distinct successor positions. Therefore, allowing for initialization,
\[
G_k(N)\le O(1)+\sum_{y\le R_k}D_{N+1}(y)
\le O(1)+M_{N+1}R_k^{s_{N+1}+1}.
\]
Now use \(s_{N+1}=O(\log\log(N+3))\) and (4.2). ∎

Under \(W_2\), \(E_N=O(U_N+1)\). Consequently,
\[
\boxed{
K_N=o\!\left(\frac{\log N}{(\log\log N)^2}\right)
\quad\Longrightarrow\quad
G_{K_N}(N)\le(U_N+1)N^{o(1)}
\le N^{1/2+o(1)}.
}
\tag{4.8}
\]

This strengthens the upper-bound side of the ANS-015 criterion to a much larger range of \(K_N\). It supplies no corresponding lower bound.

For the saturated parent world, the existing fixed-emitter comparisons give \(E_N\le(U_N+3)(\log(N+3))^{O(1)}\), so an analogous estimate follows. There is no parent square-root upper bound for \(U_N\) available to close it.

## 5. What global counting does force

### Proposition 5.1 — PROVED: a moving value has a power-law visit count

For either sequence, by time \(N\) there is a value
\[
d_N\le\sqrt N+O(1)
\]
with
\[
\boxed{D_N(d_N)\ge N^{1/2-o(1)}.}
\tag{5.1}
\]

**Proof.** Consider \(N\) transitions. Parent consecutive pairs are distinct. For the lagged sequence, exclude the prescribed initial transition; the remaining pairs are distinct. Thus the maximum among the \(N+1\) terms satisfies
\[
M^2\ge N-1.
\]

Take \(R=\lfloor\sqrt{N-2}\rfloor\), and let \(s\) be the first position whose value exceeds \(R\). Its predecessor \(x\) satisfies \(x\le R\). The defining recurrence gives
\[
R<z_s\le\sum_{d\mid x}D_{s-1}(d).
\]
Hence some \(d\mid x\) satisfies
\[
D_{s-1}(d)>\frac R{\tau(x)}
\ge\frac R{\max_{m\le R}\tau(m)}.
\tag{5.2}
\]

For completeness, \(\max_{m\le R}\tau(m)=R^{o(1)}\) follows elementarily. Fix \(\varepsilon>0\). For sufficiently large primes,
\[
a+1\le2^a\le p^{\varepsilon a}.
\]
For the finitely many remaining primes, \((a+1)p^{-\varepsilon a}\) is bounded uniformly in \(a\). Multiplying yields \(\tau(m)\le C_\varepsilon m^\varepsilon\). Since \(\varepsilon\) is arbitrary, (5.2) proves (5.1). ∎

This is a power-law lower bound for a **moving value**, not R1 or a lower bound for the slowest emitter.

Combining it with Proposition 3.1 gives a precise obstruction.

### Corollary 5.2 — PROVED

Suppose \(U_N\le N^\theta\), where \(\theta<1/2\), along an unbounded set of horizons. For the parent, or under lagged \(W_2\), the value \(d_N\) in Proposition 5.1 must satisfy
\[
\boxed{
\Omega(d_N)\ge
\left(\frac{1/2-\theta}{2}-o(1)\right)
\frac{\log N}{\log\log N}.
}
\tag{5.3}
\]

**Proof.** Write \(k=\Omega(d_N)\). Since \(d_N\le\sqrt N+O(1)\), we have \(k=O(\log N)\). Proposition 3.1 gives
\[
\log D_N(d_N)
\le \theta\log N+
(k+1)[2\log\log N+O(1)].
\]
Compare with \(\log D_N(d_N)\ge(1/2-o(1))\log N\). ∎

Thus slow emitter growth requires highly composite-in-the-\(\Omega\)-sense values carrying large visit counts. Proving that such values cannot carry those counts remains necessary.

### Proposition 5.3 — PROVED: a quantified version of the bootstrap hole

Suppose every source with \(\Omega\le K\) among \(N\) transitions has successor at most \(R\). Let \(H\) count the sources with \(\Omega>K\). Then
\[
\boxed{N\le R^2+2H+O(1).}
\tag{5.4}
\]

**Proof.** A term exceeding \(R\) must follow a high-\(\Omega\) source, apart from a possible initial exception. Hence at most \(H+O(1)\) positions contain a value exceeding \(R\). At most \(2H+O(1)\) transitions have an endpoint exceeding \(R\). Every remaining transition is a distinct pair in \([1,R]^2\), with the single lagged initialization exception absorbed into \(O(1)\). ∎

Now suppose \(U_N\le N^\theta\), \(\theta<1/2\), and choose
\[
0<\eta<\frac{1/2-\theta}{2},\qquad
K=\left\lfloor\eta\frac{\log N}{\log\log N}\right\rfloor.
\]
Proposition 3.1 bounds low-\(\Omega\) successors by
\[
R\le N^{\theta+2\eta+o(1)}.
\]
Thus \(R^2=o(N)\), and (5.4) gives
\[
\boxed{
\#\{t<N:\Omega(z_t)>K\}
\ge(1/2-o(1))N.
}
\tag{5.5}
\]

**This is not a contradiction.** Even at this growing threshold, the set of eligible integer values is large. The multiples of \(2^{K+1}\) below \(N\) already give
\[
\left\lfloor\frac N{2^{K+1}}\right\rfloor=N^{1-o(1)}
\]
integers with \(\Omega>K\). Their number is far larger than \(\sqrt N\), so pair capacity alone cannot exclude concentration on them.

The unresolved line in the bootstrap is therefore now explicit: one needs an occupancy upper bound contradicting (5.5), not merely an estimate for the number of high-\(\Omega\) integers.

## 6. The proposed weights and moment bound

### 6.1 Harmonic and \(\Omega\)-weights

For any nonnegative weight \(w\), exact summation gives
\[
\sum_{x\le W}w(x)P(x)
=
\sum_{d\ge3}h(d)
\sum_{m=2}^{\lfloor W/d\rfloor}w(dm).
\tag{6.1}
\]

For \(w(x)=1/x\),
\[
\boxed{
\sum_{x\le W}\frac{P(x)}x
=
\sum_{d\ge3}\frac{h(d)}d
\sum_{m=2}^{\lfloor W/d\rfloor}\frac1m.
}
\tag{6.2}
\]
This reduces the incidence multiplier to a harmonic factor, but controls \(\sum h(d)/d\), not \(\sum h(d)\).

For the proposed weight \(w(x)=2^{-\Omega(x)}\), complete additivity of \(\Omega\) gives
\[
\boxed{
\sum_{x\le W}2^{-\Omega(x)}P(x)
=
\sum_{d\ge3}2^{-\Omega(d)}h(d)
\sum_{m=2}^{\lfloor W/d\rfloor}2^{-\Omega(m)}.
}
\tag{6.3}
\]
Its row multiplier is at least
\[
\frac12\pi(\lfloor W/d\rfloor),
\tag{6.4}
\]
because every prime contributes \(1/2\). Thus this weight does not yield a bounded divisor-incidence multiplier; it is substantially worse than the harmonic weight for that purpose.

Weights \(x^{-s}\), \(s>1\), do give bounded row sums. But absorbing a recursion with coefficient \(\alpha_N\asymp\log N\) by this method requires
\[
\alpha_N\sum_{m\ge2}m^{-s}<1.
\]
The \(m=2\) term already requires \(s>\log_2\alpha_N\). Recovering unweighted mass over \(x\le W\) then costs \(W^s\), reproducing the growing-exponent obstruction.

These statements concern these particular summation arguments, not every possible weighting.

### 6.2 The moment inequality

Take a source window after initialization, with \(h(x)\) visits to \(x\). At its \(j\)-th window visit, the successor is at least \(j\). Therefore
\[
\boxed{
\frac12\sum_xh(x)(h(x)+1)
\le \sum_{\text{window}}z_{t+1}
\le (N-T)M.
}
\tag{6.5}
\]

The first inequality is often loose because it omits all pre-window own visits and all proper-divisor contributions.

**Exact failing line of the moment approach:** (6.5) is an upper bound on a second moment. There is no justified inference from it to a lower bound for \(h(3)\), or for \(h(e)\) for a specified emitter. The large counts in Proposition 5.1 can belong to other values.

Likewise, at the \(j\)-th visit to \(x\), the successor is bounded below by the count of \(x\) **at that time**, not its final count at horizon \(N\).

## 7. Numerical audit and measured slack

**Numerical only.** The independent program `audit_rates.py` generates each sequence from its defining divisor-count recurrence. It uses no existing sequence-generation code.

The final run completed successfully. Results are in `audit_results.json`; `audit_run.json` records the same printed output.

Checks performed:

| Check | Range | Result |
|---|---:|---|
| Divisor-sum generator versus direct history counting | First \(2{,}001\) terms of each sequence | Exact agreement |
| Pair injectivity | \(200{,}000\) parent transitions; \(199{,}999\) lagged transitions after the prescribed initial transition | No repetitions |
| Counter increments, prime-crossing partitions, low-\(\Omega\) crossing inequality, and weighted incidence identities | Four windows; all counters \(3\le x\le128\) | \(2{,}028\) assertions per sequence passed |
| Divisor-chain and divisor-level bounds | \(x\le512\) | Passed |
| Factorial convolution bound (4.4) with \(B=1\) | \(1\le k\le100\) | Passed |
| Total combinatorial-envelope assertions | Combined preceding checks | \(3{,}440\) passed |

The first pair check exposed an initialization issue: in A384336, the prescribed \(1\to2\) transition is repeated. The proof and audit now exclude that initial transition where pair injectivity is used.

For the following table, \(N\) is the number of source positions; one additional successor was generated. Incidence and moment measurements exclude the first five source positions.

| Quantity at \(N=200{,}000\) | A124056 | A384336 |
|---|---:|---:|
| Visits to \(3\) | 1,127 | 1,100 |
| Visits to \(4\) | 936 | 905 |
| Maximum term \(M\) | 16,490 | 17,872 |
| Distinct source values | 9,023 | 8,954 |
| Proper incidences, all counters through \(M\) | 39,871,514 | 42,672,759 |
| Proper incidences per source position | 199.36 | 213.37 |
| Successor sum / triangular visit-count sum | 21.43 | 21.19 |
| \((N-5)M\) / successor sum | 11.89 | 13.08 |
| Harmonic row multiplier at divisor \(3\) | 8.19 | 8.27 |
| \(2^{-\Omega}\) row multiplier at divisor \(3\) | 989.47 | 1,067.79 |
| Fraction of sources with \(\Omega>6\) | 2.7165% | 2.6815% |
| Sources outside \(3\mathbb N\cup4\mathbb N\) with \(\Omega\le6\) | 99,271 | 99,573 |

The maximum-based pair capacity \(M^2/N\) is about \(1{,}360\) and \(1{,}597\), respectively. It is particularly loose in these prefixes. The two moment inequalities together lose factors about \(255\) and \(277\).

For the first escape above \(\lfloor\sqrt{200000}\rfloor=447\):

| Quantity | Parent | Lagged |
|---|---:|---:|
| Escaping value | 480 | 459 |
| Predecessor | 240 | 336 |
| Divisor count of predecessor | 20 | 20 |
| Most-visited divisor at that event | 3 | 3 |
| Its visit count | 57 | 54 |

Thus the large-count divisor in the finite record argument was \(3\) in these examples. This observation does not prove that it must remain \(3\), have bounded \(\Omega\), or be an emitter.

The computations do **not** verify a hypothetical \(W_2\) or \(W_4\), unknown asymptotic constants, or any claimed power-law rate.

## 8. Verdicts on the requested approaches

| Location or attempted inference | Verdict | Exact issue or repair |
|---|---|---|
| the request: nonemitters cannot output large primes under parent \(W_4\) | **GAP; repaired** | Requires four emitters. With three, retain (2.5)–(2.6). |
| the request: low-\(\Omega\) sources have small successors when \(U_N\) is small | **CORRECT** | Proposition 3.1 proves a stronger uniform version. |
| the request: pair injectivity forces many large terms | **CORRECT after quantification** | At most \(R^2+O(1)\) transitions have both endpoints at most \(R\); use (5.4). |
| the request: many prime factors force a useful large successor | **GAP** | Many divisors need not have been visited, and visited divisors need not have large counts. Even a large successor does not by itself bound aggregate occupancy. |
| the request: weight by \(1/x\) | **CORRECT identity; GAP in recovering total mass** | Equation (6.2) controls harmonic occupancy. |
| the request: weight by \(2^{-\Omega(x)}\) | **GAP in contraction** | The exact multiplier is (6.3), at least the prime contribution (6.4). |
| the request: moment inequality | **CORRECT with initialization and visit ordinals stated** | It does not isolate an emitter count; see (6.5). |
| the request: \(y\ge D(x)+2\) | **CORRECT for the contemporaneous count after initialization** | Substituting the final count \(D_N(x)\) at an earlier visit is wrong. |
| Sum proper-event budgets as distinct times | **WRONG; repaired** | Equation (2.7) gives the exact repeated incidence count. |
| ANS-016, lines 537–555: bound every proper divisor using depth \(k-1\) and \(\tau(x)\) | **CORRECT but improvable** | Counting chains gives (3.1), replacing \(K^2\) by \(K\log K\). |
| ANS-015, lines 248–277: lifetime recursion using \(2^kM_{k-1}\) | **CORRECT but improvable** | Counting divisors by their individual depths gives (4.1). |
| Transfer Proposition 5.1’s moving heavy value to the slowest emitter | **GAP; unresolved** | Neither divisor size nor its visit count bounds its \(\Omega\) sufficiently; (5.3) describes the possible escape. |

A further distinction concerns R1: \(U_N\ge N^\theta\), \(\theta>1/2\), would directly contradict lagged \(W_2\). For the parent, rapid first prime visits alone do not establish the fourth-prime-visit criterion. A lower bound for \(U_N\) cannot silently be substituted for a lower bound on the slowest emitter or on fourth visits.

## 9. What remains unproved

The strengthened lagged estimate gives the following sufficient condition:

> If, under \(W_2\), for some \(\varepsilon>0\) and
> \[
> K_N=o\!\left(\frac{\log N}{(\log\log N)^2}\right),
> \]
> one could prove
> \[
> \#\{t\le N:a(t)\notin3\mathbb N\cup4\mathbb N,\ 
> \Omega(a(t))\le K_N\}\ge N^{1/2+\varepsilon}
> \]
> for arbitrarily large \(N\), then \(W_2\) would be impossible.

This includes, and enlarges, the threshold range in the requested ANS-015 criterion. **The required lower bound remains unproved.**

For the parent, I obtain neither infinitely many primes with fourth visits by \(p^2\), nor a lower bound contradicting
\[
D_N(e)=O(\sqrt{U_N}\log^4(U_N+2)),
\]
nor a sufficiently large completed-prime count in the unsaturated branch.

The central missing estimate is an upper bound on the occupancy of the high-\(\Omega\), heavily visited values identified by (5.3)–(5.5), or a separate mechanism transferring their visit counts to emitters.

## 10. Search scope and limitations

The external search was conducted on **2026-12-05 at 22:44:43 JST**, as read from `TZ=Asia/Tokyo date`.

I searched:

- `site:arxiv.org "A124056" OR "A384336"`;
- `site:github.com/the-omega-institute/trureturing "A124056" OR "A384336"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "A124056" OR "A384336"`.

The search tool returned no results for this batch. Attempts to open the two OEIS entries returned accessibility errors; their contents were not verified through that tool. The DLMF prime-asymptotic reference was accessible. This limited search establishes no absence of prior work.

I consulted the local requests, prior reports, and mathematical notes. I did not read the requesting team's status files, the parallel tasks, or their answers. No Lean process or outward write was attempted. Programs and scratch results were written only (not included here); the answer file was not written manually.

**Final status:** the uniform upper bounds are sharpened, and the global counting obstruction is quantified. No requested counter-world is excluded, and no new recurrence theorem follows.