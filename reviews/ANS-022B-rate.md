> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. **It has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-022B — Counting the two escape regimes under \(W_2\)**

**Status: the requested contradiction remains unresolved.** The proposed distinct-value, superlevel-set, and incidence calculations do not exclude either remaining regime. They recover

\[
U_N\ge N^{2/(5\rho)-o(1)},\qquad \zeta(\rho)=2,
\]

and, specifically in the near-alternating regime,

\[
\theta\ge \frac1{1+\rho}.
\]

The numerical values are

\[
\frac{2}{5\rho}=0.231394810332624666\ldots,\qquad
\frac1{1+\rho}=0.366481964289069347\ldots.
\]

The main gaps in the proposed closure are precise:

- The number \(N^{1-\theta-o(1)}\) of distinct large low-\(\Omega\) values is a **lower bound**, not an upper bound available when summing their multiplicities.
- The sparsity factor \(\varepsilon_N\) does not automatically dominate the unspecified \(N^{o(1)}\) factors.
- Counting only distinct visited high sources still allows one emitter visit to contribute to many source counters. The multiplicity superlevel bound does not eliminate that repeated charging.

Below, **PROVED** denotes deductions with proofs, using the established inputs explicitly identified. **NUMERICAL** denotes finite computations. Exponent configurations and incidence allocations are identified as relaxations, not trajectories satisfying \(W_2\).

---

**1. Definitions and retained inputs**

Use

\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]

where

\[
C_N(x)=\#\{t\le N:a(t)=x\}.
\]

This agrees with the eligible-history definition of [OEIS A384336](https://oeis.org/A384336).

Write

\[
U=C_N(3),\quad V=C_N(4),\quad
H=\sum_x\frac{C_N(x)}x,
\]

\[
M=\max_{t\le N+1}a(t),\qquad
T=\max_{C_N(x)>0}\tau(x),
\]

and

\[
F(x)=\sum_{d\mid x}C_N(d).
\]

For \(x\ge3\), the stabilized counts of \(1,2\) give

\[
F(x)-1=b_x+C_N(x)+P(x),
\]

where

\[
b_x=2+2\mathbf1_{2\mid x},\qquad
P(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d).
\]

Fix a sufficiently large constant \(C\), and put

\[
K=\lceil C\log\log(N+3)\rceil.
\]

Call a value low if \(\Omega(x)\le K\), and high otherwise. Let

\[
\mathcal A=\{x:\Omega(x)>K\}.
\]

The prefix-tail estimate of ANS-019B, lines 149–180, supplies

\[
\#(\mathcal A\cap[1,z])\le \varepsilon z
\quad(1\le z\le N),
\tag{1}
\]

with, for any prescribed fixed \(A>0\), a suitable fixed \(C\) giving

\[
\varepsilon\le(\log N)^{-A}.
\]

This is a prefix estimate: no short-interval error is needed below.

The retained conditional inputs are:

\[
V\sim\sqrt U,\qquad U\le(1+o(1))\sqrt N,
\tag{2}
\]

and, for every fixed \(s>\rho\),

\[
H\le U^sN^{o(1)},\qquad
A_N(Z):=\sum_{y\le Z}C_N(y)\le UZ^sN^{o(1)}.
\tag{3}
\]

Uniformly over low values,

\[
C_N(x)\le A_0,\qquad F(x)-1\le Q,
\qquad A_0,Q\le UN^{o(1)}.
\tag{4}
\]

Low occupancy outside \(S=3\mathbb N\cup4\mathbb N\) is \(UN^{o(1)}\).

I also retain the finite inequalities proved in ANS-021A, lines 122–336:

\[
(N-3)^2\le8MH^3,\qquad M\le TH^2,\qquad T=N^{o(1)}.
\tag{5}
\]

They imply \(H\ge N^{2/5-o(1)}\).

All limiting statements below concern the specified sequence of horizons with

\[
U=N^{\theta+o(1)},\qquad \theta<\frac12.
\]

---

**2. The superlevel calculation**

**PROVED.** For every \(Z\ge1\),

\[
\sum_{y\le Z}F(y)
=\sum_d C_N(d)\left\lfloor\frac Zd\right\rfloor
\le ZH.
\tag{6}
\]

Consequently,

\[
\#\{y\le Z:F(y)\ge m\}\le \frac{ZH}{m}.
\tag{7}
\]

For visited high sources, define

\[
B=\{y\le Z:\Omega(y)>K,\ C_N(y)>0\},
\]

\[
B_m=\{y\in B:C_N(y)\ge m\}.
\]

Then

\[
\boxed{
|B_m|\le
\min\left\{
\varepsilon Z,\,
\frac Nm,\,
\frac{ZH}{m},\,
\frac{UZ^sN^{o(1)}}m
\right\}.
}
\tag{8}
\]

**Proof.** The first bound follows from (1), the second from total occupancy, the third from \(C_N(y)\le F(y)\) and (6), and the fourth from (3). ∎

The distinction between (7) and (8) matters. Counter superlevels were useful in the bilinear argument because they constrained possible consecutive values. Multiplicity superlevels alone give a first-moment bound.

Indeed, the exact layer identity is

\[
\sum_{y\in B}C_N(y)=\sum_{m\ge1}|B_m|.
\tag{9}
\]

The underlying first moments already give

\[
\boxed{
\sum_{y\in B}C_N(y)
\le\min\{N,ZH,UZ^sN^{o(1)}\}.
}
\tag{10}
\]

Integrating the individual Markov bounds in (8) does not improve (10); a naive integration introduces a logarithmic loss.

In particular, if \(B\) carries \(N/2-o(N)\) visits, then

\[
ZH\ge N/2-o(N).
\tag{11}
\]

At that point, \(ZH/m\) is comparable to, or weaker than, the global bound \(N/m\). It does not impose an additional exponent restriction.

There is also a useful stronger pigeonhole consequence:

\[
\max_{y\in B}C_N(y)
\ge\frac{N/2-o(N)}{\varepsilon Z}.
\tag{12}
\]

The factor \(1/\varepsilon\) strengthens the earlier heavy-value statement, but contributes no fixed power of \(N\) at this cutoff.

---

**3. Near-alternation: exact capacities in both directions**

Assume \(D_{HH}=o(N)\). The established low→low estimate gives

\[
D_{LL}\le QA_0=N^{2\theta+o(1)}=o(N).
\]

Thus the two mixed transition counts are \(N/2+o(N)\).

Suppose the small high class lies below

\[
Z=N^{\beta+o(1)},\qquad \beta\le\theta,
\]

apart from \(o(N)\) positions.

Almost all low positions are multiples of \(3\). For clarity, this uses more than the outside-\(S\) bound. A low source divisible by \(4\) but not \(3\) has successor at most \(VN^{o(1)}\). By (3), its total occupancy is at most

\[
U V^sN^{o(1)}
=U^{1+s/2}N^{o(1)}
=o(N)
\]

for fixed \(\rho<s<2\). This is ANS-021A, lines 443–461.

Consider good middle positions

\[
y=a(t-1)\in B,\qquad
x=a(t)\ \text{low},\quad 3\mid x,\qquad
a(t+1)\in B.
\]

Their number is

\[
E=N/2-o(N).
\tag{13}
\]

Let \(r_x\) count these middle positions with value \(x\).

**3.1. A finite row-capacity inequality — PROVED**

Define

\[
J_B(x)=\#\{y\in B:F(y)>x\},
\]

and

\[
A_K(w)=\#\{n\le w:\Omega(n)>K\}.
\]

Then

\[
\boxed{
r_x\le
\min\left\{
C_N(x),\,
A_K\bigl(\min\{Z,F(x)-1\}\bigr),\,
J_B(x)
\right\}.
}
\tag{14}
\]

**Proof.**

First, \(r_x\le C_N(x)\).

Second, successive own outputs of \(x\) are strictly increasing. The good outputs are distinct high integers at most both \(Z\) and \(F(x)-1\).

Third, successive outputs of any fixed predecessor \(y\) are also strictly increasing. It can therefore produce \(x\) at most once. Every such predecessor belongs to \(B\) and satisfies \(F(y)>x\). ∎

By (1), (4), and (6),

\[
r_x\le
\min\left\{
A_0,\,
\varepsilon\min\{Z,Q\},\,
\frac{ZH}{x+1}
\right\}.
\tag{15}
\]

This retains both directions of the proposed counting argument.

**3.2. Distinct large values — PROVED**

Let

\[
D=\#\{x:r_x>0\}.
\]

Equation (15) gives

\[
\boxed{
D\ge
\frac{E}{\min\{A_0,\varepsilon\min(Z,Q)\}}.
}
\tag{16}
\]

In particular,

\[
D\ge\frac{N/2-o(N)}{\varepsilon Z}
=N^{1-\beta-o(1)}.
\tag{17}
\]

This is at least as strong, at the exponent level, as \(D\ge N^{1-\theta-o(1)}\).

But (17) remains a **lower bound**. The step

\[
\text{“each row has capacity }\varepsilon UN^{o(1)}
\text{; sum over }N^{1-\theta}\text{ rows”}
\]

is not an upper-bound argument unless an independent upper bound on the number of rows is supplied.

The available number of rows may increase by the reciprocal sparsity factor.

**3.3. Available counter levels — PROVED**

Every good transition from \(y\in B\) outputs a distinct multiple of \(3\) below \(F(y)\). Therefore

\[
\boxed{
E\le
\sum_{y\in B}
\min\left\{
C_N(y),\,
\left\lfloor\frac{F(y)-1}{3}\right\rfloor
\right\}
\le \frac{ZH}{3}.
}
\tag{18}
\]

This counts **own events**, rather than merely the existence of distinct output values.

The factor \(1/3\) improves a constant. It does not improve the exponent:

\[
H\ge N^{1-\beta-o(1)}.
\tag{19}
\]

For comparison, optimizing the row profile (15), with

\[
B_0=\varepsilon\min(Z,Q),\qquad A=ZH,
\]

gives

\[
E\le\sum_{x\le M}\min\left\{B_0,\frac Ax\right\}
\le
\min\left\{
MB_0,\,
A\left[1+\log_+\left(\frac{MB_0}{A}\right)\right]
\right\}.
\tag{20}
\]

The usual split at \(x=A/B_0\), followed by the harmonic-sum bound, proves the second inequality. Equation (18) already controls the first moment more sharply than the logarithmic alternative in (20).

Thus the superlevel optimization returns \(N\le ZH\,N^{o(1)}\); it does not yield a new fixed exponent.

**3.4. The necessary proper-divisor budget**

Let

\[
W=\sum_{y\in B}C_N(y)=N/2+o(N),
\]

and let \(e_y\) count outputs of \(y\) that are not low multiples of \(3\). Then \(\sum e_y=o(N)\), and

\[
C_N(y)-e_y\le\frac{b_y+C_N(y)+P(y)}3.
\]

Consequently,

\[
\sum_{y\in B}P(y)
\ge2W-4|B|-3\sum e_y
=N-o(N).
\tag{21}
\]

Moreover, low proper divisors contribute only

\[
\begin{aligned}
\sum_{y\in B}
\sum_{\substack{d\mid y,\ d<y\\d\ge3,\ \Omega(d)\le K}}
C_N(d)
&\le
Z\sum_{\substack{d\le Z\\\Omega(d)\le K}}
\frac{C_N(d)}d\\
&\le ZUN^{o(1)}
=o(N).
\end{aligned}
\tag{22}
\]

Thus the required linear incidence budget lies predominantly between small high values. This confirms, rather than removes, the obstruction identified in ANS-021A, lines 594–647.

**3.5. Why the factor \(\varepsilon\) does not close the argument**

From (15), the good visits to one low source are at most

\[
\varepsilon UN^{o(1)}.
\]

It does not follow that this is \(o(U)\). For example, the permitted types of factors

\[
\varepsilon=(\log N)^{-A},\qquad
G_N=\exp((\log\log N)^2)
\]

satisfy \(G_N=N^{o(1)}\), but

\[
\varepsilon G_N\longrightarrow\infty.
\]

Even if a sharper argument proved a per-source \(o(U)\) bound, the number of distinct sources would still need an upper bound: (16) allows that number to grow correspondingly.

**Conclusion for regime (b).** The surviving exponent conditions include

\[
1-\beta\le \rho\theta,\qquad
1\le\theta+\rho\beta,
\]

and the stronger temporal condition already proved in ANS-021A,

\[
\boxed{
\frac1{1+\rho}\le\beta\le\theta<\frac12.
}
\tag{23}
\]

The present calculations do not shrink this window.

For example,

\[
\theta=\beta=0.4,\qquad
H=N^{0.6+o(1)},\qquad
M=N^{0.8+o(1)}
\]

satisfy the displayed exponent inequalities, including (5). This is a consistency check of the estimates, not a constructed trajectory.

---

**4. Rich high→high transitions: distinct-source incidence accounting**

Let

\[
\mathcal V_H=\{x:\Omega(x)>K,\ C_N(x)>0\},
\qquad R_H=|\mathcal V_H|,
\]

and

\[
P_H=\sum_{x\in\mathcal V_H}P(x).
\]

For \(d\ge3\), define the number of distinct active proper multiples

\[
n_H(d)=\#\{x\in\mathcal V_H:d\mid x,\ d<x\}.
\]

**4.1. Exact identity and necessary lower bound — PROVED**

Interchanging finite sums gives

\[
\boxed{
P_H=\sum_{d\ge3}C_N(d)n_H(d).
}
\tag{24}
\]

Every high-output own event uses a distinct high counter level. Hence

\[
D_{HH}
\le\varepsilon
\sum_{x\in\mathcal V_H}(F(x)-1)
\le\varepsilon(N+P_H+4R_H).
\tag{25}
\]

Therefore, if \(D_{HH}\ge cN\) for a fixed \(c>0\),

\[
\boxed{
P_H\ge\frac{cN}{\varepsilon}-N-4R_H
=\frac{cN}{\varepsilon}-O(N).
}
\tag{26}
\]

This is the required superlinear incidence budget.

**4.2. Incorporating distinctness and multiplicity superlevels — PROVED**

Put

\[
\Delta_H=\sum_{d\ge3}n_H(d).
\]

Since each source has at most \(T\) divisors,

\[
\Delta_H\le R_HT.
\tag{27}
\]

For integer \(j\ge1\), set

\[
\mathcal C_j=\{d\ge3:C_N(d)\ge j\}.
\]

The exact layer decomposition is

\[
P_H=\sum_{j\ge1}\sum_{d\in\mathcal C_j}n_H(d).
\tag{28}
\]

Each layer satisfies

\[
\boxed{
\sum_{d\in\mathcal C_j}n_H(d)
\le
\min\left\{
\Delta_H,\,
M\sum_{d\in\mathcal C_j}\frac1d
\right\}.
}
\tag{29}
\]

Indeed, the first bound uses all divisor incidences, and the second uses \(n_H(d)\le M/d\).

This is a valid refinement using the actual multiplicity distribution. It yields

\[
P_H\le
\sum_{j\ge1}
\min\left\{
\Delta_H,\,
M\sum_{d\in\mathcal C_j}\frac1d
\right\}
\le MH.
\tag{30}
\]

Writing

\[
L=\max_{d\ge3}C_N(d),
\]

we also obtain

\[
\boxed{P_H\le\min\{MH,R_HTL\}.}
\tag{31}
\]

The source multiplicity tails satisfy

\[
\#\{x\in\mathcal V_H:C_N(x)\ge m\}
\le
\min\left\{
\varepsilon M,\frac Nm,\frac{MH}{m}
\right\}.
\tag{32}
\]

Here \(MH\ge N\), since every visited value is at most \(M\). Thus the final term in (32) is never stronger than \(N/m\).

This explains why applying the counter superlevel estimate to multiplicities at the full range \(M\) supplies no additional saving.

**4.3. What the uniform low-\(\Omega\) bound controls**

Splitting (24) according to the divisor \(d\), the low-divisor contribution obeys

\[
\boxed{
P_H^{\mathrm{low}}
\le A_0\Delta_H
\le UN^{o(1)}R_HT.
}
\tag{33}
\]

The same \(UN^{o(1)}\) bound is unavailable for high divisors.

For any threshold \(m>0\),

\[
P_H\le
m\Delta_H+
M\sum_{\substack{d\ge3\\C_N(d)>m}}\frac{C_N(d)}d.
\tag{34}
\]

This follows by separating light and heavy divisors in (24). Optimizing \(m\) requires control of the **harmonic mass of heavy divisors**, not merely their number.

The count estimate \(\#\{d:C_N(d)>m\}\le N/m\) does not supply such control. The remaining harmonic mass can be concentrated on those heavy values.

**4.4. Why a superlinear incidence budget is not excluded by distinctness**

The contribution from the emitter \(3\) alone is

\[
U\cdot
\#\{x\in\mathcal V_H:3\mid x,\ x>3\}.
\tag{35}
\]

Thus \(N/(\varepsilon U)\) distinct high multiples of \(3\) would already provide an incidence contribution of order \(N/\varepsilon\).

That number of sources is

\[
N^{1-\theta+o(1)}=o(N).
\]

Their existence is not prohibited by the bound “at most \(N\) distinct visited values.”

The arithmetic supply is also sufficient in a counting relaxation. Take

\[
D=3\cdot2^{K+1}.
\]

Every multiple of \(D\) is high and divisible by \(3\). The first

\[
R=\left\lceil\frac{N}{\varepsilon U}\right\rceil
\]

such multiples lie below

\[
DR=N^{1-\theta+o(1)}.
\]

This is an explicit reservoir for the repeated charging in (35). It is **not** a construction of the required visits or of a sequence trajectory. It shows that distinctness, arithmetic sparsity, and the emitter multiplicity alone do not forbid the requested incidence budget.

Whether the full dynamics can realize the budget while maintaining all transition constraints remains unresolved.

**4.5. Optimizing the available scalar bound**

Combining (5), (26), and (30),

\[
\frac{N}{\varepsilon}\ll P_H
\le MH
\le TH^3.
\]

Therefore rich high→high transitions imply

\[
H\ge N^{1/3-o(1)}.
\]

Using the transfer gives only

\[
\theta\ge\frac1{3\rho}
=0.192829008610520555\ldots,
\tag{36}
\]

which is weaker than \(2/(5\rho)\).

More explicitly,

\[
P_H\le
N^{\,\min\{1,2\rho\theta\}+\rho\theta+o(1)}.
\tag{37}
\]

At the already established global threshold \(\theta=2/(5\rho)\), this permits

\[
P_H\le N^{6/5+o(1)}.
\]

The necessary lower bound \(N/\varepsilon=N^{1+o(1)}\) leaves a fixed exponent gap of \(1/5\). Polylogarithmic sparsity cannot close that gap.

For another consistency check,

\[
\theta=0.24,\qquad h=0.41,\qquad \mu=0.80
\]

satisfies

\[
h\ge0.4,\quad h<\rho\theta,\quad
\mu\le2h,\quad \mu+3h>2.
\]

The incidence upper exponent is \(\mu+h=1.21\), still above the required exponent \(1\). Again, this concerns inequalities, not an actual \(W_2\) trajectory.

---

**5. Why the remaining rigidity does not finish these estimates**

The extra inputs have definite uses, but none supplies the missing aggregate upper bound.

**Bounded \(\Omega\) of predecessors of \(3\) and \(4\).** The bounds \(\Omega\le4\) and \(\Omega\le8\) in ANS-021A, lines 348–366, concern sources whose immediate output is \(3\) or \(4\). Such outputs number \(U+V=o(N)\). They do not classify the \(N/2-o(N)\) large low sources in the alternating bulk, or the high-source family in (24).

**Outside-\(S\) lifetimes.** These eliminate almost all low positions outside \(S\). They do not uniformly bound high sources whose complexity grows with \(N\).

**The relation \(V\sim\sqrt U\).** Together with occupancy transfer, it eliminates almost all low positions divisible by \(4\) but not \(3\). This justifies the factor \(1/3\) in (18), but changes no fixed exponent.

**Prime-crossing caps.** For a nonemitter, the cap has the form

\[
\pi(F(x)-1)-O(1)\le P(x).
\]

It is a necessary **lower** bound on proper-divisor events. It does not bound the number of other counters updated by one such event.

In particular, prime avoidance does not justify

\[
\sum_{x\in\mathcal V_H}P(x)=O(N).
\]

The correct identity remains (24).

---

**6. Numerical audit and measured slack**

**NUMERICAL only.** The independent program `audit_regimes.py` generated the sequence through **300,000 source positions and one additional successor**.

It checked:

- agreement with direct eligible-history counting for the first **1,001 terms**;
- strictly increasing outputs for each source across **299,999 transitions**;
- the two finite inequalities in (5);
- the incidence identity (24), by both summation orders;
- source-level high-output capacity;
- distinct-source and multiplicity-layer incidence upper bounds;
- the two-direction triplet capacity (14).

The capacity audits used \(N=10^4,10^5,3\cdot10^5\), with \(K=4,6,8\). All assertions passed. `audit_results.json` and `audit_stdout.json` were checked for equality.

The finite density parameter was computed exactly as

\[
\varepsilon_{N,K}
=\max_{1\le z\le N}\frac{A_K(z)}z.
\]

These fixed cutoffs are diagnostics; they are not the asymptotic choice \(K=C\log\log N\).

| \(N\) | \(U_N\) | \(V_N\) | \(H_N\) | \(M\) |
|---:|---:|---:|---:|---:|
| 10,000 | 147 | 123 | 313.367774 | 1,494 |
| 100,000 | 669 | 548 | 1,481.308206 | 9,715 |
| 300,000 | 1,448 | 1,197 | 3,205.261386 | 23,827 |

At \(N=300{,}000\):

| \(K\) | Distinct high sources | \(D_{HH}\) | \(P_H\) | \(MH/P_H\) | Audited layer bound /\(P_H\) |
|---:|---:|---:|---:|---:|---:|
| 4 | 2,388 | 8,282 | 20,239,476 | 3.773 | 2.711 |
| 6 | 542 | 386 | 6,252,569 | 12.214 | 3.413 |
| 8 | 111 | 11 | 1,347,854 | 56.662 | 3.870 |

The layer audit used the valid upper estimate

\[
\sum_{d\in\mathcal C_j}\frac1d
\le \frac1j\sum_{d\in\mathcal C_j}\frac{C_N(d)}d,
\]

with the actual count thresholds. Thus the table reports a computable upper bound, not an assertion of optimality.

The more substantial finite loss occurs in passing from available high levels to actual own outputs:

| \(K\) | Exact available high levels /\(D_{HH}\) | Prefix-density capacity /\(D_{HH}\) |
|---:|---:|---:|
| 4 | 452.010 | 599.402 |
| 6 | 698.839 | 1,012.962 |
| 8 | 1,035.545 | 1,718.026 |

Here “exact available high levels” means

\[
\sum_{x\in\mathcal V_H}A_K(F(x)-1),
\]

which still counts levels irrespective of whether their crossings are own events.

For the two-direction calculation with \(Z=U_N=1{,}448\):

| \(K\) | Observed good high→low→high triplets | Sum of exact row capacities in (14) |
|---:|---:|---:|
| 4 | 1,350 | 175,391 |
| 6 | 50 | 123,531 |
| 8 | 1 | 26,242 |

These data measure looseness of the bounds on the actual sequence. They neither impose nor verify \(W_2\).

The exponent slack is also substantial. With \(\beta=\theta\), define

\[
s_b=(1+\rho)\theta-1,
\]

and define the excess exponent permitted by (37) as

\[
s_a=\min(1,2\rho\theta)+\rho\theta-1.
\]

| \(\theta\) | Alternating slack \(s_b\) | Incidence slack \(s_a\) |
|---:|---:|---:|
| 0.24 | \(-0.345125\) | 0.244626 |
| \(1/(1+\rho)\) | 0 | 0.633518 |
| 0.40 | 0.091459 | 0.691459 |
| 0.49 | 0.337037 | 0.847037 |

Negative alternating slack excludes that regime. Positive incidence slack means the available upper bound remains polynomially larger than the necessary \(N/\varepsilon\) budget.

---

**7. Exact failing lines and referee verdicts**

| Location and quoted step | Verdict | Diagnosis |
|---|---|---|
| Lines 25–27: “at least \(N^{1-\theta-o(1)}\) distinct” large low values | **CORRECT** | Good visits and the individual multiplicity bound prove this. Equation (17) strengthens it using the number of possible high targets. |
| Lines 28–29: “\(\sum_{y\le Z}F(y)\le ZH\)” | **CORRECT** | Exact divisor summation proves (6). Counting own outputs gives the stronger constant-factor inequality (18). |
| Lines 31–32: “Use the superlevel-set bound to count sources … with \(C_N(y)\ge m\), optimize” | **CORRECT procedure; no new exponent** | The bounds are (8)–(10). When the class carries order \(N\) occupancy, the \(ZH/m\) bound does not force a smaller total. |
| Lines 33–36: sparse high outputs bound visits to each low source | **GAP as stated for all visits; repairable** | It bounds the visits producing high outputs. For good visits, (14)–(15) give an exact repair. Exceptional visits must be counted separately. |
| Line 36: “sum over the \(N^{1-\theta}\)…” | **GAP** | The supplied number of sources is a lower bound. No matching upper bound is established. |
| Lines 35–37: infer a saving from \(\varepsilon_N UN^{o(1)}\) | **GAP** | \(\varepsilon_NN^{o(1)}\) need not tend to zero. Even a per-row saving needs an upper bound on the number of rows. |
| Lines 38–40: incidence identity using distinct visited high multiples | **CORRECT** | This is (24). |
| Lines 41–43: “distinct values … at most \(N\), and those with many visits are few” | **CORRECT facts; insufficient for the proposed contradiction** | Equations (28)–(34) incorporate them. Heavy divisors may retain substantial harmonic mass, and one visit updates many distinct counters. |
| Lines 44–45: a lower exponent \(\theta_0\ge1/2\) needs lower-order comparison | **CORRECT at equality; correction needed for strict inequality** | If \(\theta_0>1/2\), fixed exponents already contradict the upper bound. Lower-order comparison is necessary when \(\theta_0=1/2\). |

There is no counterexample to \(W_2\) in this answer. The gaps concern deductions from the stated estimates.

---

**8. What additional estimate would finish each regime**

For near-alternation, a sufficient missing statement is

\[
A_N(UN^{o(1)})=o(N),
\]

with a quantitative interpretation covering the low-source successor range. That would contradict the \(N/2-o(N)\) small high positions directly.

Alternatively, the full linear harmonic transfer

\[
H\le UN^{o(1)}
\]

would combine with (19) and \(Z\le UN^{o(1)}\) to give

\[
N\le U^2N^{o(1)},
\]

excluding every fixed \(\theta<1/2\).

More generally, the restricted-range theorem of ANS-021B gives the following **proved conditional consequence**. If its occupancy hypothesis holds through \(X=U^{c+o(1)}\), \(0\le c\le1\), then near-alternation requires

\[
\boxed{
\theta\ge
\frac1{2+(\rho-1)(1-c)}.
}
\tag{38}
\]

Indeed, its transfer exponent is
\(\gamma(c)=1+(\rho-1)(1-c)\), and
\(1-\theta\le\gamma(c)\theta\).

| Assumed range exponent \(c\) | Necessary alternating exponent |
|---:|---:|
| 0 | 0.366482 |
| \(1/4\) | 0.392698 |
| \(1/2\) | 0.422954 |
| \(3/4\) | 0.458261 |
| 1 | 0.500000 |

The required occupancy hypothesis remains unproved.

For rich high→high transitions, a sufficient missing estimate is

\[
\boxed{\varepsilon_NP_H=o(N).}
\tag{39}
\]

The distinct-source and superlevel estimates above do not establish it. An alternative would be a direct improvement of the own-output estimate in (25), exploiting temporal information about which divisor owns each high-level crossing.

No common exclusion threshold stronger than \(2/(5\rho)\) is established here.

At the square-root boundary, even

\[
U_N\ge N^{1/2-o(1)}
\]

would not contradict \(U_N\le(1+o(1))\sqrt N\): the numerical function

\[
U_N=\frac{\sqrt N}{\log N}
\]

satisfies both asymptotic inequalities. A boundary contradiction would need quantitative constants or lower-order terms that have not been obtained.

---

**9. Search and execution record**

The work was bracketed by observed timestamps **2026-12-05 23:34:59 JST** and **2026-12-05 23:39:48 JST**, read using `TZ=Asia/Tokyo date`.

Limited external searches covered:

- OEIS A384336;
- `"A384336"` on arXiv;
- `"A384336"` in `the-omega-institute/trureturing`;
- `"A384336"` in Left to Solve pull-request URLs.

The OEIS entry was accessible. The separately repeated targeted arXiv and GitHub searches returned no results. These were identifier searches, not exhaustive literature or repository reviews. No novelty or priority claim is made.

**Unresolved conclusion:** neither escape regime has been eliminated. The calculations identify the remaining aggregate and temporal estimates needed; they do not prove that \(W_2\) is impossible or that \(5\) recurs.