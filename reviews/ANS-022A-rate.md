> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §1, §2 (Theorem 1), §4.1, §4.2 and §4.4 were checked by Claude (`ANS-024-claude-referee-of-ANS-019-022.md`): correct. Theorem 1 is machine-checked in Lean for both sequences (`lean/Landing/LDyadic.lean`). **§3, §4.3, §5–§9 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-022A — A square-root harmonic bound, and the quadratic obstruction to a near-linear maximum bound**

**Status: positive result, with the remaining maximum-value question stated explicitly.**

I prove unconditionally that, for \(N\ge5\),
\[
\boxed{
H_N\ge
\frac{\sqrt{N-3}}
{\sqrt8\,\bigl(1+\lfloor\log_2 M_N\rfloor\bigr)},
\qquad
M_N=\max_{t\le N+1}a(t).
}
\tag{1}
\]
Since \(M_N\le N-1\), this gives
\[
\boxed{H_N\ge N^{1/2-o(1)}.}
\tag{2}
\]

The improvement comes from retaining **two-step changes of value scale**. It does not require an improved upper bound on \(M_N\).

Combining (2) with the established \(W_2\) transfer gives
\[
\boxed{
W_2\Longrightarrow U_N\ge N^{1/(2\rho)-o(1)},
\qquad \zeta(\rho)=2.
}
\tag{3}
\]
The exponent is **numerically**
\[
\frac1{2\rho}=0.28924351291578083310\ldots.
\]

There is also an important obstruction to the proposed maximum estimate:
\[
\boxed{
W_2\Longrightarrow M_N\ge(1-o(1))U_N^2.
}
\tag{4}
\]
Thus a bound \(M_N\le U_NN^{o(1)}\), if established under \(W_2\), would already contradict the established consequences of \(W_2\). The high-\(\Omega\) correction in the supplied multiplicity estimate cannot simply be discarded.

The maximum bounds proved here are
\[
\boxed{
(1-o(1))U_N^2
\le M_N
\le \min\{N-1,\ U_N^{2\rho+o(1)}\}
\quad\text{under }W_2.
}
\tag{5}
\]
I do not determine the sharp upper exponent of \(M_N\), exclude \(W_2\), or prove recurrence of \(5\).

---

**1. Definitions and elementary facts**

Use the defining recurrence
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_N(x)=\#\{t\le N:a(t)=x\}.
\]
This is equivalent to the eligible-history definition in [OEIS A384336](https://oeis.org/A384336).

Fix \(N\ge5\), and abbreviate
\[
H=\sum_x\frac{C_N(x)}x,\qquad
M=\max_{t\le N+1}a(t),\qquad
F(x)=\sum_{d\mid x}C_N(d).
\]
Also put
\[
T=\max_{t\le N}\tau(a(t)),\qquad
Q=\max_x C_N(x).
\]

Every transition \(x=a(t)\to y=a(t+1)\), \(2\le t\le N\), satisfies
\[
y=F_t(x)-1<F(x).
\tag{6}
\]

Successive outputs of a fixed source are strictly increasing. Consequently, all ordered pairs
\[
(a(t),a(t+1)),\qquad 2\le t\le N,
\]
are distinct.

The basic counter-sum identity is
\[
\sum_{x\le Z}F(x)
=\sum_d C_N(d)\left\lfloor\frac Zd\right\rfloor
\le ZH.
\tag{7}
\]
For
\[
\mathcal D_R=\{x\le M:F(x)>R\},
\]
it follows that
\[
\boxed{\#(\mathcal D_R\cap[1,Z])\le \frac{ZH}{R}.}
\tag{8}
\]

The temporal size bound is immediate from the recurrence:
\[
a(t+1)\le t-1\quad(t\ge2).
\tag{9}
\]
In particular, \(M\le N-1\).

The initial terms are \(1,2,1,1,2,4\). Thereafter neither \(1\) nor \(2\) can recur: an odd source at least \(3\) has counter at least \(4\), and an even source at least \(4\) has counter at least \(6\). Hence
\[
C_N(1)=3,\qquad C_N(2)=2,\qquad H\ge4.
\]

---

**2. The missing inequality: count two-step increases by their size**

**Theorem 1 — PROVED unconditionally.**
With
\[
L=1+\lfloor\log_2 M\rfloor,
\]
one has
\[
\boxed{N-3\le8L^2H^2.}
\tag{10}
\]

**Proof.** Define
\[
b_t=\lfloor\log_2 a(t)\rfloor.
\]
For \(2\le t\le N-2\), let
\[
\Delta_t=b_{t+2}-b_t.
\]
For every integer \(r\ge0\), write
\[
A_r=\#\{2\le t\le N-2:\Delta_t\ge r\}.
\]

First fix dyadic bins \(i,j\) and count those events for which
\[
2^i\le a(t)<2^{i+1},\qquad
2^j\le a(t+1)<2^{j+1},\qquad
\Delta_t\ge r.
\]

Writing \(x=a(t)\), \(y=a(t+1)\), and \(z=a(t+2)\), the two transitions imply
\[
F(x)>y\ge2^j,\qquad
F(y)>z\ge2^{i+r}.
\]
Thus the possible first entries belong to
\[
[2^i,2^{i+1})\cap\mathcal D_{2^j},
\]
and the possible second entries belong to
\[
[2^j,2^{j+1})\cap\mathcal D_{2^{i+r}}.
\]
By (8), their cardinalities are at most
\[
2^{i+1-j}H,\qquad 2^{j+1-i-r}H.
\]

Ordered-pair injectivity therefore bounds the number of these events by
\[
\boxed{4H^2\,2^{-r}.}
\tag{11}
\]
The dependence on the two absolute value scales cancels.

There are at most \(L^2\) choices of \(i,j\). Hence
\[
A_r\le4L^2H^2\,2^{-r}.
\tag{12}
\]

Now use temporal balance. The two-step changes telescope:
\[
\sum_{t=2}^{N-2}\Delta_t
=b_{N-1}+b_N-b_2-b_3
=b_{N-1}+b_N-1\ge0.
\tag{13}
\]
The last inequality holds for \(N\ge5\), using the initial terms and the subsequent exclusion of \(1,2\).

Let
\[
P=\sum_{\Delta_t>0}\Delta_t,\qquad
D=\sum_{\Delta_t<0}(-\Delta_t).
\]
Equation (13) gives \(D\le P\). Each negative integer change contributes at least one to \(D\), whereas \(A_0\) counts all nonnegative changes. Therefore
\[
N-3\le A_0+D\le A_0+P.
\]
Finally,
\[
P=\sum_{r\ge1}A_r,
\]
so (12) gives
\[
N-3
\le\sum_{r\ge0}A_r
\le4L^2H^2\sum_{r\ge0}2^{-r}
=8L^2H^2.
\]
This proves the theorem. \(\square\)

Together with \(M\le N-1\), it proves (1)–(2).

The mechanism is stronger than merely observing that some two-step increases must occur. A large increase can compensate for many decreases, but (11) makes such an increase exponentially more expensive in pair capacity. Summing the sizes of the increases resolves that issue.

No divisor-function estimate, prime-crossing estimate, or \(W_2\) assumption enters this proof.

---

**3. What the old \(2/5\) extremum represents**

The old retained scalar inequalities were
\[
(N-3)^2\le8MH^3,\qquad M\le TH^2.
\tag{14}
\]
Ignoring subpower factors, their extremum is
\[
H=N^{2/5},\qquad M=N^{4/5},\qquad
R=\sqrt{MH}=N^{3/5}.
\tag{15}
\]

There cannot be a configuration making **all the dynamic constraints** simultaneously tight at these exponents: Theorem 1 rules it out. Nevertheless, the following explicit count arrays explain why the scalar estimates, the counter density bound, and even prime crossing do not reveal the problem individually.

**A static extremal array — not a sequence trajectory.**

Let \(q=2^k\), with \(k\to\infty\), and set
\[
M=2q^4-1.
\]
Define counts as follows:

- \(C(1)=3,\ C(2)=2,\ C(3)=q^2\).
- For \(2\le j\le2k\),
  \[
  C(2^j)=q^2\,2^j.
  \]
- For multiples of \(q\) in \([q^3,2q^3)\), set \(C(x)=q^3\).
- For multiples of \(q\) in \([q^4,2q^4)\), set \(C(x)=q^2\).
- Give every remaining integer \(3\le x\le M\) count \(1\).

The two bulk populations have the following sizes.

| Population | Value scale | Number of values | Count per value | Total visits |
|---|---:|---:|---:|---:|
| Smaller bulk | \(q^3\) | \(q^2\) | \(q^3\) | \(q^5\) |
| Larger bulk | \(q^4\) | \(q^3\) | \(q^2\) | \(q^5\) |

The power-of-two reservoirs supply the large counters. Direct summation gives
\[
N:=\sum_xC(x)=2q^5+O(q^4),\qquad
H=\Theta(q^2\log q),\qquad
Q=q^4.
\tag{16}
\]
Thus this array realizes (15) at the level of powers.

It also has the requisite superlevel geometry:

- \(F(x)\ge q^3\) on multiples of \(q\);
- \(F(x)\ge q^4\) on multiples of \(q^2\).

Their respective densities \(q^{-1}\) and \(q^{-2}\) match \(H/q^3\) and \(H/q^4\), up to logarithmic factors. Also
\[
\sum_{x\in\mathcal D_{q^3/2}}F(x)\ge q^{6+o(1)},
\qquad MH=q^{6+o(1)}.
\]
The maximum-generation relaxation is satisfied: \(F(q^3)>M\) for sufficiently large \(q\).

There is enough support for each source separately to have \(C(x)\) distinct outputs:
\[
C(x)\le\min\{M-2,F(x)-3\}\quad(x\ge3).
\]
The value-versus-time restriction alone is also harmless: listing the prescribed occurrences in increasing value order after the initial terms respects that size restriction. Neither observation constructs a recurrence trajectory.

Even prime crossing does not exclude this array. Put
\[
U=C(3)=q^2,\qquad
P(x)=\sum_{\substack{d\mid x\\3\le d<x}}C(d).
\]
Its construction gives
\[
C(x)\le P(x)+4U\quad(x\ge3),
\]
and hence
\[
F(x)\le2P(x)+4U+5.
\]
Using \(\pi(z)\le z/5\) for sufficiently large \(z\), and absorbing bounded \(z\) into \(U\), we obtain
\[
\pi(F(x))\le P(x)+U
\]
for every \(x\ge3\), once \(q\) is sufficiently large.

**Where this configuration fails.**

It does not satisfy the required simultaneous allocation of transitions. A useful strengthening of the old estimate makes the failure explicit.

**Lemma 2 — PROVED unconditionally.** For every \(X\ge1\),
\[
\boxed{
A_N(X):=\sum_{x\le X}C_N(x)
\le3+\sqrt{8XH^3}.
}
\tag{17}
\]

Indeed, among source positions \(2\le t\le N-2\) with \(a(t)\le X\), at most \(2RH\) have either \(a(t+1)\le R\) or \(a(t+2)\le R\). For all remaining positions, apply (8) to the possible successors, retaining the source cutoff:
\[
A_N(X)-3
\le2RH+\frac HR\sum_{x\le X}F(x)
\le2RH+\frac{XH^2}{R}.
\]
Optimize at \(R=\sqrt{XH/2}\).

For the static array, take \(X=2q^3\). Its smaller bulk gives
\[
A(X)\ge q^5,
\]
whereas (17) would require
\[
A(X)\ll q^{9/2}(\log q)^{3/2}=o(q^5).
\]
Thus it cannot be realized dynamically.

This identifies a loss already visible in ANS-021A’s intermediate row-capacity formula: replacing the source-dependent capacities by a sum over the entire interval \([1,M]\) hides the inability of the smaller bulk to sustain its prescribed visits.

Theorem 1 removes the need to guess where the bulk lies. It applies the asymmetric capacity estimate on every pair of dyadic scales and uses (13) to enforce temporal balance.

The resulting exponent optimization is
\[
N\le H^2N^{o(1)},
\]
so the old \(2/5\) extremum is replaced by
\[
\boxed{h\ge\frac12,\qquad H=N^{h+o(1)}.}
\tag{18}
\]

I do not claim that \(1/2\) is optimal for the actual recurrence. It is the best unconditional harmonic exponent proved here.

---

**4. What bounds the maximum**

**4.1 Maximum value and maximum multiplicity have the same exponent**

**PROVED unconditionally:**
\[
\boxed{Q\le M<TQ.}
\tag{19}
\]

For \(x\ge3\), the \(C_N(x)\) own outputs through time \(N+1\) are distinct positive integers at most \(M\), so \(C_N(x)\le M\). The frozen counts at \(1,2\) satisfy the same bound.

The maximum \(M\ge4\) is generated by a transition from some source \(x_*\), and therefore
\[
M<F(x_*)\le\tau(x_*)Q\le TQ.
\]

Since \(T=N^{o(1)}\), the maximum is not an unrelated external parameter: it is equivalent, at the level of powers, to the largest visit count.

**4.2 The unconditional upper bound \(M\le TH^2\)**

For \(y\ge3\), the occurrences of \(y\) have distinct predecessor values, each with terminal counter exceeding \(y\). Consequently,
\[
yC_N(y)\le\sum_{x\le M}F(x)\le MH.
\tag{20}
\]
The same inequality holds directly for \(y=1,2\).

For a source \(x_*\) generating \(M\), Cauchy–Schwarz yields
\[
\begin{aligned}
M^2
&<F(x_*)^2\\
&\le
\left(\sum_{d\mid x_*}\frac{C_N(d)}d\right)
\left(\sum_{d\mid x_*}dC_N(d)\right)\\
&\le H\cdot\tau(x_*)MH.
\end{aligned}
\]
Thus
\[
\boxed{M\le TH^2.}
\tag{21}
\]

This reproduces the correct maximum bound in ANS-021A. Theorem 1 improves the harmonic exponent without strengthening (21).

**4.3 Prime crossing and the explicit high-\(\Omega\) correction**

For \(x\ge3\), write
\[
F(x)-1=b_x+C_N(x)+P_N(x),
\qquad
b_x=2+2\mathbf1_{2\mid x}.
\]
Crossing prime levels gives
\[
\pi(F(x))\le P_N(x)+U_N+O(1).
\tag{22}
\]
The bounded error accounts for the initial counter levels, the shift from \(F-1\) to \(F\), and at most two additional positions.

To justify the charging: a proper-divisor crossing is charged to its proper-divisor event; an own prime crossing produces that prime. Distinct prime levels have distinct first-prime visits, whose successors are distinct occurrences of \(3\).

By the standard prime-counting lower bound, there is an absolute
\[
R_N=C\log(N+3)\ge1
\]
such that, with \(B_N=U_N+O(1)\),
\[
C_N(x)\le R_N\left(B_N+
\sum_{\substack{d\mid x\\d<x}}C_N(d)\right)
\tag{23}
\]
uniformly in \(x\le N\).

Define
\[
w_R(1)=1,\qquad
w_R(x)=1+R\sum_{\substack{d\mid x\\d<x}}w_R(d).
\]
Divisor induction gives
\[
C_N(x)\le R_NB_Nw_{R_N}(x).
\]
Expanding into strict divisor chains, and labeling the \(k=\Omega(x)\) prime factors, gives
\[
w_R(x)\le(1+R)^k k!.
\tag{24}
\]
Also
\[
\sum_{d\mid x}w_R(d)
=w_R(x)+\frac{w_R(x)-1}{R}.
\]
Therefore
\[
\boxed{
F(x)\le B_N(R_N+1)^{k+1}k!,
\qquad k=\Omega(x).
}
\tag{25}
\]

In particular, if \(x_*\) generates \(M\), and \(k_*=\Omega(x_*)\), then
\[
\boxed{
M\le (U_N+O(1))
\exp\!\left(
O\!\left((k_*+1)
[\log\log N+\log(k_*+2)]\right)
\right).
}
\tag{26}
\]

This is the requested maximum estimate with its correction retained. It gives
\[
M\le U_NN^{o(1)}
\]
if
\[
k_*=o\!\left(\frac{\log N}{\log\log N}\right).
\tag{27}
\]
It does not establish (27).

Under \(W_2\), the established positive-density crossing recursion is stronger: for every fixed \(\kappa>1\), sufficiently close to \(1\),
\[
C_N(x)\le
\kappa\sum_{\substack{d\mid x\\d<x}}C_N(d)
+B_N',
\qquad B_N'\le(U_N+1)N^{o(1)}.
\tag{28}
\]
This is ANS-019A, lines 399–419. Applying the same chain envelope,
\[
\boxed{
M\le(U_N+1)N^{o(1)}
(1+\kappa)^{k_*}k_*!.
}
\tag{29}
\]

Consequently, if
\[
k_*\le(\lambda+o(1))\frac{\log N}{\log\log N}
\]
for a fixed \(\lambda\ge0\), then
\[
\boxed{M\le(U_N+1)N^{\lambda+o(1)}.}
\tag{30}
\]
This makes the high-\(\Omega\) correction quantitative.

**4.4 A quadratic lower bound under \(W_2\)**

**Theorem 3 — PROVED using the established \(W_2\) emitter structure.**
\[
\boxed{M_N\ge(1-o(1))U_N^2.}
\tag{31}
\]

The established inputs are that sufficiently large primes receive only the two emitter deliveries, from \(3\) and \(4\), and
\[
V_N=C_N(4)\sim\sqrt{U_N}.
\]
These are recorded in ANS-018, lines 56–60.

The \(j\)-th visit to \(3\) outputs \(j+2\); the \(j\)-th visit to \(4\) outputs \(j+4\). Hence, apart from finitely many exceptional primes, every prime observed by time \(N\) is at most
\[
\max\{U_N+2,V_N+4\}=U_N+O(1).
\]
Thus the number of distinct observed primes is
\[
O\!\left(\frac{U_N}{\log U_N}\right)=o(U_N).
\tag{32}
\]

Now consider a transition \(x=a(t)\to3\). The counter formula forces
\[
x\ \text{odd},\qquad C_t(x)=1,\qquad P_t(x)=0.
\tag{33}
\]
Therefore \(x\) is either a fresh prime or a fresh composite.

A prime can produce \(3\) only on its first visit. By (32), only \(o(U_N)\) of the occurrences of \(3\) have prime predecessors. Consequently, some occurrence of \(3\) of rank
\[
j=U_N-o(U_N)
\]
has a fresh-composite predecessor \(x=a(t)\).

At this source time \(U_t=j-1\). The \(3\)-stream has already covered every integer through \(U_t+1=j\). Since \(P_t(x)=0\), every prime factor of \(x\) exceeds \(j\). The integer \(x\) is composite, so
\[
x>j^2.
\]
It occurs within the horizon, proving (31). \(\square\)

Combining (21) with the established harmonic transfer and the positive-power lower bound (3) gives
\[
M\le TH^2\le U_N^{2\rho+o(1)}.
\]
This proves the window (5).

Moreover, (29) and (31) show that a source generating the maximum must satisfy
\[
\boxed{
k_*\ge
\left(\frac{\log U_N}{\log N}-o(1)\right)
\frac{\log N}{\log\log N}.
}
\tag{34}
\]
In particular, (3) implies
\[
k_*\ge
\left(\frac1{2\rho}-o(1)\right)
\frac{\log N}{\log\log N}.
\tag{35}
\]

Thus the maximum-generating source is necessarily in the growing-complexity range that the low-\(\Omega\) estimate does not control with a subpower correction.

---

**5. Transfer and the best exponents proved here**

For completeness, the transfer step can be organized so that both the conditional power bound and an unconditional quasipower bound follow from the same argument.

Choose \(K=O(\log\log N)\) sufficiently large that, uniformly for \(1\le Z\le N+2\),
\[
\#\{y\le Z:\Omega(y)>K\}\le\varepsilon Z,
\qquad
\varepsilon\mathfrak h_{N+2}\le\frac14.
\tag{36}
\]
The explicit finite estimate in ANS-019B, Proposition 2, permits this choice:
\[
\varepsilon\le
4e^{12}\lceil\log_2(N+2)\rceil^{12}(3/2)^{-(K+1)}.
\]

Let
\[
r(x)=\#\{6\le t\le N:a(t)=x,\ \Omega(a(t+1))\le K\},
\qquad
W=\sum_x\frac{r(x)}x.
\]
Distinct own outputs and (36) give
\[
C_N(x)\le r(x)+\varepsilon F_N(x)\quad(x\ge3).
\]
Using
\[
\sum_{3\le x\le N}\frac{P_N(x)}x
\le(\mathfrak h_N-1)\sum_{x\ge3}\frac{C_N(x)}x,
\]
weighted summation yields the convenient bound
\[
\boxed{H_N\le2W+8.}
\tag{37}
\]

Suppose every low-\(\Omega\) successor has its next successor at most \(Q_K\). The injection \(t\mapsto t+2\) gives
\[
\sum_xr(x)\le A_{N+2}(Q_K).
\]
For any \(s>1\), splitting the source values at \(Q_K\) therefore gives
\[
\begin{aligned}
W
&\le
\sum_{x\le Q_K}\frac{C_{N+2}(x)}x
+\frac{A_{N+2}(Q_K)}{Q_K}\\
&\le
2Q_K^{s-1}
\sum_x\frac{C_{N+2}(x)}{x^s}.
\end{aligned}
\tag{38}
\]

**Under \(W_2\).** The recursion (28) has Dirichlet envelope
\[
\sum_{n\ge1}\frac{w_\kappa(n)}{n^s}
=\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
\]
For each fixed \(s>\rho\), choose \(\kappa>1\) close enough to \(1\) that the denominator is positive. Then
\[
\sum_x\frac{C_{N+2}(x)}{x^s}
\le(U_N+1)N^{o(1)}.
\]
The low-\(\Omega\) specialization of the same envelope gives
\[
Q_K\le(U_N+1)N^{o(1)}.
\]
Equations (37)–(38) prove
\[
H_N\le(U_N+1)^sN^{o(1)}.
\]
Combining with Theorem 1 and letting \(s\downarrow\rho\) proves
\[
\boxed{U_N\ge N^{1/(2\rho)-o(1)}.}
\]

The \(W_2\)-specific input is precisely the established recursion (28), together with the emitter structure used in Theorem 3. No stronger occupancy estimate is assumed.

**Unconditionally.** Use (23), with \(R=C\log(N+3)\), and choose
\[
s_N=\frac{\log(6R)}{\log2}
=\frac{\log\log N}{\log2}+O(1).
\]
For \(s\ge2\),
\[
\zeta(s)-1\le3\cdot2^{-s},
\]
so
\[
R(\zeta(s_N)-1)\le\frac12.
\]
The unconditional envelope consequently gives
\[
\sum_x\frac{C_{N+2}(x)}{x^{s_N}}
\ll R(U_N+O(1)).
\]
Equation (25), with \(K=O(\log\log N)\), gives
\[
Q_K\le(U_N+O(1))
\exp(O((\log\log N)^2)).
\]
Substitution in (37)–(38) yields
\[
\log H_N
\le s_N\log(U_N+O(1))
+O((\log\log N)^3).
\]
Since Theorem 1 gives
\[
\log H_N\ge\frac12\log N-O(\log\log N),
\]
we obtain the additional unconditional result
\[
\boxed{
\liminf_{N\to\infty}
\frac{\log(U_N+10)\log\log N}{\log N}
\ge\frac{\log2}{2}.
}
\tag{39}
\]
Equivalently,
\[
U_N\ge
\exp\!\left[
\left(\frac{\log2}{2}-o(1)\right)
\frac{\log N}{\log\log N}
\right].
\]

This is a quasipower lower bound, not a fixed positive power of \(N\).

The best exponents proved in this answer are therefore:

| Quantity | Unconditional | Under \(W_2\) |
|---|---|---|
| Harmonic sum \(H_N\) | \(N^{1/2-o(1)}\) | \(N^{1/2-o(1)}\) |
| \(U_N\) | Quasipower bound (39); no fixed positive exponent proved here | \(N^{1/(2\rho)-o(1)}\) |
| Maximum \(M_N\) | \(M_N\le TH_N^2\), plus (26) | Window (5), plus (29)–(30) |

The improved conditional rate also sharpens the supplied predecessor restrictions. Choosing
\[
\frac27<a<\frac1{2\rho},
\]
we have \(U_t\ge t^a\) eventually. The existing prime-factor exclusions then give:

- a sufficiently late fresh-composite predecessor of \(3\) has \(\Omega\le3\), since four factors exceeding \(U_t+O(1)\) would make it larger than \(t\);
- a sufficiently late predecessor of \(4\) has \(\Omega\le6\), since seven factors exceeding \(V_t-O(1)=t^{a/2-o(1)}\) would make it larger than \(t\).

These use the same local classifications as ANS-021A, lines 348–364.

---

**6. The requested maximum-dependent optimization**

The old bilinear estimate remains valid:
\[
(N-3)^2\le8MH^3.
\tag{40}
\]
For reference, it follows by discarding at most \(2RH\) positions with a small next or second-next value, and then summing the row capacities:
\[
N-3\le2RH+\frac HR\sum_{x\in\mathcal D_R}F(x)
\le2RH+\frac{MH^2}{R}.
\]

Suppose that, along the horizons in question,
\[
U_N\le N^\theta,\qquad
M_N\le U_NN^{\lambda+o(1)}.
\tag{41}
\]
Combining (40) with Theorem 1 gives
\[
\boxed{
H_N\ge
N^{\,\max\{1/2,\,(2-\theta-\lambda)/3\}-o(1)}.
}
\tag{42}
\]
The transfer \(H_N\le N^{\rho\theta+o(1)}\) then requires
\[
\boxed{
\theta\ge
\max\left\{
\frac1{2\rho},
\frac{2-\lambda}{3\rho+1}
\right\}.
}
\tag{43}
\]

The correction in (30) supplies exactly this \(\lambda\) when the maximum-generating source has
\[
\Omega(x_*)\le(\lambda+o(1))\frac{\log N}{\log\log N}.
\]

Alternatively, if the correction is expressed relative to \(U_N\),
\[
M_N\le U_N^{1+\chi+o(1)},
\]
the corresponding fixed point is
\[
\boxed{
\theta\ge
\max\left\{
\frac1{2\rho},
\frac2{3\rho+1+\chi}
\right\}.
}
\tag{44}
\]

The following evaluations are **NUMERICAL evaluations of proved formulas**.

| Assumed maximum estimate | Bilinear fixed-point exponent |
|---|---:|
| \(M\le U^{1+o(1)}\) | \(2/(3\rho+1)=0.3233137478\ldots\) |
| \(M\le U^{2+o(1)}\) | \(2/(3\rho+2)=0.2783212109\ldots\) |
| No additional maximum estimate; use Theorem 1 | \(1/(2\rho)=0.2892435129\ldots\) |

The first row is hypothetical, not a proved \(W_2\) estimate. By Theorem 3, a correction \(U^\chi\) consistent with the established \(W_2\) consequences must have
\[
\chi\ge1.
\]
Likewise, writing \(U=N^{\theta+o(1)}\), an \(N^\lambda\) correction must have \(\lambda\ge\theta\).

Even the strongest compatible scale \(M\le U^{2+o(1)}\) therefore gives a weaker bilinear exponent than Theorem 1. This is why the maximum-only route does not improve the new \(0.2892435\ldots\) bound.

A proof of \(M\le U N^{o(1)}\) would be much stronger: together with (31) and the positive-power growth of \(U\), it would itself exclude \(W_2\).

---

**7. Referee verdicts and exact losses**

| Location | Verdict | Finding |
|---|---|---|
| ANS-021A, lines 151–167: counter-superlevel density and pair injectivity | **CORRECT** | These are the inputs to Theorem 1. |
| ANS-021A, lines 178–200: source-dependent row capacity followed by its global relaxation | **CORRECT, but lossy** | The relaxation hides the small-source obstruction exposed by (17). |
| ANS-021A, lines 216–222: \((N-3)^2\le8MH^3\) | **CORRECT** | It remains useful when an independent maximum bound is available. |
| ANS-021A, line 261: “The remaining issue is the maximum-value factor \(M\)” | **GAP as a description of all possible improvements; repaired here** | The two-step dyadic argument removes that factor without bounding \(M\) more sharply. |
| ANS-021A, lines 285–331: \(M\le TH^2\) and the resulting \(2/5\) exponent | **CORRECT** | The \(2/5\) exponent is a limitation of that combination of estimates, not of the dynamics. |
| The request: near-linear maximum estimate with high-\(\Omega\) corrections | **CORRECT with the corrections retained; GAP if they are discarded** | Equations (26), (29), and (30) give the corrections. Equation (31) shows they must be polynomial in \(U\) under \(W_2\). |
| ANS-019A, lines 399–429: constant-coefficient crossing envelope and low-\(\Omega\) successor bound | **CORRECT retained input** | These yield the transfer used in (3). |

There is no claim here that the static extremal arrays are sequence trajectories. Their failure is proved by (17), and more generally by Theorem 1.

---

**8. Numerical verification and limits**

**NUMERICAL only.** The independent program `audit.py` generated \(1{,}000{,}000\) source positions and one additional successor directly from the divisor-count recurrence.

The completed audit checked:

- agreement with direct eligible-history counting for the first \(999\) generated transitions, through \(a(1001)\);
- strict increase of each source’s successive outputs through the full run;
- pair injectivity at five audit horizons;
- \(2{,}146\) occupied instances of the dyadic capacity bound (11);
- the exact telescoping identity (13);
- the finite theorem (10) and the maximum bound (21).

All assertions passed.

| \(N\) | \(U_N\) | \(H_N\) | \(M_N\) | Lower bound from (1) |
|---:|---:|---:|---:|---:|
| \(100\) | 9 | 17.528679 | 44 | 0.580350 |
| \(1{,}000\) | 33 | 68.135932 | 247 | 1.395445 |
| \(10{,}000\) | 147 | 313.367774 | 1,494 | 3.213640 |
| \(100{,}000\) | 669 | 1,481.308206 | 9,715 | 7.985837 |
| \(1{,}000{,}000\) | 3,455 | 7,630.172292 | 63,231 | 22.097054 |

At \(N=10^6\), the positive and negative dyadic-change sums were respectively
\[
1{,}326{,}234,\qquad1{,}326{,}211,
\]
with difference \(23\), exactly equal to the endpoint expression in (13).

The finite constants are loose: at these horizons the old finite \(2/5\) bound is numerically stronger than (1), despite its worse asymptotic exponent.

The separate program `audit_relaxation.py` checked the static array at \(q=8\). It verified \(8{,}189\) prime-crossing inequalities, the per-source distinct-output capacity, and \(F(q^3)>M\). Its total count was \(81{,}148\), with \(H=402.591337\). This verifies only the specified static relaxation.

The actual sequence audit did not impose \(W_2\), and it does not verify conditional asymptotic statements.

Programs and results are retained as `audit.py`, `audit_results.json`, `audit_relaxation.py`, and `relaxation_results.json` (not included here).

---

**9. Search scope, execution record, and unresolved questions**

The work and external-search interval was bracketed by observed timestamps **2026-12-05 23:33:33 JST** and **2026-12-05 23:47:28 JST**, read using `TZ=Asia/Tokyo date`.

Searches covered OEIS A384336; arXiv identifier searches for A384336 and A124056; and identifier searches targeting `the-omega-institute/trureturing` and Left to Solve pull-request URLs. The [OEIS entry](https://oeis.org/A384336) and [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) were returned. The targeted arXiv and GitHub searches returned no results. These were limited identifier searches, not exhaustive literature or pull-request reviews. **No priority claim is made.**

The remaining mathematical questions are:

- whether the actual dynamics force a harmonic exponent strictly greater than \(1/2\);
- whether the \(W_2\) transfer exponent can be reduced;
- whether the maximum upper bound can be sharpened toward its necessary quadratic scale \(U_N^2\).

The results proved here improve the unconditional harmonic exponent from \(2/5\) to \(1/2\), and the \(W_2\)-conditional exponent for \(U_N\) from \(0.2313948\ldots\) to \(0.2892435\ldots\). They remain compatible with the supplied upper bound \(U_N\le(1+o(1))\sqrt N\).