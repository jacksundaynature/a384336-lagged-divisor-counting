> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2 (Theorem 1), §3, §4 (Proposition 2), §5 and §6 were checked by Claude (`ANS-026-claude-referee-of-ANS-023.md`): correct, with one gap in (18) repaired there (some steps of §6 rest on earlier conditional inputs). Theorem 1 is machine-checked in Lean with the constant 4 in place of e, for both sequences (`lean/Landing/LHarm2.lean`). **§7–§9 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-023A — A logarithmically sharper harmonic bound and an exact \(1/2\) barrier for the proposed relaxation**

**Status: the requested strict exponent improvement remains unresolved.** I prove a stronger finite inequality:
\[
\boxed{
N-3\le e\,H_N\sum_{x\le M_N}\frac{F_N(x)}x
\le e\,\mathfrak h_{M_N}H_N^2,
}
\qquad
\mathfrak h_m=\sum_{j=1}^m\frac1j.
\tag{1}
\]
Thus the denominator in the harmonic lower bound improves from order \(\log N\) to order \(\sqrt{\log N}\).

I also construct explicit finite words showing that **pair injectivity, increasing outputs at each source, source-count budgets, all longer-word distinctness constraints, the temporal size bound, and the actual time-dependent divisor-counter upper bounds together still permit**
\[
H_N=N^{1/2+o(1)}.
\]
These words do **not** satisfy the defining recurrence. Their precise failure identifies information missing from the relaxation.

The scale-flow LP has exact optimum \(h=1/2\). Under the supplied \(W_2\) inputs, the alternating branch requires
\[
\theta\ge0.366481964289\ldots,
\]
whereas the retained constraints in the high→high branch still give only
\[
\theta\ge0.289243512916\ldots.
\]

Here **PROVED** means a complete argument is supplied, possibly using explicitly retained results. **NUMERICAL** means a finite computation with its range stated. A feasible relaxation is never asserted to be a recurrence trajectory.

---

**1. Definitions and retained facts**

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_t(x)=\#\{j\le t:a(j)=x\}.
\]
This is the eligible-history recurrence in [OEIS A384336](https://oeis.org/A384336).

For a fixed \(N\ge5\), write
\[
H=\sum_x\frac{C_N(x)}x,\qquad
M=\max_{t\le N+1}a(t),\qquad
F(x)=\sum_{d\mid x}C_N(d),
\]
and introduce
\[
G=\sum_{x\le M}\frac{F(x)}x.
\]

The following elementary properties are used.

* Successive outputs of a fixed source strictly increase: between two visits its own count increases, and all other divisor counts are nondecreasing.
* Consequently, the ordered pairs \((a(t),a(t+1))\), \(2\le t\le N\), are distinct.
* Every transition \(x\to y\) satisfies
  \[
  y=F_t(x)-1<F(x).
  \]
* Since the divisor count is at most the total number of preceding positions,
  \[
  a(t+1)\le t-1,\qquad M\le N-1.
  \]
* The initial terms are \(1,2,1,1,2,4\). Thereafter the stabilized counts \(C(1)=3,C(2)=2\) prevent either \(1\) or \(2\) from returning.

For every \(Z\ge1\),
\[
\sum_{x\le Z}F(x)
=\sum_d C_N(d)\left\lfloor\frac Zd\right\rfloor
\le ZH.
\tag{2}
\]
In particular, for \(R>0\),
\[
\#\{x\le Z:F(x)>R\}\le\frac{ZH}{R}.
\tag{3}
\]

These are the ingredients of ANS-022A, lines 85–123. No \(W_2\) assumption is needed in Sections 2–5 below.

---

**2. A continuous two-step argument removes one logarithm**

**Theorem 1 — PROVED unconditionally.** For \(N\ge5\),
\[
\boxed{N-3\le eHG\le e\,\mathfrak h_MH^2.}
\tag{4}
\]

Consequently,
\[
\boxed{
H_N\ge
\sqrt{\frac{N-3}{e\,\mathfrak h_{M_N}}}
\ge
\sqrt{\frac{N-3}{e(1+\log(N-1))}}.
}
\tag{5}
\]

**Proof.** For \(u>0\), let
\[
A(u)=\#\left\{2\le t\le N-2:
\frac{a(t+2)}{a(t)}\ge u\right\}.
\]

Fix a first value \(x=a(t)\), and write \(y=a(t+1)\), \(z=a(t+2)\). Every event counted by \(A(u)\) satisfies
\[
y<F(x),\qquad F(y)>z\ge ux.
\]
By pair injectivity, the number of such events with first value \(x\) is at most the number of possible second values \(y\). Applying (3),
\[
\#\{y<F(x):F(y)>ux\}
\le\frac{(F(x)-1)H}{ux}
\le\frac{F(x)H}{ux}.
\]
Summing over first values gives
\[
\boxed{A(u)\le\frac{HG}{u}.}
\tag{6}
\]

Now set
\[
r_t=\frac{a(t+2)}{a(t)},\qquad
w_t=(1+\log r_t)_+.
\]
The untruncated logarithms telescope:
\[
\begin{aligned}
\sum_{t=2}^{N-2}(1+\log r_t)
&=N-3+\log\frac{a(N-1)a(N)}{a(2)a(3)}\\
&=N-3+\log\frac{a(N-1)a(N)}2\\
&\ge N-3.
\end{aligned}
\]
The last inequality holds at \(N=5\) by direct inspection and thereafter by the exclusion of \(1,2\). Therefore
\[
N-3\le\sum_{t=2}^{N-2}w_t.
\tag{7}
\]

Layer-cake integration and (6) yield
\[
\begin{aligned}
\sum_{t=2}^{N-2}w_t
&=\int_{1/e}^{\infty}A(u)\,\frac{du}{u}\\
&\le HG\int_{1/e}^{\infty}\frac{du}{u^2}\\
&=eHG.
\end{aligned}
\tag{8}
\]

Finally, interchanging finite sums,
\[
\begin{aligned}
G
&=\sum_{x\le M}\frac1x\sum_{d\mid x}C_N(d)\\
&=\sum_{d\le M}\frac{C_N(d)}d
       \mathfrak h_{\lfloor M/d\rfloor}\\
&\le \mathfrak h_MH.
\end{aligned}
\tag{9}
\]
This proves (4)–(5). \(\square\)

**Where the improvement occurs.** ANS-022A, lines 154–188, partitions both \(x\) and \(y\) into dyadic bins and then sums a uniform bound over the bin pairs. Equation (6) instead retains the source-dependent range \(y<F(x)\). The resulting sum is \(G\), whose exact divisor expansion costs only one logarithm.

This strengthens the finite estimate, but its fixed exponent remains
\[
H_N\ge N^{1/2-o(1)}.
\]
The supplied transfer therefore still yields only
\[
U_N\ge N^{1/(2\rho)-o(1)}.
\]

---

**3. What an extremal configuration actually needs to saturate**

The assertion in the request that the extremum makes (8) and (11) tight “at every pair of dyadic scales simultaneously” is too strong.

First, simultaneous constant-factor saturation of the superlevel estimates across many thresholds is impossible. For a fixed \(Z\), put
\[
D_j(Z)=\#\{x\le Z:F(x)>2^j\}.
\]
Then
\[
\begin{aligned}
\sum_{j\ge0}2^jD_j(Z)
&=\sum_{x\le Z}\sum_{2^j<F(x)}2^j\\
&<2\sum_{x\le Z}F(x)\\
&\le2ZH.
\end{aligned}
\tag{10}
\]
If \(D_j(Z)\ge cZH/2^j\) at \(k\) thresholds, then \(kc<2\).

Second, saturation at every scale pair is unnecessary for the exponent \(1/2\). There are only \(N^{o(1)}\) dyadic bins. A bulk concentrated at one exponent scale can already support \(N^{1-o(1)}\) distinct pairs.

The following construction makes this distinction explicit.

---

**4. An explicit chronological relaxation attaining exponent \(1/2\)**

**Proposition 2 — PROVED.** There are finite words with the prescribed first six terms and frozen counts of \(1,2\) that satisfy all of the following:

1. strictly increasing outputs at every source, for source positions \(t\ge2\);
2. the bounds
   \[
   b(t+1)\le F_t^b(b(t))-1,\qquad b(t+1)\le t-1;
   \]
3. the source-count budgets and ordered-pair injectivity;
4. distinctness of every longer word beginning at source position \(t\ge2\);
5. the exact time-dependent divisor-sum identity
   \[
   \sum_{x\le Z}F_t^b(x)
   =\sum_d C_t^b(d)\left\lfloor\frac Zd\right\rfloor
   \le ZH_t^b;
   \]

yet, at their terminal horizons,
\[
N\asymp q^2,\qquad H_N^b\asymp q\log q.
\tag{11}
\]

Thus these necessary conditions cannot imply \(H_N\ge N^{1/2+\delta}\) for any fixed \(\delta>0\).

**Construction.** Choose
\[
q\ge11,\qquad q\equiv11\pmod{12},
\]
and put
\[
r=q+1,\qquad B=\{5,\ldots,q\},\qquad n=|B|=q-4.
\]

Begin with
\[
(1,2,1,1,2,4,3,3,4,4).
\]
For each \(m=5,\ldots,q\), append the block
\[
(m,3,m,4).
\]
Append \((r,q)\).

Starting from this last \(q\), traverse the complete directed graph on \(B\), including loops, by always taking the smallest unused outgoing target of the current vertex. Stop when no outgoing edge remains.

This traversal uses all \(n^2\) edges and ends at \(q\).

To see this, a walk in a balanced directed graph can get stuck only at its starting vertex. If it stops at \(q\), all \(n\) outgoing and incoming edges of \(q\) have been used. But \(v\to q\) is the last edge in every vertex’s outgoing list. Thus every vertex has exhausted its entire list.

The complete word has
\[
N+1=4q-4+(q-4)^2,
\qquad
\boxed{N=q^2-4q+11.}
\tag{12}
\]
The final \(q\) is position \(N+1\), outside the terminal count \(C_N^b\).

**Exact terminal counts.** They are
\[
\begin{aligned}
&C_N^b(1)=3,\qquad C_N^b(2)=2,\\
&C_N^b(4)=q-1,\\
&C_N^b(x)=q-2
   &&(3\le x\le q,\ x\ne4),\\
&C_N^b(r)=1,
\end{aligned}
\tag{13}
\]
with all other counts zero. Hence
\[
\boxed{
H_N^b
=\frac{17}{4}
 +(q-2)\left(\mathfrak h_q-\frac32\right)
 +\frac1{q+1}
\sim q\log q.
}
\tag{14}
\]
Also \(M=q+1\).

**Exact superlevel sets.** For this array,
\[
F_q(x)=
3+2\mathbf1_{2\mid x}
+(q-2)\#\{d\mid x:3\le d\le q\}
+\mathbf1_{4\mid x}
+\mathbf1_{r\mid x}.
\tag{15}
\]
Thus every superlevel set is explicitly
\[
\mathcal D_R=\{x\le q+1:F_q(x)>R\}.
\]
In particular,
\[
\boxed{
\mathcal D_R=\{3,4,\ldots,q+1\}
\quad(5\le R\le q).
}
\tag{16}
\]

At the bulk value and output scales \(x,y\asymp q\), the superlevel estimate loses only logarithmic factors. The pair capacity has order \(q^2\), matching the number of bulk transitions at the level of powers.

**Transition flow between bins.** For a dyadic bin \(I_i\), set \(B_i=B\cap I_i\). During the complete-graph portion,
\[
\boxed{E_{ij}=|B_i|\,|B_j|.}
\tag{17}
\]
Every ordered pair occurs exactly once. Summing over target bins,
\[
\sum_jE_{ij}=n|B_i|,
\]
which fits the source budget
\[
\sum_{x\in B_i}C_N^b(x)=(n+2)|B_i|.
\]
Thus adding the total row budgets does not invalidate this configuration.

**Chronological and counter checks.**

During the preparation, source \(3\) outputs \(3,4,\ldots,q\); source \(4\) outputs \(3,4,5,\ldots,q+1\). Each \(m\in B\) first outputs \(3\) and then \(4\). During the graph traversal it outputs \(5,6,\ldots,q\). All these lists strictly increase.

Except for the jump from \(r\), every source \(x\ge3\) uses
\[
b(t+1)=C_t^b(x)+2.
\]
Since \(C_t^b(1)=3\), this is at most \(F_t^b(x)-1\).

At the exceptional jump \(r\to q\), the integer \(r\) is divisible by \(12\). Its divisor counter includes the accumulated counts of \(3\) and \(4\), so
\[
F_t^b(r)-1\ge2q+2>q.
\]
The temporal size bound holds throughout the preparation; all graph-traversal values have already appeared by then.

Finally, identical longer words would have identical first ordered pairs. Pair injectivity therefore establishes distinctness for every word length.

**Time-dependent harmonic mass does not force a power saving.** In fact, for every fixed \(0<\alpha<1\),
\[
\boxed{
\frac{H_{\lfloor\alpha N\rfloor}^b}{H_N^b}\longrightarrow1.
}
\tag{18}
\]

After the first \(k\) smallest graph vertices have been exhausted, the traversal has used
\[
2nk-k^2
\]
edges. Choose \(k\) to be a sufficiently small positive multiple of \(n\), depending on \(\alpha\). These vertices are exhausted before \(\alpha N\), and their contribution alone is
\[
(q-2)\sum_{x=5}^{k+4}\frac1x
=q\log q+O_\alpha(q).
\]
Comparison with (14) proves (18).

Thus even the stronger proposed premise \(H_t=o(H_N)\) for most macroscopic times fails in this relaxation. The weaker wish for a fixed-power saving fails as well.

**Exactly where this is not the recurrence.** The first discrepancy is already
\[
b(6)=4,\qquad b(7)=3,
\]
whereas the defining recurrence requires
\[
F_6^b(4)-1=3+2+1-1=5.
\tag{19}
\]
In the bulk, \(C_t^b(x)+2\) systematically omits proper-divisor contributions.

This is therefore a counterexample to an inference from the listed **necessary conditions**, not a counterexample to the recurrence. It is also not a \(W_2\) configuration: here \(U\asymp q\) and \(M\asymp q\), violating the established \(W_2\) consequence \(M\gtrsim U^2\).

The missing information is the equality governing each output, including the accumulated proper-divisor increments, rather than merely monotonicity and an upper envelope.

---

**5. Scale-flow LP, longer paths, and entropy**

The requested source-budget refinement is valid. For
\[
S_{ij}=I_i\cap\{x:F(x)>2^j\},
\]
triples with bins \(i,j,k\) satisfy
\[
\#\{\text{such triples}\}
\le
\min\left\{
|S_{ij}|\,|S_{jk}|,
\sum_{x\in S_{ij}}C_N(x),
\sum_{y\in S_{jk}}C_N(y)
\right\}.
\tag{20}
\]
The first term uses pair injectivity; the other terms count first and second positions.

Here is an explicit exponent LP incorporating the corresponding restrictions.

Consider a cyclic flow through \(r\) classes, each carrying \(N^{1-o(1)}\) visits. For class \(i\), let

* \(s_i\) be its value-scale exponent;
* \(d_i\) be its number-of-values exponent;
* \(c_i\) be its multiplicity exponent;
* \(h\) be the harmonic exponent.

Indices are taken modulo \(r\). Minimize \(h\), subject to
\[
\begin{aligned}
&0\le d_i\le s_i\le1,\qquad c_i\ge0,\\
&d_i+c_i=1,\\
&1-s_i\le h,\\
&d_i\le s_i+h-s_{i+1},\\
&c_i\le d_{i+1}.
\end{aligned}
\tag{21}
\]
These express, respectively, the supply of integers, occupancy, harmonic mass, superlevel capacity, and the number of distinct available targets per source.

The last constraint, together with \(d_i+c_i=1\), gives
\[
d_i+d_{i+1}\ge1.
\]
Summing,
\[
\sum_i d_i\ge\frac r2.
\]
The superlevel constraints give
\[
\sum_i d_i
\le\sum_i(s_i+h-s_{i+1})=rh.
\]
Therefore \(h\ge1/2\).

Conversely,
\[
\boxed{
h=s_i=d_i=c_i=\frac12
\quad\text{for every }i
}
\tag{22}
\]
satisfies every constraint. Hence
\[
\boxed{\text{The LP optimum is exactly }1/2.}
\tag{23}
\]

This conclusion is not restricted to the homogeneous cycle calculation. Theorem 1 gives the lower exponent \(1/2\) for every word satisfying the upper-envelope conditions used in its proof, and Proposition 2 supplies actual chronological words satisfying those conditions with \(H=N^{1/2+o(1)}\).

**Longer paths.** Distinct \(k\)-step words give the additional elementary capacity
\[
1\le d_i+d_{i+1}+\cdots+d_{i+k}.
\tag{24}
\]
At (22), its right side is \((k+1)/2\), so it does not strengthen the pair restriction. More fundamentally, Proposition 2 already satisfies longer-word distinctness for every length.

**Entropy.** In the graph portion of that construction, a uniformly sampled edge is uniform on \(B^2\). Thus
\[
\operatorname{Ent}(X)=\log n,\qquad
\operatorname{Ent}(X,Y)=2\log n.
\]
The full \(n^2\)-edge capacity is compatible with increasing exit lists.

A longer-word entropy improvement would need an additional constraint on the chronological dependence of successive exits. Independence of successive steps is not supplied by pair or word distinctness.

---

**6. The two \(W_2\) branches**

For this section I retain the supplied results
\[
H\le U^{\rho+o(1)},\qquad \zeta(\rho)=2,
\]
\[
U\le N^{1/2+o(1)},\qquad
U^{2-o(1)}\le M\le\min\{N,U^{2\rho+o(1)}\},
\]
and the uniform low-\(\Omega\) successor bound
\[
Q\le UN^{o(1)}.
\]
The transfer and maximum bounds are in ANS-022A, Sections 4–5; the uniform low-source bounds are retained in ANS-022B, Section 1.

Write, along a subsequence where the exponents exist,
\[
U=N^{\theta+o(1)},\qquad
H=N^{h+o(1)},\qquad
M=N^{\mu+o(1)}.
\]

**6.1 Near-alternation — PROVED from the retained inputs**

Choose \(K=O(\log\log N)\) as in ANS-019B, and call values with \(\Omega(x)>K\) high.

For \(\theta<1/2\), low→low transitions are \(o(N)\). If high→high transitions are also \(o(N)\), there are \(N/2-o(N)\) low-source positions, whose successors are at most \(Q\). Therefore
\[
H_{N+1}\ge\frac{N/2-o(N)}Q.
\]
A one-position horizon shift is harmless, so
\[
H_N\ge N^{1-\theta-o(1)}.
\tag{25}
\]

Combining this with Theorem 1 and the transfer,
\[
\max\left(\frac12,1-\theta\right)\le h\le\rho\theta.
\]
Hence
\[
\boxed{
\theta\ge
\max\left\{\frac1{2\rho},\frac1{1+\rho}\right\}
=\frac1{1+\rho}
=0.366481964289\ldots.
}
\tag{26}
\]
The request’s alternating-branch calculation is correct.

There is a useful strengthening of the branch description. The number \(L_N\) of low-source positions always satisfies
\[
L_N\le A_{N+1}(Q)\le QH_{N+1}
\le U^{1+\rho+o(1)}.
\tag{27}
\]
Thus if
\[
\theta<\frac1{1+\rho},
\]
then \(L_N=o(N)\), and consequently
\[
D_{HH}=N-o(N).
\tag{28}
\]
In that range the surviving branch has almost exclusively high→high transitions, rather than merely a positive density of them.

**6.2 The superlinear proper-divisor budget — PROVED**

Let \(\mathcal V_H\) be the distinct visited high sources, and define
\[
P_H=\sum_{x\in\mathcal V_H}
      \sum_{\substack{d\mid x\\3\le d<x}}C_N(d),
\qquad R_H=|\mathcal V_H|.
\]
Suppose the uniform prefix density bound is
\[
\#\{m\le z:\Omega(m)>K\}\le\varepsilon z
\qquad(z\le N).
\tag{29}
\]

For a fixed source, distinct own outputs use distinct counter levels. Since
\[
F(x)-1=C_N(x)+P(x)+2+2\mathbf1_{2\mid x},
\]
summing the high-output capacities gives
\[
D_{HH}\le\varepsilon(N+P_H+4R_H)
\le\varepsilon(P_H+5N).
\]
Consequently,
\[
\boxed{
P_H\ge\frac{D_{HH}}{\varepsilon}-5N.
}
\tag{30}
\]

On the other hand, reversing the divisor sum,
\[
\begin{aligned}
P_H
&=\sum_{d\ge3}C_N(d)
 \#\{x\in\mathcal V_H:d\mid x,\ d<x\}\\
&\le\sum_{d\ge3}C_N(d)\left\lfloor\frac Md\right\rfloor\\
&\le MH.
\end{aligned}
\tag{31}
\]

If \(D_{HH}\ge cN\), these imply
\[
H\ge\frac{cN/\varepsilon-5N}{M}.
\tag{32}
\]
Using the established \(M\le TH^2\), \(T=N^{o(1)}\), also gives
\[
H^3\ge\frac{cN/\varepsilon-5N}{T}.
\tag{33}
\]

At the supplied cutoff, \(\varepsilon^{-1}\) is subpower; it can in particular be a prescribed fixed power of \(\log N\). Therefore (33) has fixed harmonic exponent \(1/3\), which is weaker than Theorem 1.

**6.3 Exact optimization of the retained scalar constraints**

The constraints include
\[
\begin{aligned}
&h\ge\frac12,\qquad \theta\le h\le\rho\theta,
   \qquad 0\le\theta\le\frac12,\\
&2\theta\le\mu\le1,\qquad \mu\le2h,\\
&\mu+h\ge1.
\end{aligned}
\tag{34}
\]
The last line is the fixed-power consequence of the incidence budget; it is also implied by ordinary occupancy \(N\le MH\).

Minimizing \(\theta\) gives the exact value
\[
\boxed{\theta_{\min}=\frac1{2\rho}.}
\tag{35}
\]
The lower bound follows from \(h\ge1/2\) and \(h\le\rho\theta\). A feasible point is
\[
\boxed{
h=\frac12,\qquad
\theta=\frac1{2\rho},\qquad
\mu=\frac1\rho.
}
\tag{36}
\]

Numerically,
\[
\mu+h-1
=\frac1\rho-\frac12
=0.0784870258316\ldots>0.
\tag{37}
\]
Thus even when the maximum is placed at its minimum permitted exponent \(2\theta\), the incidence upper bound allows
\[
P_H\le N^{1.078487\ldots+o(1)},
\]
whereas the necessary budget is only \(N^{1+o(1)}\). Every fixed polylogarithmic factor fits inside this positive exponent gap.

This is a feasible point of the **retained scalar relaxation**, not a construction satisfying \(W_2\).

**Why the refined theorem does not reverse this comparison.** Theorem 1 supplies
\[
N-3\le eHG.
\]
A large proper-divisor budget supplies a lower bound on \(G\), since
\[
G\ge P_H/M.
\]
Substituting this lower bound into the right side to obtain a stronger upper bound is invalid. Specifically,
\[
N\le eHG,\quad G\ge P_H/M
\]
does **not** imply \(N\le eHP_H/M\).

A useful closure would require an upper bound on the incidence budget, or a stronger restriction on which counter levels become actual own outputs. Its superlinearity alone provides neither.

---

**7. Numerical audits and measured slack**

All computations below are **NUMERICAL**, without imposing \(W_2\).

The independent program `audit.py` (not included here) generated the actual sequence through **300,000 source positions and one additional successor**. It checked:

* agreement with direct eligible-history counting through term **1,001**;
* increasing source outputs across **299,999 transitions**;
* the prefix counter-sum bounds at every integer cutoff through each audited maximum;
* all dyadic triple-capacity inequalities, including source and target count budgets;
* distinct words of \(2,3,5\) steps;
* the proper-divisor incidence identity in both summation orders;
* the high-output budget inequalities for \(K=4,6,8\).

The saved result and captured standard output were checked for equality.

**7.1 Original and improved harmonic bounds**

The following ratios are the indicated upper bound divided by \(N-3\).

| \(N\) | \(U_N\) | \(H_N\) | \(M_N\) | \(8L^2H^2/(N-3)\) | \(e\mathfrak h_MH^2/(N-3)\) |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 147 | 313.367774 | 1,494 | 9,508.551 | 210.587 |
| 100,000 | 669 | 1,481.308206 | 9,715 | 34,407.249 | 582.090 |
| 300,000 | 1,448 | 3,205.261386 | 23,827 | 61,642.820 | 991.953 |

The stronger bound improves the old numerical right side by factors \(45.15\), \(59.11\), and \(62.14\), respectively. Considerable slack remains.

The separate program `verify_continuous.py` (not included here) generated **3,001 terms directly from eligible history**. It checked the continuous proof’s inequalities for every \(5\le N\le1,000\), and additionally at \(N=3,000\).

**7.2 Source-count capacities materially reduce finite slack**

Let
\[
B=A_0+\sum_{r\ge1}A_r
\]
be the actual dyadic balance quantity from ANS-022A. Sum the candidate capacities over \(i,j,r\), restricting \(i+r\) to an available value bin.

“Budget capacity” means the minimum in (20), with the third-bin threshold \(i+r\).

| \(N\) | \(B/(N-3)\) | Full-set product capacity /\(B\) | Visited-set product capacity /\(B\) | Budget capacity /\(B\) |
|---:|---:|---:|---:|---:|
| 10,000 | 1.576 | 22.004 | 18.700 | 5.471 |
| 100,000 | 1.744 | 49.458 | 41.460 | 6.382 |
| 300,000 | 1.820 | 75.333 | 65.161 | 6.843 |

Thus the requested multiplicity budgets are useful quantitatively. Proposition 2 explains why their incorporation alone cannot force a larger fixed exponent.

**7.3 Temporal harmonic mass**

For the actual sequence:

| \(N\) | \(H_{\lfloor N/10\rfloor}/H_N\) | \(H_{\lfloor N/4\rfloor}/H_N\) | \(H_{\lfloor N/2\rfloor}/H_N\) |
|---:|---:|---:|---:|
| 10,000 | 0.217431 | 0.399670 | 0.638433 |
| 100,000 | 0.211548 | 0.386776 | 0.622664 |
| 300,000 | 0.203198 | 0.378720 | 0.616676 |

These are finite constant-factor differences. They do not establish a fixed-power gap between \(H_t\) and \(H_N\).

**7.4 Explicit relaxation checks**

The construction in Proposition 2 was audited at the following parameters. Every asserted upper-envelope, monotonicity, time, count, and word-distinctness check passed.

| \(q\) | \(N\) | \(H_N^b\) | \(H_{\lfloor N/2\rfloor}^b/H_N^b\) |
|---:|---:|---:|---:|
| 11 | 88 | 18.012229 | 0.683646 |
| 47 | 2,032 | 136.479206 | 0.740669 |
| 191 | 35,728 | 823.022980 | 0.805783 |
| 767 | 585,232 | 4,380.322277 | 0.849336 |

The program also records recurrence mismatches; it does not mistake these words for actual sequence prefixes.

Exact rational primal and summed-constraint certificates were checked for cycle lengths \(1,\ldots,8\), with the longer-path constraints for \(2,\ldots,8\) steps. Every certified optimum was \(1/2\). The proof in Section 5 covers arbitrary cycle length.

**7.5 Incidence-budget slack**

At \(N=300,000\), using
\[
\varepsilon=\max_{z\le M}
\frac{\#\{x\le z:\Omega(x)>K\}}z,
\]
the audit found:

| \(K\) | \(D_{HH}\) | \(P_H\) | \(MH/P_H\) | \(\varepsilon(N+P_H+4R_H)/D_{HH}\) |
|---:|---:|---:|---:|---:|
| 4 | 8,282 | 20,239,476 | 3.773 | 502.565 |
| 6 | 386 | 6,252,569 | 12.214 | 803.636 |
| 8 | 11 | 1,347,854 | 56.662 | 1,447.598 |

These fixed cutoffs are diagnostics, not the asymptotic choice \(K=C\log\log N\). At these horizons, the loss in converting available counter levels into actual high own outputs is especially large.

---

**8. Referee verdicts and exact failing steps**

| Location and quoted step | Verdict | Explanation or repair |
|---|---|---|
| ANS-022A, lines 97–111: counter-sum identity and superlevel bound | **CORRECT** | Equations (2)–(3) give the complete argument. |
| ANS-022A, lines 174–182: multiply the two superlevel cardinalities using pair injectivity | **CORRECT** | Valid, but discards source-dependent output ranges and multiplicity budgets. |
| ANS-022A, lines 186–189: sum over \(L^2\) bin pairs | **CORRECT, quantitatively improvable** | The continuous argument replaces the squared logarithmic loss by one logarithm. |
| ANS-022A, lines 192–219: two-step temporal balance | **CORRECT** | Section 2 uses the same balance without dyadic rounding. |
| The request: inequalities are tight “at every pair of dyadic scales simultaneously” | **WRONG as a literal saturation claim** | Equation (10) prevents uniform constant-factor saturation over many thresholds. Exponent saturation needs only a bulk scale, not simultaneous equality everywhere. |
| The request: retain \(F_t\), with “\(H_t\ll H_N\) for most \(t\)” | **GAP as a route to a power gain** | The time-dependent identities are correct; the required harmonic separation is unproved for the actual recurrence. Proposition 2 satisfies those identities while \(H_{\alpha N}/H_N\to1\). |
| The request: distinct longer words and total source budgets | **CORRECT facts; insufficient alone** | The chronological construction satisfies both. |
| The request: minimum of product capacity and source-count budget | **CORRECT with the appropriate superlevel restrictions** | Equation (20) supplies a precise version, including a target-count bound. Its exponent LP still has optimum \(1/2\). |
| The request: alternating threshold \(0.3665\) | **CORRECT** | Equation (26) proves the stated combination. |
| The request: \(H_N\) and \(U_N\) have the stated asymptotic orders | **HEURISTIC, not established by the finite data** | No such asymptotic estimate is used in a proof here. |
| Attempt: replace the recurrence by increasing outputs below \(F_t(x)-1\) | **GAP if used to construct a genuine trajectory** | The first explicit failure is (19): at \(t=6\), the required output is \(5\), while the relaxation outputs \(3\). |
| Attempt: insert a lower incidence bound into the right side of \(N\le eHG\) | **WRONG inference** | A lower bound on \(G\) cannot replace \(G\) in an upper bound for \(N\). |

The remaining difficulty is therefore specific: **the simultaneous equality constraints governing proper-divisor counter increments have not been converted into an aggregate saving beyond these capacity bounds.**

---

**9. Search, execution, and unresolved conclusions**

Observed timestamps were **2026-12-05 23:51:44 JST** and **2026-12-06 00:03:10 JST**, read using `TZ=Asia/Tokyo date`.

External identifier searches covered:

* OEIS A384336;
* `"A384336" site:arxiv.org`;
* `"A384336" site:github.com/the-omega-institute/trureturing`;
* `"A384336" site:github.com/lefttosolve2/open-math-agents/pull`.

The OEIS entry was accessible. The three separately repeated targeted searches returned no results. These were limited identifier searches, not exhaustive literature or pull-request audits. No novelty or priority claim is made.

Reproduction artifacts: `audit.py`, `audit_results.json`, `audit_stdout.json`, `refine.py`, `refined_results.json`, `verify_continuous.py`, and `continuous_results.json` (not included here). Final saved-result consistency checks passed.

**Proved outcome:** the unconditional bound improves to
\[
\boxed{H_N\ge\sqrt{\frac{N-3}{e\,\mathfrak h_{M_N}}}.}
\]
The proposed upper-envelope and flow relaxation has exact harmonic exponent \(1/2\). A strict improvement for the actual recurrence, exclusion of the high→high \(W_2\) branch, and recurrence of \(5\) remain unproved.