> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2 and §3 up to (14) were checked by Claude (`ANS-024-claude-referee-of-ANS-019-022.md`): correct. **§1, §4–§8 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-021A — A \(2/5\) harmonic exponent and sharper constraints on the two escape regimes**

**Status: partial positive result.** The harmonic lower exponent can be raised from \(1/4\) to \(2/5\), without assuming \(W_2\):

\[
\boxed{H_N\ge N^{2/5-o(1)}.}
\]

Consequently, the supplied transfer under \(W_2\) gives

\[
\boxed{
W_2\Longrightarrow
U_N\ge N^{2/(5\rho)-o(1)},
\qquad \zeta(\rho)=2.
}
\]

The exponent is **numerically**
\[
\frac{2}{5\rho}=0.23139481033262466648\ldots.
\]

The requested bilinear capacity estimate is obtainable. However, its asserted square-root consequence needs an additional bound on the maximum value. In the alternating regime, a separate argument does give \(H_N\ge N^{1-\theta-o(1)}\), and the small-value exponent satisfies the stronger necessary condition

\[
\boxed{
\frac1{1+\rho}\le\beta\le\theta<\frac12,
\qquad
\frac1{1+\rho}=0.36648196428906934686\ldots.
}
\]

Neither escape regime is excluded. In particular, this answer does **not** prove that \(W_2\) is impossible or that \(5\) recurs.

---

**1. Definitions and retained conditional inputs**

Use the defining recurrence

\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_N(x)=\#\{t\le N:a(t)=x\}.
\]

This is equivalent to counting divisors in the eligible history through \(t-1\), as in [OEIS A384336](https://oeis.org/A384336).

Throughout the unconditional argument, fix \(N\ge5\) and write

\[
H=H_N=\sum_x\frac{C_N(x)}x,\qquad
M=\max_{1\le t\le N+1}a(t),\qquad
T=\max_{1\le t\le N}\tau(a(t)).
\]

Define the unshifted terminal counter

\[
F(x)=\sum_{d\mid x}C_N(d).
\]

Thus an observed transition \(x=a(t)\to y=a(t+1)\), \(t\ge2\), satisfies

\[
y=F_t(x)-1<F(x).
\]

For \(x\ge3\), this is consistent with the existing notation

\[
L_N(x)=F(x)-1=b_x+C_N(x)+P_N(x),
\]
where
\[
b_x=2+2\mathbf1_{2\mid x},
\qquad
P_N(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d).
\]

The counts of \(1,2\) are \(3,2\) from time \(5\) onward, so their contribution to \(H_N\) is exactly \(4\).

For the conditional deductions, I retain the supplied \(W_2\) results:

\[
U_N=C_N(3),\qquad V_N=C_N(4)\sim\sqrt{U_N},
\]
\[
U_N\le N^{1/2+o(1)},
\]
and, for every fixed \(s>\rho\),
\[
H_N\le (U_N+1)^sN^{o(1)},\qquad
A_N(X):=\sum_{x\le X}C_N(x)
\le (U_N+1)X^sN^{o(1)}.
\tag{1}
\]

At a fixed-multiple cutoff \(K=O(\log\log N)\), the supplied uniform bounds also give

\[
C_N(x),\ L_N(x)\le (U_N+1)N^{o(1)}
\quad\text{when }\Omega(x)\le K,
\tag{2}
\]
and
\[
\#\{t\le N:a(t)\notin 3\mathbb N\cup4\mathbb N,\ 
\Omega(a(t))\le K\}
\le(U_N+1)N^{o(1)}.
\tag{3}
\]

These inputs are located in ANS-019A, lines 323–429, 469–499 and 652–660, and ANS-019B, Proposition 4. The new arguments below do not assume stronger occupancy estimates.

---

**2. A bilinear capacity estimate — PROVED unconditionally**

Two elementary identities retain the harmonic weight:

\[
\sum_{x\le Z}F(x)
=
\sum_d C_N(d)\left\lfloor\frac Zd\right\rfloor
\le ZH,
\tag{4}
\]
and
\[
\sum_{x\le M}\frac{F(x)}x
=
\sum_d\frac{C_N(d)}d
\sum_{m\le M/d}\frac1m
\le H\mathfrak h_M,
\tag{5}
\]
where \(\mathfrak h_M=\sum_{j\le M}1/j\).

The crucial improvement is to use the actual counter superlevel set

\[
\mathcal D_R=\{x\le M:F(x)>R\}
\]
instead of replacing it immediately by a union of multiples of heavy divisors.

By (4), for every \(Z>0\),

\[
\boxed{
\#(\mathcal D_R\cap[1,Z])\le \frac{ZH}{R}.
}
\tag{6}
\]

This bound is valid also when \(Z>M\).

Successive outputs of a fixed source are strictly increasing: between two own visits its counter increases by at least one. Therefore the ordered pairs

\[
(a(t),a(t+1)),\qquad t\ge2,
\]
are distinct.

Consider \(2\le t\le N-2\), giving \(N-3\) pairs. If both

\[
a(t+1)>R,\qquad a(t+2)>R,
\]
then both entries of \((a(t),a(t+1))\) belong to \(\mathcal D_R\).

At most \(RH\) positions through time \(N\) have value at most \(R\). Hence at most \(2RH\) of these pairs fail the two displayed conditions.

For a source \(x\in\mathcal D_R\), its actual number of internal transitions is bounded by

\[
\min\left\{
C_N(x),\
\#\bigl(\mathcal D_R\cap[1,F(x)-1]\bigr)
\right\}.
\tag{7}
\]

Consequently,

\[
\begin{aligned}
N-3
&\le 2RH+
\sum_{x\in\mathcal D_R}
\min\left\{
C_N(x),\
\#\bigl(\mathcal D_R\cap[1,F(x)-1]\bigr)
\right\}\\
&\le 2RH+\frac HR\sum_{x\in\mathcal D_R}F(x)\\
&\le 2RH+\frac{MH^2}{R}.
\end{aligned}
\]

Thus

\[
\boxed{
N-3\le 2RH+\frac{MH^2}{R}
\qquad(R>0).
}
\tag{8}
\]

This is the requested bilinear form, with no divisor-function or logarithmic loss.

Choosing \(R=\sqrt{MH/2}\) gives

\[
\boxed{
(N-3)^2\le 8MH^3.
}
\tag{9}
\]

The same calculation with the source weight retained gives

\[
\boxed{
\sum_{\substack{2\le t\le N-2\\
a(t),a(t+1)\in\mathcal D_R}}
\frac1{a(t)}
\le \frac{H^2\mathfrak h_M}{R}.
}
\tag{10}
\]

Indeed, apply (6) row by row and then (5).

For comparison, the original heavy-divisor cover
\[
\mathcal B_R
=\{x\le M:\exists d\mid x,\ C_N(d)>R/T\}
\]
gives, by exactly the same row calculation,
\[
N-3\le 2RH+\frac{MTH^2}{R}.
\]
The actual counter superlevel set removes this extra \(T\).

**The exponent issue in the request.** Equation (8), together with only \(M\le N\), gives

\[
H\gg N^{1/3},
\]
not \(N^{1/2}\). For example, the scalar sizes
\[
M=N,\qquad H=N^{1/3},\qquad R=N^{2/3}
\]
satisfy the proposed inequality at the level of powers. This is an algebraic counterexample to the claimed implication, not a sequence trajectory.

The linear capacity is therefore available. The remaining issue is the maximum-value factor \(M\).

---

**3. Controlling the maximum and obtaining \(2/5\) — PROVED unconditionally**

First, pair injectivity gives a useful incoming-degree bound.

For \(y\ge3\), every occurrence counted by \(C_N(y)\) has a predecessor. These predecessors are distinct as values: two equal predecessors producing \(y\) would repeat an ordered pair. Each such predecessor \(x\) satisfies \(F(x)>y\). Therefore, by (4),

\[
yC_N(y)
\le \sum_{\text{these predecessors }x}F(x)
\le MH.
\tag{11}
\]

For \(y=1,2\), the same inequality follows directly from their frozen counts and \(H\ge4,\ M\ge4\). Thus

\[
\boxed{yC_N(y)\le MH\quad\text{for every }y.}
\tag{12}
\]

The maximum \(M\ge4\) is generated by some source \(x=a(t)\), \(t\le N\), so \(M<F(x)\). Cauchy–Schwarz and (12) give

\[
\begin{aligned}
M^2
&\le F(x)^2\\
&=
\left(\sum_{d\mid x}
\sqrt{\frac{C_N(d)}d}\sqrt{dC_N(d)}\right)^2\\
&\le
\left(\sum_{d\mid x}\frac{C_N(d)}d\right)
\left(\sum_{d\mid x}dC_N(d)\right)\\
&\le H\cdot \tau(x)MH\\
&\le TMH^2.
\end{aligned}
\]

Cancelling \(M\) proves

\[
\boxed{M\le TH^2.}
\tag{13}
\]

Combining (9) and (13),

\[
(N-3)^2\le 8TH^5.
\]

Hence the explicit finite-prefix theorem is

\[
\boxed{
H_N\ge
\left(\frac{(N-3)^2}{8T}\right)^{1/5},
\qquad
T=\max_{t\le N}\tau(a(t)).
}
\tag{14}
\]

Every generated value through \(N+1\) is at most \(N-1\), and the elementary divisor estimate gives \(T=N^{o(1)}\). For completeness, for every \(\epsilon>0\), sufficiently large primes satisfy
\[
v+1\le 2^v\le p^{\epsilon v};
\]
the finitely many smaller primes can each be handled with a constant times \(p^{\epsilon v}\). Multiplication gives \(\tau(n)\ll_\epsilon n^\epsilon\).

Therefore

\[
\boxed{H_N\ge N^{2/5-o(1)}.}
\tag{15}
\]

Combining with (1), for each fixed \(s>\rho\),

\[
U_N\ge N^{2/(5s)-o(1)}.
\]

Letting \(s\downarrow\rho\) proves the conditional exponent stated at the beginning.

There is also a modest refinement of the emitter-predecessor restrictions. Choose a fixed

\[
\frac29<a<\frac{2}{5\rho}.
\]

Then \(U_t\ge t^a\) eventually. A sufficiently late fresh-composite predecessor of \(3\) has every prime factor exceeding \(U_t+2\). Five prime factors would force its size above \(t^{5a}>t\). Thus

\[
\boxed{\Omega(x)\le4}
\]
for those predecessors.

Similarly, the supplied classification of composite predecessors of \(4\) excludes prime factors below \(V_t-O(1)\). Since \(V_t=t^{a/2-o(1)}\), nine prime factors are impossible. Including prime predecessors,

\[
\boxed{\Omega(x)\le8}
\]
at every sufficiently late transition \(x\to4\).

These restrictions do not bound the number of other low-\(\Omega\) multiples of \(3\).

**What would reach the square-root harmonic exponent?** More generally, (9) and an estimate \(M\le H^{q+o(1)}\) would give

\[
H\ge N^{2/(3+q)-o(1)}.
\tag{16}
\]

The proved value is \(q=2\). A sufficient missing estimate is \(q=1\):

\[
M\le HN^{o(1)}.
\tag{17}
\]

It would yield \(H\ge N^{1/2-o(1)}\). It is not proved here. The two established inequalities (9), (13) permit the exponent configuration \(H=N^{2/5}\), \(M=N^{4/5}\), so their algebra alone stops at \(2/5\).

---

**4. The alternating regime: harmonic mass and the temporal size restriction**

Assume \(W_2\) and, along the horizons under consideration,

\[
U_N\le N^\theta,\qquad \theta<\frac12.
\tag{18}
\]

Use a sufficiently large fixed-multiple cutoff \(K=O(\log\log N)\). Write \(L,H\) for low and high \(\Omega\), and \(D_{LL},D_{LH},D_{HL},D_{HH}\) for transition counts.

The supplied bounds give
\[
D_{LL}\le N^{2\theta+o(1)}=o(N).
\]
If additionally \(D_{HH}=o(N)\), binary flow balance gives

\[
D_{LH}=D_{HL}=(1/2+o(1))N.
\]

Almost all high positions then have value at most

\[
Q_N=(U_N+1)N^{o(1)}.
\]

Their harmonic contribution immediately yields

\[
H_N\ge \frac{N/2-o(N)}{Q_N},
\]
and therefore

\[
\boxed{H_N\ge N^{1-\theta-o(1)}.}
\tag{19}
\]

In particular, this regime supplies more than a square-root harmonic exponent for every fixed \(\theta<1/2\).

Combining (19) with \(H_N\le N^{\rho\theta+o(1)}\),

\[
1-\theta\le\rho\theta,
\]
so

\[
\boxed{\theta\ge\kappa:=\frac1{1+\rho}.}
\tag{20}
\]

The size constraint on the small class can be strengthened further by using the separate \(3\)- and \(4\)-emitter scales.

**Almost all low positions are multiples of \(3\) — PROVED under \(W_2\).**

If \(4\mid x,\ 3\nmid x,\ \Omega(x)\le K\), every divisor of \(x\) either is a multiple of \(4\) avoiding \(3\), or lies outside \(S=3\mathbb N\cup4\mathbb N\). ANS-019A, lines 652–660, therefore gives

\[
L_N(x)\le(V_N+1)N^{o(1)}.
\]

Inject these low source positions into their successor positions and apply (1). For fixed \(\rho<s<2\), their total number is at most

\[
(U_N+1)(V_N+1)^sN^{o(1)}
\le U_N^{1+s/2}N^{o(1)}
\le N^{1/2+s/4+o(1)}
=o(N).
\tag{21}
\]

The low positions outside \(S\) are \(o(N)\) by (3). Hence all but \(o(N)\) low positions are divisible by \(3\).

The limiting exponent in (21) is **numerically**

\[
\frac12+\frac{\rho}{4}=0.9321618097495459\ldots<1.
\]

**A temporal counting lemma — PROVED under \(W_2\).**

For \(Y\ge1\), let

\[
E_3(Y)=
\#\{6\le t\le N:3\mid a(t),\ a(t+1)\le Y\}.
\]

At every such event,

\[
a(t+1)=L_t(a(t))\ge U_t+2.
\]

Thus these events all occur before \(U_t\) exceeds \(Y\). Let \(T_Y\le N\) be the last time with \(U_{T_Y}\le Y\); if necessary take \(T_Y=N\). Their targets lie through \(T_Y+1\), where \(U_{T_Y+1}\le Y+1\). Consequently, for every fixed \(s>\rho\),

\[
\begin{aligned}
E_3(Y)
&\le A_{T_Y+1}(Y)\\
&\le YH_{T_Y+1}\\
&\le Y(Y+2)^sN^{o(1)}.
\end{aligned}
\]

Therefore

\[
\boxed{E_3(Y)\le(Y+2)^{s+1}N^{o(1)}\qquad(s>\rho).}
\tag{22}
\]

Uniformity in the shorter horizon is harmless: the maximum through \(N\) of a fixed subpower error remains \(N^{o(1)}\).

Now suppose almost all small high positions in the alternating regime are at most

\[
Y=N^{\beta+o(1)},\qquad \beta\le\theta.
\]

Almost all are preceded by a low multiple of \(3\), by (21). Thus \(E_3(Y)\ge N/2-o(N)\). Applying (22) and then letting \(s\downarrow\rho\),

\[
\boxed{\beta\ge\kappa=\frac1{1+\rho}.}
\tag{23}
\]

More precisely, for every fixed \(\delta>0\), all but \(o(N)\) small high positions have size at least

\[
N^{\kappa-\delta}.
\]

This is substantially stronger than the request’s necessary condition \(\beta\ge1-\rho/2\).

The resulting necessary window is

\[
\boxed{
\kappa\le\beta\le\theta<\frac12.
}
\tag{24}
\]

If \(H_N=N^{h+o(1)}\) along a subsequence, the accompanying harmonic inequalities are

\[
\boxed{1-\beta\le h\le\rho\theta.}
\tag{25}
\]

The ordinary occupancy inequality additionally gives \(1\le\theta+\rho\beta\). It is automatically satisfied throughout (24).

These are the exact surviving exponent constraints from the inequalities established here; they are not a claim that a trajectory realizing every point in the window exists.

---

**5. Sizes and proper-divisor budgets in the alternating regime**

The large class has a stronger typical lower bound than merely \(x>Q_N\).

Consider the \(N/2-o(N)\) good transitions from small high values \(y\le Y\) to large low values \(x\). Pair injectivity permits at most \(YX\) such transitions with \(x\le X\). Hence, for every fixed \(\delta>0\), all but \(o(N)\) large-class positions satisfy

\[
\boxed{x>N^{1-\beta-\delta}.}
\tag{26}
\]

Similarly, each large value has at most \(Y\) distinct good successors in the small class. Thus at least \(N^{1-\beta-o(1)}\) distinct large values are required. Pigeonholing the small-class visits gives

\[
\boxed{
\max_{y\le Y}C_N(y)\ge N^{1-\beta-o(1)}.
}
\tag{27}
\]

The exact counter relation supplies the upper bound

\[
x=L_t(y)
=b_y+C_t(y)+P_t(y)
\le F(y)
\le yH_N
\le YH_N.
\tag{28}
\]

Using the available harmonic upper bound gives

\[
x\le N^{\beta+\rho\theta+o(1)}.
\]

But (24) implies

\[
\beta+\rho\theta\ge(1+\rho)\beta\ge1.
\]

Thus this upper bound does not improve the trivial \(x\le N\). This is the precise failing step in trying to shrink the large class by its generating counter.

There is nevertheless an additional necessary incidence condition.

Let

\[
\mathcal B=\{y\le Y:\Omega(y)>K,\ C_N(y)>0\},
\qquad
m_{\mathcal B}=\sum_{y\in\mathcal B}C_N(y)=N/2-o(N).
\]

All but \(o(N)\) outputs of these sources are low multiples of \(3\). Let \(e_y\) count the remaining outputs. Then \(\sum e_y=o(N)\). Since the outputs of a fixed \(y\) are distinct,

\[
C_N(y)-e_y\le\left\lfloor\frac{L_N(y)}3\right\rfloor.
\]

Summing and using \(L_N(y)=b_y+C_N(y)+P_N(y)\),

\[
\sum_{y\in\mathcal B}P_N(y)
\ge2m_{\mathcal B}-4|\mathcal B|-3\sum e_y
=N-o(N),
\tag{29}
\]
because \(|\mathcal B|\le Y=o(N)\).

The contribution from low-\(\Omega\) proper divisors is at most

\[
\begin{aligned}
\sum_{y\in\mathcal B}
\sum_{\substack{d\mid y,\ d<y\\\Omega(d)\le K\\d\ge3}}C_N(d)
&\le
Y\sum_{\Omega(d)\le K}\frac{C_N(d)}d\\
&\le YU_NN^{o(1)}\\
&\le N^{\beta+\theta+o(1)}
=o(N).
\end{aligned}
\tag{30}
\]

Here the harmonic low-\(\Omega\) bound follows directly from (2) and \(\sum_{d\le N}1/d=O(\log N)\).

Therefore

\[
\boxed{
\sum_{\substack{y\in\mathcal B,\ d\in\mathcal B\\d\mid y,\ d<y}}
C_N(d)\ge N-o(N).
}
\tag{31}
\]

So near-alternation requires a large proper-divisor incidence budget **within the small high-\(\Omega\) class itself**, even though temporal high→high transitions are negligible.

This remains compatible with the bound \(P_{\mathcal B}\le YH_N\). A visit to a small divisor can update several larger counters; the supplied lifetime bounds do not uniformly control this growing-complexity class.

For example, the exponent choices

\[
\theta=\beta=0.4,\qquad h=0.6,
\qquad\text{bulk large-value exponent }0.6
\]
satisfy all the displayed exponent inequalities. This is only a consistency check of the estimates, not a constructed \(W_2\) trajectory.

Thus “small” is compatible with the surviving structure: its relevant exponent is between approximately \(0.3665\) and \(0.5\), while the large class typically has exponent at least \(1-\beta>0.5\).

---

**6. Regime (a): many high→high transitions**

Choose \(K=C\log\log N\), with \(C\) sufficiently large that

\[
\#\{m\le z:\Omega(m)>K\}\le\varepsilon_N z
\quad(1\le z\le N),
\tag{32}
\]
where \(\varepsilon_N\le(\log N)^{-A}\) for any prescribed fixed \(A\).

For a source \(x\), let \(c_H(x)\) count its high-\(\Omega\) outputs. Distinct own outputs occupy distinct counter levels, so

\[
c_H(x)\le\varepsilon_N L_N(x).
\tag{33}
\]

Let \(\mathcal V_H\) be the active high-source values and

\[
P_H=\sum_{x\in\mathcal V_H}P_N(x).
\]

If \(D_{HH}\ge cN\), then (33) gives

\[
D_{HH}
\le\varepsilon_N
\left(
\sum_{x\in\mathcal V_H}C_N(x)+P_H+
\sum_{x\in\mathcal V_H}b_x
\right)
\le\varepsilon_N(5N+P_H).
\]

Hence

\[
\boxed{
P_H\ge\frac{cN}{\varepsilon_N}-5N.
}
\tag{34}
\]

The incidence identity remains

\[
P_H
=
\sum_{d\ge3}C_N(d)
\#\{x\in\mathcal V_H:d\mid x,\ d<x\}
\le MH_N.
\tag{35}
\]

The harmonic version is more informative about source sizes. From (5) and (33),

\[
\boxed{
W_{HH}:=
\sum_{\substack{6\le t\le N\\H\to H}}\frac1{a(t)}
\le\varepsilon_N H_N\mathfrak h_M.
}
\tag{36}
\]

Thus the harmonic mean of the \(HH\)-source values is at least

\[
\frac{D_{HH}}{W_{HH}}
\ge
\frac{cN}{\varepsilon_NH_N\mathfrak h_M}.
\tag{37}
\]

Also, for every \(X>0\),

\[
\#\{HH\text{ transitions with source }\le X\}
\le X\varepsilon_NH_N\mathfrak h_M.
\tag{38}
\]

Under \(H_N\le N^{\rho\theta+o(1)}\), all but \(o(N)\) \(HH\) transitions therefore have source exceeding

\[
\boxed{N^{1-\rho\theta-\delta}}
\tag{39}
\]
for every fixed \(\delta>0\).

Unlike regime (b), these sources are not bounded above by \(U_NN^{o(1)}\). There is no contradiction between their being large and their successors having high \(\Omega\).

One further distinction is useful. The total number of low positions satisfies

\[
\mathcal L_N
\le A_{N+1}(Q_N)
\le U_N^{1+\rho+o(1)}.
\tag{40}
\]

Therefore, if

\[
\theta<\kappa=\frac1{1+\rho},
\]
then \(\mathcal L_N=o(N)\), and necessarily

\[
\boxed{D_{HH}=N-o(N).}
\tag{41}
\]

In this range, regime (a) must consist overwhelmingly of high→high transitions. Equation (39) also puts almost all their sources above the low-successor scale \(Q_N\).

To display the remaining exponent slack, suppose along a subsequence

\[
H_N=N^{h+o(1)},\qquad M=N^{m+o(1)}.
\]

The established necessary inequalities are

\[
\boxed{
m+3h\ge2,\qquad
m\le2h,\qquad
m\le1,\qquad
h\le\rho\theta.
}
\tag{42}
\]

The positive-density incidence condition additionally requires \(m+h\ge1\), with a logarithmic margin from (34). These inequalities force

\[
h\ge\frac25,\qquad
\theta\ge\frac{2}{5\rho},
\]
but do not force \(\theta\ge\kappa\).

For instance,

\[
\theta=0.25,\qquad h=0.425,\qquad m=0.8
\]
satisfies them strictly where needed:
\[
m+3h=2.075,\quad m<2h,\quad
h<\rho\theta,\quad m+h=1.225.
\]

The allowable incidence budget then has a positive power of slack over \(N\), enough to absorb every fixed logarithmic factor in (34). Again, this demonstrates consistency of the inequalities only.

---

**7. Referee verdicts and exact failing lines**

| Location | Verdict | Finding |
|---|---|---|
| The request: exact counter outputs and increasing own outputs | **CORRECT** | These facts hold unconditionally after excluding the exceptional first transition. |
| The request: “targets \(>R\) are again sources in \(B\)” | **GAP; repaired** | A large target alone need not belong to the cover. Its own successor must also exceed \(R\). The two exclusions cost at most \(2RH\). |
| The request: proposed bilinear capacity | **CORRECT as a target; proved** | Equation (8) establishes \(N-3\le2RH+MH^2/R\). |
| The request: this form “would give \(H\ge N^{1/2-o(1)}\)” | **WRONG as an algebraic implication** | With only \(M\le N\), it gives exponent \(1/3\). Controlling \(M\) by (13) raises this to \(2/5\). |
| The request: small-class visits give \(H\ge N^{1-\beta-o(1)}\), hence \(\beta\ge1-\rho/2\) | **CORRECT, but weak** | Temporal emitter counting strengthens this to \(\beta\ge1/(1+\rho)\). |
| The request: use the generating counter to bound the large class | **CORRECT identity; GAP in a contradiction** | The resulting bound is \(x\le YH\). Throughout the surviving window, its exponent is at least \(1\), so it gives no improved upper scale. |
| ANS-019A, lines 444–452: heavy-cover square capacity | **CORRECT but unnecessarily weak** | The terminal-counter row sum replaces it by the bilinear estimate. |
| ANS-019A, lines 775–785: terminal-level capacity and the changing time index | **CORRECT** | Summing those terminal counters using (4) provides the missing aggregate estimate. |
| ANS-019B, lines 502–620: negligible \(LL\) and the alternating escape | **CORRECT under the stated assumptions** | The refinements here are domination by multiples of \(3\), the temporal lower size bound, and the internal incidence condition (31). |
| ANS-019B, lines 628–652: sparse high levels do not control own-event selection without incidence information | **CORRECT** | Equations (34)–(39) sharpen the necessary budget and source sizes, but do not eliminate the mechanism. |

The remaining unproved steps are explicit:

- **Global square-root harmonic bound:** an improvement on \(M\le H^{2+o(1)}\), or a stronger capacity argument.
- **Alternating regime:** exclusion of the window (24) and the internal high-divisor budget (31).
- **High→high regime:** an upper bound on the repeated proper-divisor incidences substantially below the currently allowable \(MH\).

Bounded-\(\Omega\) predecessors of \(3,4\) and bounded outside-\(S\) lifetimes do not supply these missing estimates for moving high-\(\Omega\) values.

---

**8. Numerical audit and measured slack**

**Numerical only.** The independent program `audit.py` generated A384336 from its divisor-count recurrence through **300,001 terms**. It verified:

- agreement with direct eligible-history counting for the first **1,001 terms**;
- pair injectivity for **299,999 transitions**, with sources at times \(2,\ldots,300000\);
- incoming-degree bounds and terminal-counter sum bounds;
- actual-count and terminal-level capacities for the heavy-divisor covers at the recorded cutoffs;
- high→high prefix bounds for \(K=4,6,8\).

The completed run exited successfully. `summarize.py` separately checked the strengthened scalar inequalities (9), (13), and (14) at all four recorded horizons.

Results are in `audit_results.json`, `audit_stdout.json`, and `summary_results.json`. (These files are not included here.)

| \(N\) | \(M\) | \(H_N\) | \(T\) | Previous finite lower bound | From (9), using measured \(M\) | From (14) |
|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 1,494 | 313.368 | 32 | 2.006 | 20.297 | 13.131 |
| 30,000 | 3,911 | 651.301 | 40 | 2.528 | 30.638 | 19.490 |
| 100,000 | 9,715 | 1,481.308 | 60 | 3.231 | 50.483 | 29.090 |
| 300,000 | 23,827 | 3,205.261 | 72 | 4.293 | 77.868 | 43.527 |

The “previous” column evaluates
\[
3^{-3/4}(N-3)^{3/4}/\sqrt{MT}.
\]

At \(N=300000\):

- The terminal-counter summation is nearly tight:
  \[
  \sum_{x\le M}F(x)=76{,}220{,}719,\qquad
  MH=76{,}371{,}763.041\ldots.
  \]
  Its loss factor is only \(1.00198\).
- The maximum estimate \(M\le TH^2\) has loss factor
  \[
  \frac{TH^2}{M}=31{,}044.88\ldots.
  \]
  This is a substantial measured weakness of the route to (14).
- The final lower bound \(43.527\) remains a factor \(73.64\) below actual \(H_N\).

For the recorded heavy cover at \(R=52434\):

| Quantity | Value | Ratio to actual internal transitions |
|---|---:|---:|
| Actual internal transitions | 160,947 | 1 |
| Capacity retaining actual source counts | 218,860 | 1.360 |
| Terminal-level capacity without the count minimum | 54,109,854 | 336.197 |
| Raw square capacity | 301,821,129 | 1,875.283 |

This shows why retaining the minimum in (7) matters numerically, although I do not obtain a stronger uniform exponent from it.

For \(K=6\), at the same horizon:

\[
D_{HH}=386,\qquad P_H=6{,}252{,}569,
\]
while the empirical prefix-density bound gives \(391{,}003.34\) as an upper bound for \(D_{HH}\), a loss factor about \(1013\). The measured \(HH\)-source harmonic mean is \(1175.26\).

These finite prefixes do **not** verify \(W_2\). They test the unconditional accounting and measure finite slack.

---

**Search scope and final status**

The search and audit interval was bracketed by observed timestamps **2026-12-05 23:20:46 JST** and **2026-12-05 23:28:43 JST**, read using `TZ=Asia/Tokyo date`.

I checked the OEIS entry and searched for the sequence identifiers on arXiv, `the-omega-institute/trureturing`, and Left to Solve GitHub pull requests. The targeted searches returned no results; the [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) was also found. These searches are not exhaustive, and no novelty or priority claim is made.

The proved improvement is

\[
\boxed{
H_N\ge N^{2/5-o(1)},\qquad
W_2\Longrightarrow U_N\ge N^{0.2313948103\ldots-o(1)}.
}
\]

Near-alternation forces the stronger conditional harmonic bound (19), small values of exponent at least \(0.3664819643\ldots\), and a linear internal high-divisor incidence budget. The high→high alternative requires large sources and a superlinear incidence budget. The available inequalities still permit both mechanisms.