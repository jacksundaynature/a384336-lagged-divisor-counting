> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. **It has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-021B — Crossing weights, emitter clocks, and transfer from a restricted occupancy range**

**Status: partial positive result.** I do **not** prove
\[
H_N\le U_N^{1+o(1)}
\]
or any improvement over \(H_N\le U_N^{\rho+o(1)}\) from \(W_2\) alone.

The proposed stochastic normalization has a precise algebraic gap: the probability that a rare crossing belongs to a particular divisor is not the coefficient multiplying that divisor’s visit count. The actual coefficients need not have bounded row sums.

I do prove a range-dependent transfer theorem. Under \(W_2\), if the additional estimate
\[
A_N(X):=\sum_{x\le X}C_N(x)\le U_NX\,N^{o(1)}
\]
holds uniformly through \(X=U_N^{c+o(1)}\), where \(0\le c\le1\), then
\[
\boxed{
H_N\le U_N^{\,1+(\rho-1)(1-c)+o(1)},
\qquad \zeta(\rho)=2.
}
\tag{1}
\]
Consequently,
\[
\boxed{
U_N\ge
N^{\,1/\{4[1+(\rho-1)(1-c)]\}-o(1)}.
}
\tag{2}
\]

Thus every fixed positive range exponent \(c\) would improve the transfer. Establishing the required full occupancy estimate for any fixed \(c>0\) remains unresolved here.

All results labeled **PROVED** below have arguments given, using the established \(W_2\) inputs identified explicitly. Finite computations are labeled **NUMERICAL**. No counterexample below is claimed to be a trajectory satisfying \(W_2\).

---

**1. Notation and established inputs**

Use
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
U_N=C_N(3),\qquad V_N=C_N(4),
\]
and
\[
H_N=\sum_x\frac{C_N(x)}x,\qquad
S=3\mathbb N\cup4\mathbb N.
\]

The defining recurrence is
\[
a(1)=1,\quad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2).
\tag{3}
\]
This is equivalent to counting eligible history through \(t-1\), as in [OEIS A384336](https://oeis.org/A384336).

After time \(5\), the counts of \(1,2\) are \(3,2\). For \(x\ge3\), set
\[
b_x=2+2\mathbf1_{2\mid x},\qquad
P_N(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d),
\]
\[
L_N(x)=b_x+P_N(x)+C_N(x).
\tag{4}
\]
A visit to \(x\) at time \(t>5\) outputs \(L_t(x)\).

I use the following established inputs from ANS-019A:

- For every fixed \(\delta<1/2\), a cutoff \(K_N=O(\log\log N)\) can be chosen so that
  \[
  \mathcal R_N=\{y\notin S:\Omega(y)\le K_N\}
  \]
  satisfies
  \[
  \#(\mathcal R_N\cap[1,Y])\ge\delta Y-D_\delta
  \quad(1\le Y\le N+O(1)),
  \tag{5}
  \]
  with \(D_\delta\) independent of \(N,Y\).
- The total number of outputs in \(\mathcal R_N\) through the relevant horizon is at most \(U_NN^{o(1)}\). These are the outside-\(S\) bounds in ANS-019A, lines 365–395.
- Consequently, uniformly in \(x\),
  \[
  C_N(x)\le
  \kappa\sum_{\substack{d\mid x\\d<x}}C_N(d)+B_N,
  \qquad
  \kappa=\frac{1-\delta}{\delta},\quad
  B_N\le U_NN^{o(1)}.
  \tag{6}
  \]
  See ANS-019A, lines 399–419.
- Every source with \(\Omega\le K_N\) has successor at most
  \[
  Q_N\le U_NN^{o(1)}.
  \tag{7}
  \]
  See ANS-019A, lines 421–429.
- The established harmonic lower bound is
  \[
  H_N\ge N^{1/4-o(1)}.
  \tag{8}
  \]

The already established positive power lower bound on \(U_N\) allows \(N^{o(1)}\) factors to be written as \(U_N^{o(1)}\). Bounded changes of horizon do not affect any exponent below.

---

**2. The crossing probabilities exist, but they are not the recursion coefficients**

**PROVED: exact crossing accounting.**

Fix a horizon \(N\), a value \(x\ge3\), and a set of levels \(\mathcal R\). For each \(d\mid x\), \(d\ge3\), define
\[
r_x(d)=
\#\{6\le t\le N:a(t)=d,\ L_t(x)\in\mathcal R\}.
\tag{9}
\]
These are crossings caused by visits to \(d\), including \(d=x\).

Each visit to a divisor \(d\ge3\) increments \(L(x)\) by exactly one. Hence
\[
R_x:=
\#\bigl(\mathcal R\cap(b_x,L_N(x)]\bigr)
=
r_x(x)+
\sum_{\substack{d\mid x\\3\le d<x}}r_x(d).
\tag{10}
\]

When \(R_x>0\), define
\[
q_x(d)=\frac{r_x(d)}{R_x}.
\tag{11}
\]
Then
\[
\sum_{\substack{d\mid x\\3\le d<x}}q_x(d)
=
1-\frac{r_x(x)}{R_x}\le1.
\tag{12}
\]
This proves the requested substochastic property of the *ownership probabilities*.

Now define a different quantity:
\[
\beta_x(d)=
\begin{cases}
r_x(d)/C_N(d),&C_N(d)>0,\\
0,&C_N(d)=0.
\end{cases}
\tag{13}
\]
It measures the fraction of visits to \(d\) that cross a rare level of \(x\). The identity involving visit counts is
\[
\boxed{
R_x=r_x(x)+
\sum_{\substack{d\mid x\\3\le d<x}}
\beta_x(d)C_N(d).
}
\tag{14}
\]
Although \(0\le\beta_x(d)\le1\), there is no normalization identity
\(\sum_d\beta_x(d)\le1\).

The two quantities are related by
\[
q_x(d)R_x=\beta_x(d)C_N(d).
\tag{15}
\]
Replacing \(\beta_x(d)\) by \(q_x(d)\) in (14) changes the identity.

Suppose the rare set satisfies (5). Since \(b_x\le4\), (10) gives
\[
\delta C_N(x)
\le
r_x(x)+
\sum_{\substack{d\mid x\\3\le d<x}}
\bigl(\beta_x(d)-\delta\bigr)C_N(d)+D',
\tag{16}
\]
where \(D'\) is a bounded density-error constant.

Thus the actual nonnegative recursion obtained by dropping negative terms is
\[
\boxed{
C_N(x)\le
\frac{r_x(x)+D'}{\delta}
+
\sum_{\substack{d\mid x\\3\le d<x}}
k_x(d)C_N(d),
\quad
k_x(d)=
\left(\frac{\beta_x(d)}{\delta}-1\right)_+.
}
\tag{17}
\]

The known bound is
\[
k_x(d)\le\frac{1-\delta}{\delta}=\kappa.
\tag{18}
\]
It recovers (6). The ownership normalization (12) does not establish
\[
\sum_d k_x(d)\le1+o(1).
\tag{19}
\]

This is the exact missing step.

For primes above the \(W_2\) exceptional cutoff, a nonemitter has \(r_x(x)=0\). Therefore its proper-divisor ownership probabilities sum to exactly one. Nevertheless, (14) still uses \(\beta_x(d)\), and prime inversion still incurs its density loss. Normalizing prime ownership does not eliminate that loss.

---

**3. Two counterexamples to the proposed intermediate inferences**

**PROVED: normalized ownership can conceal an arbitrarily large additive divisor budget.**

Consider a single-counter relaxation with \(k\) proper-divisor sources, each occurring \(M\) times. Take \(M\) divisible by \(6\). Let
\[
\mathcal R=\mathbb N\setminus(3\mathbb N\cup4\mathbb N).
\]
Every interval of length \(12\) contains exactly six members of \(\mathcal R\).

Over a counter interval of length \(2kM\), assign all \(kM\) rare levels to proper-divisor events, with \(M\) assigned to each source. Assign the remaining \(kM\) levels to own events. Then
\[
C(x)=P(x)=kM,\qquad r_x(x)=0,
\]
\[
q_x(d)=1/k,\qquad \beta_x(d)=1.
\tag{20}
\]
Consequently,
\[
\sum_dq_x(d)C(d)=M,
\qquad
\sum_d\beta_x(d)C(d)=kM.
\tag{21}
\]
At \(\delta=1/2\), every coefficient in (17) equals one, and its row sum is \(k\).

The audit constructs the concrete instance
\[
x=36,\quad d\in\{3,6,9,12\},\quad M=6.
\]
The interval \((4,52]\) has 24 rare and 24 nonrare levels. Thus
\[
C(36)=24,\qquad \sum_dq_{36}(d)C(d)=6.
\]

This is a counterexample to the algebraic replacement of the divisor sum by a convex average. It is **not** a globally consistent A384336 trajectory.

**PROVED: a substochastic chain sum need not be bounded by a constant.**

On the divisor chain
\[
3,\ 3\cdot2,\ 3\cdot2^2,\ldots,3\cdot2^h,
\]
give each noninitial vertex transition probability one to its predecessor. The recursion
\[
f(x)=1+\sum_dq_x(d)f(d)
\]
has
\[
f(3\cdot2^j)=j+1.
\tag{22}
\]
Each row has sum at most one, but the accumulated contribution grows with depth.

There is, however, a sufficient corrected statement.

**PROVED, conditional kernel criterion.** Suppose uniformly for \(x\le N+O(1)\),
\[
C_N(x)\le B_N+
(1+\varepsilon_N)\sum_{\substack{d\mid x\\d<x}}q_x(d)C_N(d),
\tag{23}
\]
where
\[
q_x(d)\ge0,\qquad \sum_dq_x(d)\le1,\qquad
\varepsilon_N=o(1),\qquad B_N\le U_NN^{o(1)}.
\]
Then \(H_N\le U_NN^{o(1)}\).

Indeed, every strict divisor chain has length at most \(\lfloor\log_2 x\rfloor\). Expanding (23), the total probability mass at each depth is at most one, so
\[
C_N(x)\le
B_N\sum_{j=0}^{\lfloor\log_2x\rfloor}(1+\varepsilon_N)^j
\le B_NN^{o(1)}.
\]
Summing with weight \(1/x\) introduces only \(O(\log N)\). ∎

Thus the constant-chain-sum assertion is false, but repairing it to a subpower bound would suffice. The substantive unresolved issue is establishing (23).

---

**4. What the emitter clocks determine exactly**

**PROVED: exact clock-phase identities.**

Let \(\tau_{3,k}\) be the time of the \(k\)-th visit to \(3\). Then
\[
L_{\tau_{3,k}}(3)=k+2.
\]
For \(3\mid x\), define
\[
\Delta_{x,3}(t)=
b_x-2+
\sum_{\substack{d\mid x\\d\ge3,\ d\ne3}}C_t(d).
\]
Then
\[
L_{\tau_{3,k}}(x)
=
k+2+\Delta_{x,3}(\tau_{3,k}),
\tag{24}
\]
and therefore
\[
\boxed{
r_x(3)=
\sum_{k=1}^{U_N}
\mathbf1_{\mathcal R}
\bigl(k+2+\Delta_{x,3}(\tau_{3,k})\bigr).
}
\tag{25}
\]

Similarly, for \(4\mid x\),
\[
\Delta_{x,4}(t)=
b_x-4+
\sum_{\substack{d\mid x\\d\ge3,\ d\ne4}}C_t(d),
\]
and
\[
\boxed{
r_x(4)=
\sum_{k=1}^{V_N}
\mathbf1_{\mathcal R}
\bigl(k+4+\Delta_{x,4}(\tau_{4,k})\bigr).
}
\tag{26}
\]

These identities retain the temporal information that a final proper-divisor budget discards. Their remaining unknowns are the phases \(\Delta\).

For example, choose \(q_0\ge5\) beyond the exceptional primes in \(W_2\), and write \(\pi_{q_0}(z)\) for the number of primes in \((q_0,z]\). Since \(6\) has only one proper divisor at least \(3\),
\[
\boxed{
\pi_{q_0}(4+U_N+C_N(6))
=
\sum_{k=1}^{U_N}
\mathbf1_{\{\text{prime}>q_0\}}
\bigl(4+k+C_{\tau_{3,k}}(6)\bigr).
}
\tag{27}
\]
In particular,
\[
\pi(4+U_N+C_N(6))\le U_N+\pi(q_0).
\tag{28}
\]
Prime inversion gives
\[
C_N(6)\le(1+o(1))U_N\log U_N.
\tag{29}
\]
The analogous equations hold for \(9\), and for \(8\) with the \(4\)-clock.

The phases in (25) and (26) are nondecreasing, but monotonicity alone does not give a sampling law. For example, for the periodic rare set \(\mathbb N\setminus S\), the increasing levels
\[
z_k=6k+1
\]
are all rare, whereas \(z_k=6k\) are all nonrare. Both can be written as \(k+c+\Delta_k\) with \(\Delta_k\) nondecreasing, after a harmless initial shift. For primes, taking \(z_k\) to be consecutive primes likewise gives a nondecreasing phase.

These examples concern phase monotonicity alone. They do not assert that the full sequence realizes such phases. They show why an additional dynamical restriction is needed to turn the clock formulas into equidistribution estimates.

**PROVED: the fixed-value bounds remain valid.**

Writing
\[
\mathfrak m(n)=\frac{\Omega(n)!}{\prod_pv_p(n)!},
\]
the fixed-\(x\) estimates from ANS-019A, lines 585–621, are
\[
C_N(x)\le
\bigl(\mathfrak m(x/3)+o(1)\bigr)
U_N(\log U_N)^{\Omega(x)-1}
\quad(3\mid x),
\tag{30}
\]
and
\[
C_N(x)\le
\bigl(\mathfrak m(x/4)+o(1)\bigr)
V_N(\log V_N)^{\Omega(x)-2}
\quad(4\mid x,\ 3\nmid x).
\tag{31}
\]

For completeness, prime avoidance gives
\[
C_N(x)\le
p_{P_N(x)+\pi(q_0)+1}-1-b_x-P_N(x).
\tag{32}
\]
For fixed \(x\), apply induction on \(\Omega(x)\). Outside-\(S\) divisors have bounded lifetime counts. In the \(3\)-divisible case, the \(4\)-only divisors contribute \(V_N\) times fixed logarithmic powers and are negligible relative to the leading \(U_N\) contribution. The highest logarithmic degree comes from divisors \(x/p\) with \(p\mid x/3\). Their coefficients sum to
\[
\sum_{p\mid x/3}\mathfrak m((x/3)/p)=\mathfrak m(x/3).
\]
Prime inversion adds one logarithmic power. The \(4\)-only case is identical with its corresponding base emitter. ∎

For each fixed \(X\), these bounds yield a polylogarithmic occupancy bound. They do not provide a uniform polylogarithmic factor when \(X\) grows as a fixed power of \(U_N\): both the logarithmic degree and the constants depend on \(x\).

The available growing-complexity estimate does give
\[
\sum_{\substack{x\le X\\\Omega(x)\le K_N}}C_N(x)
\le U_NX\,N^{o(1)},
\qquad K_N=O(\log\log N).
\tag{33}
\]
It leaves the high-\(\Omega\) values inside \([1,X]\) uncontrolled at the required strength.

---

**5. A boundary estimate for divisor recursions**

The following lemma supplies the range-dependent improvement.

**PROVED: divisor-tail lemma.**

Let \(f\ge0\) be supported on \(\{1,\ldots,M\}\), and suppose
\[
f(x)\le B+\kappa\sum_{\substack{d\mid x\\d<x}}f(d)
\quad(1\le x\le M).
\tag{34}
\]
Fix \(s>1\) such that
\[
\kappa(\zeta(s)-1)<1.
\tag{35}
\]
For \(1\le R\le M\), put
\[
h(R)=\sum_{d\le R}\frac{f(d)}d,\qquad
T_s(R)=\sum_{x>R}\frac{f(x)}{x^s}.
\]
Then
\[
\boxed{
T_s(R)\le
\frac{c_sR^{1-s}\,[\kappa h(R)+B]}
{1-\kappa(\zeta(s)-1)},
\qquad c_s=1+\frac1{s-1}.
}
\tag{36}
\]

**Proof.** Multiply (34) by \(x^{-s}\) and sum over \(R<x\le M\). In the divisor contribution, separate \(d>R\) from \(d\le R\).

The first part is at most
\[
\kappa\sum_{d>R}\frac{f(d)}{d^s}
\sum_{m\ge2}m^{-s}
=
\kappa(\zeta(s)-1)T_s(R).
\tag{37}
\]
For \(u\ge1\), the integral comparison gives
\[
\sum_{m>u}m^{-s}\le c_su^{1-s}.
\tag{38}
\]
Consequently, the contribution from \(d\le R\) is at most
\[
\begin{aligned}
\kappa\sum_{d\le R}\frac{f(d)}{d^s}
\sum_{m>R/d}m^{-s}
&\le
\kappa c_sR^{1-s}
\sum_{d\le R}\frac{f(d)}d\\
&=\kappa c_sR^{1-s}h(R).
\end{aligned}
\tag{39}
\]
The forcing term contributes at most \(Bc_sR^{1-s}\). Move (37) to the left and use (35). ∎

The factor \(R^{1-s}\) is essential. It measures the cost of entering the region above \(R\) from a divisor at or below \(R\).

---

**6. Transfer from a restricted occupancy range**

**PROVED, conditional range theorem.**

Assume \(W_2\), and suppose that for some \(R=R_N\ge1\),
\[
A_N(X)\le U_NF_NX
\quad(1\le X\le R),
\qquad F_N=N^{o(1)}.
\tag{40}
\]
Then, for every fixed \(s>\rho\),
\[
\boxed{
H_N\le
U_NN^{o(1)}
\left[1+\left(\frac{Q_N}{R}\right)^{s-1}\right].
}
\tag{41}
\]
Here \(Q_N\) can be any valid bound in (7).

**Proof.** Choose \(\delta<1/2\) sufficiently close to \(1/2\) that
\[
\kappa(\zeta(s)-1)<1.
\]
This is possible because \(\zeta(s)<2\).

Apply the divisor-tail lemma to \(f(x)=C_{N+2}(x)\). The two extra positions change the occupancy hypothesis only by an absorbable additive constant. The fixed counts at \(1,2\) can also be absorbed into \(B_N\).

Partial summation in (40) gives
\[
h(R):=\sum_{x\le R}\frac{C_{N+2}(x)}x
\le U_NN^{o(1)}.
\tag{42}
\]
Indeed, the additional factor is at most \(1+\log R\). Therefore (36) implies
\[
T_s(R)\le U_NN^{o(1)}R^{1-s}.
\tag{43}
\]

I recall the weighted extraction step to make the transfer explicit. Let
\[
r_N(x)=
\#\{6\le t\le N:a(t)=x,\ \Omega(a(t+1))\le K_N\},
\]
and
\[
W_N=\sum_x\frac{r_N(x)}x.
\]
Choose \(K_N=O(\log\log N)\) sufficiently large that the proportion of levels with \(\Omega>K_N\), in every initial segment through \(N\), is at most
\[
\varepsilon_N=\frac1{4\mathfrak h_N},
\qquad
\mathfrak h_N=\sum_{j\le N}\frac1j.
\]
Counter crossing then gives
\[
(1-\varepsilon_N)C_N(x)
\le
\varepsilon_NP_N(x)+r_N(x)+\varepsilon_Nb_x.
\]
Since
\[
\sum_{3\le x\le N}\frac{P_N(x)}x
\le(\mathfrak h_N-1)\sum_{x\ge3}\frac{C_N(x)}x,
\]
weighted summation yields
\[
H_N\le\frac43W_N+\frac{16}{3}.
\tag{44}
\]

Each event counted by \(r_N(x)\) has a low-\(\Omega\) successor, whose own successor is at most \(Q_N\). The injection \(t\mapsto t+2\) therefore gives
\[
\sum_xr_N(x)\le A_{N+2}(Q_N).
\]
Splitting by the predecessor value,
\[
W_N\le
\sum_{x\le Q_N}\frac{C_{N+2}(x)}x
+\frac{A_{N+2}(Q_N)}{Q_N}.
\tag{45}
\]

If \(Q_N\ge R\), then
\[
\sum_{x\le Q_N}\frac{C_{N+2}(x)}x
\le h(R)+Q_N^{s-1}T_s(R),
\tag{46}
\]
and
\[
\frac{A_{N+2}(Q_N)}{Q_N}
\le h(R)+Q_N^{s-1}T_s(R).
\tag{47}
\]
If \(Q_N<R\), both terms in (45) are bounded by \(h(R)\).

Substitute (42) and (43) into (44)–(47). This proves (41). ∎

Taking
\[
R=U_N^{c+o(1)},\qquad Q_N\le U_N^{1+o(1)}
\]
gives
\[
H_N\le U_N^{1+(s-1)(1-c)+o(1)}
\quad(0\le c\le1).
\]
Letting \(s\downarrow\rho\), in the usual fixed-exponent sense, proves (1). Combining with (8) proves (2).

For \(c\ge1\), the resulting transfer exponent is \(1\). More generally, the formula is
\[
\gamma(c)=1+(\rho-1)(1-c)_+.
\tag{48}
\]

The following decimals are **NUMERICAL evaluations of proved conditional formulas**:
\[
\rho=1.7286472389981836\ldots.
\]

| Assumed occupancy range \(X\le U_N^c\) | Transfer exponent \(\gamma(c)\) | Lower exponent \(1/(4\gamma(c))\) |
|---:|---:|---:|
| \(c=0\) | \(1.728647239\) | \(0.144621756\) |
| \(c=1/4\) | \(1.546485429\) | \(0.161656874\) |
| \(c=1/2\) | \(1.364323619\) | \(0.183240982\) |
| \(c=3/4\) | \(1.182161810\) | \(0.211476972\) |
| \(c=1\) | \(1\) | \(0.25\) |

This refines the range discussion in ANS-019A, line 315. A smaller polynomial range does not give the *full* linear transfer, but it does give a strict intermediate improvement once the divisor recursion is used to propagate the boundary estimate.

**Unresolved input.** Neither the ownership probabilities nor the emitter-clock identities above establish (40) for a fixed \(c>0\). The fixed-value estimates and the low-\(\Omega\) restricted estimate (33) do not supply that missing statement.

---

**7. Numerical audit and measured slack**

**NUMERICAL only.** The independent program `audit_transfer.py` generates A384336 directly from (3). Results are in `audit_transfer_results.json`; `audit_transfer_stdout.json` contains the matching output.

The completed audit used **1,000,000 source positions and one additional successor**. It checked:

- agreement with direct eligible-history counting for the first **1,001 terms**;
- **6,260** emitter-output identities;
- **3,258** crossing identities: 362 target values, three level sets, and three horizons;
- the explicit single-counter counterexample in Section 3;
- nine finite instances of the divisor-tail inequality on auxiliary nonnegative arrays of length 1,000.

All assertions passed. The saved JSON outputs were also checked for agreement and report consistency.

The crossing targets were every \(3\le x\le360\), together with \(720,840,1260,2520\). The three level sets were primes, \(\mathbb N\setminus S\), and
\[
\mathcal R_6=\{y\notin S:\Omega(y)\le6\}.
\]

| \(N\) | \(U_N\) | \(V_N\) | \(H_N\) | \(H_N/U_N\) |
|---:|---:|---:|---:|---:|
| 10,000 | 147 | 123 | 313.367774 | 2.131754 |
| 100,000 | 669 | 548 | 1,481.308206 | 2.214213 |
| 1,000,000 | 3,455 | 2,805 | 7,630.172292 | 2.208443 |

For \(\mathcal R_6\), the distinction between the two normalizations is visible at \(N=10^6\):

| \(x\) | \(\sum_{d<x}q_x(d)\) | \(\sum_{d<x}\beta_x(d)\) | \(\sum_{d<x}(2\beta_x(d)-1)_+\) |
|---:|---:|---:|---:|
| 12 | 0.822465 | 1.503962 | 0.039755 |
| 36 | 0.919586 | 3.012551 | 0.076449 |
| 360 | 0.996129 | 10.527515 | 0.208436 |
| 2520 | 0.997829 | 22.724524 | 1.036626 |

The third column consists of actual visit-normalized fractions. Its large values coexist with substochastic ownership probabilities.

The last column is a diagnostic evaluated at density parameter \(1/2\). It does not assert a uniform asymptotic density-\(1/2\) theorem for the fixed cutoff \(6\).

Another measure of the normalization loss is
\[
\frac{P_N(x)}
{\sum_{d<x}q_x(d)C_N(d)}.
\]
At \(N=10^6\), this ratio is approximately
\[
6.17\quad(x=36),\qquad
17.29\quad(x=360),\qquad
29.45\quad(x=2520).
\tag{49}
\]
Thus replacing the proper-divisor budget by the ownership-weighted average materially changes the quantity, even in these finite data.

The measured occupancy ratios were:

| \(c\) | \(X=\lfloor U_N^c\rfloor\), \(N=10^6\) | \(A_N(X)/(U_NX)\) |
|---:|---:|---:|
| \(1/4\) | 7 | 0.560554 |
| \(1/2\) | 58 | 0.422316 |
| \(3/4\) | 450 | 0.130651 |
| \(1\) | 3,455 | 0.050034 |

These finite ratios support investigating (40), but prove no uniform estimate.

The audit used the actual, unconditioned sequence. It did not impose \(W_2\), and none of these measurements verifies a conditional asymptotic conclusion.

---

**8. Referee verdicts and exact failing lines**

| Location | Verdict | Explanation |
|---|---|---|
| The request: fractions describing which divisor owns a crossing sum to at most one | **CORRECT** | Equations (9)–(12) define and prove this precisely. |
| The request: those fractions are “the true coefficient” of the divisor recursion | **WRONG as an algebraic identification** | The count coefficients are \(\beta_x(d)=r_x(d)/C_N(d)\), not \(q_x(d)=r_x(d)/R_x\). Equations (14)–(17) give the corrected recursion. This does not disprove the desired \(W_2\) estimate. |
| The request: a substochastic kernel has a constant chain sum | **WRONG** | A deterministic divisor chain gives the growing sum (22). A logarithmic-depth correction suffices for a subpower conclusion if the desired recursion is available. |
| The request: deduce a near-linear weighted recursion | **GAP; unresolved under \(W_2\)** | Ownership normalization does not control the row sums of the coefficients in (17). |
| The request: use the exact emitter clocks | **CORRECT** | Equations (24)–(27) retain the exact phases. Their distribution is the missing information. |
| The request: pass from fixed-\(m\) estimates to polynomial-range occupancy | **GAP** | The fixed-value logarithmic degrees and constants are not uniform in that range. No repair establishing a fixed \(c>0\) was obtained. |
| The request: a restricted range may improve the transfer exponent | **CORRECT; proved quantitatively** | The improvement is \(\gamma(c)=1+(\rho-1)(1-c)_+\). |
| ANS-019A, lines 585–621: fixed-value leading upper bounds | **CORRECT** | Prime inversion and divisor induction give (30)–(31); these remain upper bounds rather than asymptotics. |
| ANS-019A, lines 664–684: restricted low-\(\Omega\) occupancy does not establish full polynomial-range occupancy | **CORRECT** | The high-\(\Omega\) values inside the range remain uncontrolled. |
| ANS-019A, lines 688–704: restricting chains to emitter multiples retains the coarse envelope obstruction | **CORRECT** | The present ownership normalization does not remove that obstruction. |

---

**9. What remains for a contradiction**

If the missing estimate (40) is proved through \(X=U_N^{1+o(1)}\), then the range theorem gives
\[
H_N\le U_N^{1+o(1)}
\]
and hence
\[
U_N\ge N^{1/4-o(1)}.
\]
This remains compatible with
\[
U_N\le(1+o(1))\sqrt N.
\]

More generally, a harmonic lower bound
\[
H_N\ge N^{\eta-o(1)}
\]
combined with range exponent \(c\) gives
\[
U_N\ge N^{\eta/\gamma(c)-o(1)}.
\tag{50}
\]
A contradiction at the level of fixed exponents requires
\[
\boxed{\eta>\gamma(c)/2.}
\tag{51}
\]
For the full linear transfer, this becomes \(\eta>1/2\).

Equality of exponents is insufficient: \(U_N=\sqrt N/\log N\), for example, satisfies both \(U_N\ge N^{1/2-o(1)}\) and the stated square-root upper bound. A boundary contradiction would require additional quantitative information.

Two concrete sufficient inputs now stand out:

1. Prove a uniform substochastic recursion of the form (23), or suitable control of the actual coefficients (17).
2. Prove full occupancy \(A_N(X)\le U_NX\,N^{o(1)}\) through any fixed positive power \(X=U_N^c\).

Neither input is proved here.

---

**10. Search scope and execution record**

The external-search and audit interval was bracketed by observed timestamps **2026-12-05 23:20:04 JST** and **2026-12-05 23:24:24 JST**, read using `TZ=Asia/Tokyo date`.

Searches covered:

- OEIS A384336;
- arXiv searches for `A384336` and `A124056`;
- searches for those identifiers in `the-omega-institute/trureturing`;
- searches for those identifiers in Left to Solve pull-request URLs.

The OEIS entry was accessible. The separate targeted arXiv and GitHub searches returned no results. These were limited identifier searches, not exhaustive literature or repository reviews. **No novelty or priority claim is made.**

The established \(W_2\)-only exponent therefore remains \(1/(4\rho)\). The additional proved result is the range-dependent transfer (1), together with an exact diagnosis of why crossing ownership probabilities do not themselves improve that exponent.