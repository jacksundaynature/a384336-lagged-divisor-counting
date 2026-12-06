> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its scalar region (§2.2) and Theorem 1 were checked by Claude (`ANS-036-claude-referee-of-the-W2-inputs.md`): correct. **The rest has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# Executive summary

**UNRESOLVED: I do not obtain a contradiction to \(W_2\), and therefore do not prove that \(5\) occurs infinitely often.**

- **PROVED:** the scalar inequalities considered here have the exact homogeneous feasible region
  \[
  \boxed{3\theta\le\mu\le\nu\le2h\le2\rho\theta,}
  \]
  where \(U=X^{\theta+o(1)}, H=X^{h+o(1)}, M=X^{\mu+o(1)}, N=X^{\nu+o(1)}\).
- With \(X=N\), this is the tetrahedron
  \[
  \boxed{\frac1{2\rho}\le\theta\le\frac13,\qquad
  \frac12\le h\le\rho\theta,\qquad3\theta\le\mu\le1.}
  \]
  Its four vertices and active constraints are listed below.
- **PROVED:** the sixth-power condition \(U^6\le U^{o(1)}MH^2\), the fourth-power capacity condition, and the mixed transfer do not further shrink this region.
- **PROVED, stronger low-rank estimate:** for every fixed \(A>0\),
  \[
  \boxed{\sum_{\Omega(x)\le A\log U/\log\log U}\frac{C_N(x)}x
  \le U^{1+o(1)}.}
  \]
  This follows from the old crossing envelope, retaining its multinomial structure.
- Consequently, for every fixed \(A>0\), asymptotically all harmonic mass lies in
  \[
  \{x\in S:\Omega(x)>A\log U/\log\log U\}.
  \]
- **PROVED:** at the proposed rank cutoff, the number of high-rank integers loses only a subpower factor. Combining this counting bound with \(C_N(x)\le MH/x\), total mass, and Hölder gives no improvement over the retained transfer exponent \(\rho\).
- **PROVED:** cubic suppliers and their designated heavy divisors satisfy the stronger necessary rank bound
  \[
  \Omega(y),\Omega(d)\ge(2-o(1))\frac{\log u}{\log\log u}.
  \]
- **PROVED:** the two-step logarithmic cost explicitly forced by the cubic terminal events is \(\Theta(U\log U)=o(N)\). It does not raise the harmonic lower exponent above \(1/2\).
- **NUMERICAL:** four scalar vertices, 14,997 exact integer envelope inequalities, and 24 rank-count inequalities passed the stated sanity checks.
- **Exact remaining gap:** a uniform estimate for the high-rank weighted occupancy inside \(S\), or a chronological restriction on reuse of the heavy divisor counters, is still missing. For example, the single estimate
  \[
  \sum_{\substack{x\in S\\\Omega(x)>\log U/\log\log U}}
  \frac{C_N(x)}{x^{1.45}}\le U^{1+o(1)}
  \]
  would complete the contradiction. It is not proved here.

## 1. Conventions and retained inputs

Assume \(W_2\): \(5\) occurs only finitely often. Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(y)=\sum_{d\mid y}C_N(d),
\]
\[
U=C_N(3),\qquad
H=\sum_x\frac{C_N(x)}x,\qquad
M=\max_{t\le N+1}a(t),\qquad
T=\max_{2\le t\le N}\tau(a(t)).
\]
Also put
\[
S=3\mathbb N_{>0}\cup4\mathbb N_{>0},
\qquad
L(U)=\frac{\log U}{\log\log U}.
\]

The recurrence is
\[
a(t+1)=F_t(a(t))-1.
\tag{1}
\]
Outputs at successive visits to a fixed source strictly increase. Thus ordered consecutive pairs, with source position at least \(2\), are distinct.

The inherited inputs used below are:

| Input | Source |
|---|---|
| \(N-3\le e\mathfrak h_M H^2\) | ANS-023A, lines 91–172 |
| Uniform crossing inequality with coefficient \(\kappa>1\) and forcing \(B_N\le(U+1)N^{o(1)}\) | ANS-019A, lines 399–419; ANS-023B, lines 97–116 |
| Mixed transfer and its extraction argument | ANS-023B, lines 177–246 |
| \(H^{\mathrm{out}}\le U^{\beta+o(1)}\) | ANS-023B, lines 540–578 |
| \(xC_N(x)\le MH\) | ANS-023B, lines 610–621 |
| \(M\le(N+T^2)/2\) | ANS-025A, lines 284–320 |
| Cubic clock and maximum bounds | ANS-033A, lines 151–184 |
| Uniform multinomial envelope | ANS-033A, lines 254–326 |
| Proper heavy divisor and its concentration | ANS-033A, lines 413–440 and 549–593 |

Here
\[
\zeta(\rho)=2,
\]
and, with
\[
Z(s)=\zeta(s)(1-2^{-s})(1-3^{-s}),\qquad Z(\lambda)=2,
\]
we have
\[
\beta=\rho+1-\frac{\rho}{\lambda}.
\]

**Numerical evaluations:**
\[
\rho=1.72864723899818\ldots,\qquad
\beta=1.34329922430518\ldots,
\]
\[
\frac1{2\rho}=0.289243512915781\ldots,\qquad
\frac{\rho}{3}=0.576215746332728\ldots.
\]

All new asymptotic sequence statements below are conditional on \(W_2\). “Exact scalar region” means the feasible region of the explicitly derived exponent inequalities; it does **not** assert that every point is realized by a recurrence trajectory.

Because
\[
U^{3-o(1)}\le N\le U^{2\rho+o(1)},
\tag{2}
\]
subpower factors in \(N\) and in \(U\) are interchangeable.

## 2. The scalar feasibility region

### 2.1 The capacity inequalities and their directions

**PROVED.** The distinct-predecessor argument gives
\[
xC_N(x)\le MH.
\tag{3}
\]
For \(x\ge3\), distinct occurrences have distinct predecessor values \(y\), each satisfying \(F_N(y)>x\). Hence
\[
xC_N(x)
\le\sum_{y\le M}F_N(y)
=\sum_d C_N(d)\left\lfloor\frac Md\right\rfloor
\le MH.
\]
The frozen initial values satisfy the bound directly.

Cauchy–Schwarz now gives, for every \(y\le M\),
\[
\begin{aligned}
F_N(y)^2
&\le
\left(\sum_{d\mid y}\frac{C_N(d)}d\right)
\left(\sum_{d\mid y}dC_N(d)\right)\\
&\le H\,\tau(y)MH.
\end{aligned}
\]
Therefore
\[
\boxed{F_N(y)^2\le\tau(y)MH^2.}
\tag{4}
\]

At a cubic terminal event with clock \(u\),
\[
F_t(y)=x+1>(u+2)^3.
\]
Taking a completed cubic event with \(u=(1-o(1))U\) proves
\[
\boxed{U^6\le U^{o(1)}MH^2.}
\tag{5}
\]

The three-step capacity also has the asserted direction. Consider triples
\[
z=a(t),\quad y=a(t+1),\quad x=a(t+2)>R.
\]
For fixed \(z\), pair injectivity bounds their number by
\[
\#\{y<F_N(z):F_N(y)>R\}
\le \frac{F_N(z)H}{R}.
\]
Summing over \(z\le M\) gives
\[
\boxed{K(R)\le\frac{MH^2}{R},}
\tag{6}
\]
where \(K(R)\) may count all such triples, and therefore bounds any selected subclass.

There are \((1-o(1))U/2\) cubic terminal events with \(U/2\le u<U\). Their targets exceed \((U/2)^3\), so (6) implies
\[
\boxed{U^4\ll MH^2.}
\tag{7}
\]

### 2.2 Homogeneous exponent formulation

To avoid making \(\nu\) redundant, use a common scale \(X\to\infty\):
\[
U=X^{\theta+o(1)},\quad
H=X^{h+o(1)},\quad
M=X^{\mu+o(1)},\quad
N=X^{\nu+o(1)}.
\tag{8}
\]
These equations may be imposed along any subsequence on which the ratios converge.

The scalar conditions are:

| Inequality | Exponent condition |
|---|---|
| \(N\ge(2-o(1))U^3\) | \(3\theta\le\nu\) |
| \(M\ge(1-o(1))U^3\) | \(3\theta\le\mu\) |
| \(M\le(N+T^2)/2\) | \(\mu\le\nu\) |
| \(N-3\le e\mathfrak h_MH^2\) | \(\nu\le2h\) |
| \(H\le U^{\rho+o(1)}\) | \(h\le\rho\theta\) |
| Mixed transfer | \(h\le\theta/\rho+(1-1/\rho)\nu\) |
| \(M\le TH^2\) | \(\mu\le2h\) |
| (5) | \(6\theta\le\mu+2h\) |
| (7) | \(4\theta\le\mu+2h\) |
| \(N\le MH\) | \(\nu\le\mu+h\) |

**PROVED: this system is equivalent to**
\[
\boxed{3\theta\le\mu\le\nu\le2h\le2\rho\theta.}
\tag{9}
\]

The only non-immediate redundancy is the mixed transfer. Its upper bound minus \(\rho\theta\) is
\[
\frac{\rho-1}{\rho}\bigl(\nu-(\rho+1)\theta\bigr).
\]
This is strictly positive for \(\theta>0\), because
\[
\nu\ge3\theta,\qquad \rho+1<3.
\]
Thus the mixed branch is inactive throughout the region.

Also,
\[
\mu+2h\ge3\theta+\nu\ge6\theta,
\]
so both new capacity conditions are redundant. Finally,
\[
\mu+h-\nu
\ge3\theta-\frac{\nu}{2}
\ge(3-\rho)\theta>0,
\]
which proves redundancy of the ordinary mass condition.

The additional maximum estimate \(M\le UH^{\rho+o(1)}\), from ANS-023B (37), is redundant as well: \(h\le\rho\theta\) implies
\[
(2-\rho)h\le\rho(2-\rho)\theta<\theta,
\]
so \(2h<\theta+\rho h\).

### 2.3 Vertices and active constraints

Set \(X=N\), so \(\nu=1\). Equation (9) becomes
\[
\boxed{
\frac1{2\rho}\le\theta\le\frac13,\qquad
\frac12\le h\le\rho\theta,\qquad
3\theta\le\mu\le1.
}
\tag{10}
\]

Its four vertices are:

| Vertex | \((\theta,h,\mu,\nu)\) | Active defining facets |
|---|---|---|
| \(A\) | \((1/3,\,1/2,\,1,\,1)\) | \(\mu=3\theta,\ \mu=\nu,\ \nu=2h\) |
| \(B\) | \((1/3,\,\rho/3,\,1,\,1)\) | \(\mu=3\theta,\ \mu=\nu,\ h=\rho\theta\) |
| \(C\) | \((1/(2\rho),\,1/2,\,3/(2\rho),\,1)\) | \(\mu=3\theta,\ \nu=2h,\ h=\rho\theta\) |
| \(D\) | \((1/(2\rho),\,1/2,\,1,\,1)\) | \(\mu=\nu,\ \nu=2h,\ h=\rho\theta\) |

To see that these are all the vertices, normalize instead by \(\theta=1\). The region is
\[
3\le\mu\le\nu\le2h\le2\rho,
\]
an ordered-coordinate simplex. Its four vertices have
\[
(\mu,\nu,2h)
=(3,3,3),\ (3,3,2\rho),\ (3,2\rho,2\rho),\
(2\rho,2\rho,2\rho).
\]
Rescaling to \(\nu=1\) gives the table.

Among the redundant constraints:

- \(6\theta=\mu+2h\) holds only at \(A\).
- \(4\theta<\mu+2h\) everywhere.
- \(\mu=2h\) holds at \(A,D\).
- \(\nu=3\theta\) holds along the edge \(AB\).
- The mixed transfer and \(\nu\le\mu+h\) are strictly slack everywhere.

The constants \(2\) in the clock and occupancy bounds do not remove the boundary: \(N\sim2U^3\) and \(M\sim U^3\) are mutually compatible at the level of these inequalities.

### 2.4 What concentration and the outside-\(S\) estimate add

Write
\[
\widehat h=\frac h\theta,\qquad
\widehat\mu=\frac\mu\theta,\qquad
\widehat\nu=\frac\nu\theta.
\]
Thus \(H=U^{\widehat h+o(1)}\), and similarly for \(M,N\).

At the recent cubic events, choose heavy proper divisors as in ANS-033A. Uniformly,
\[
C_N(d_i)\ge U^{3-o(1)}.
\]
Hence the number of distinct assigned divisors is at most
\[
\boxed{U^{\widehat\nu-3+o(1)},}
\tag{11}
\]
and some divisor supports at least
\[
\boxed{U^{4-\widehat\nu-o(1)}}
\tag{12}
\]
events.

This retains the actual horizon exponent and specializes to ANS-033A’s bounds when \(\widehat\nu\le2\rho\).

Equations (3) and \(C_N(d)/d\le H\) locate every assigned divisor:
\[
\boxed{
U^{3-\widehat h-o(1)}
\le d
\le U^{\widehat\mu+\widehat h-3+o(1)}.
}
\tag{13}
\]
Nonemptiness of this interval is exactly the already included sixth-power condition.

The outside contribution satisfies
\[
\frac{H^{\mathrm{out}}}{H}
\le U^{\beta-3/2+o(1)}\longrightarrow0.
\tag{14}
\]
Thus it imposes localization, not an additional scalar facet.

There are useful **conditional** restrictions. If a selected heavy divisor is outside \(S\), (13) improves on its lower side to
\[
d\ge U^{3-\beta-o(1)},
\]
and therefore
\[
\widehat\mu+\widehat h+\beta\ge6.
\tag{15}
\]
Likewise, if a maximum-generating source is outside \(S\), ANS-023B (38) gives
\[
\widehat\mu\le\widehat h+\beta.
\tag{16}
\]
These restrict those source classes. They cannot be imposed on suppliers inside \(S\).

## 3. A stronger treatment of the low-rank part

### 3.1 What the new multinomial envelope directly gives

For fixed \(A>0\), ANS-033A proves
\[
C_N(n)\le U[D_A L(U)]^{\Omega(n)}m(n),
\qquad
\Omega(n)\le A L(U),
\tag{17}
\]
where
\[
m(n)=\frac{\Omega(n)!}{\prod_pv_p(n)!}.
\]

For fixed \(\varepsilon>0\), put \(R=\lfloor\varepsilon L(U)\rfloor\). If \(P(s)<1\), then
\[
\begin{aligned}
\sum_{\Omega(n)\le R}\frac{C_N(n)}{n^s}
&\le U[D_\varepsilon L(U)]^R
       \sum_{n\ge1}\frac{m(n)}{n^s}\\
&=\frac{U[D_\varepsilon L(U)]^R}{1-P(s)}
=U^{1+\varepsilon+o(1)}.
\end{aligned}
\tag{18}
\]
This validates the proposed **truncated** prime-zeta calculation.

It does not replace the unrestricted kernel by \(P(s)\). Without truncation, the formal multiplier is \(D_A L(U)P(s)\), which grows with \(U\).

### 3.2 The old crossing envelope gives more

**Theorem 1 — PROVED under \(W_2\).** For every fixed \(A>0\),
\[
\boxed{
H_{\le A L}:=
\sum_{\Omega(n)\le A L(U)}\frac{C_N(n)}n
\le U^{1+o(1)}.
}
\tag{19}
\]

More generally, this holds for any nonnegative integer cutoff \(K=K(U)\) satisfying
\[
K\log\log\log U=o(\log U).
\tag{20}
\]

**Proof.** Fix an admissible constant \(\kappa>1\). The uniform crossing estimate is
\[
C_N(n)\le B_N+
\kappa\sum_{\substack{d\mid n\\d<n}}C_N(d),
\qquad B_N\le U^{1+o(1)}.
\tag{21}
\]
Enlarge \(B_N\) to cover the initial values.

Define
\[
q_\kappa(1)=1,\qquad
q_\kappa(n)=\kappa\sum_{\substack{d\mid n\\d<n}}q_\kappa(d),
\]
and
\[
w_\kappa(n)=\sum_{d\mid n}q_\kappa(d).
\]
Induction gives
\[
C_N(n)\le B_Nw_\kappa(n).
\tag{22}
\]

For \(n>1\),
\[
w_\kappa(n)=(1+1/\kappa)q_\kappa(n).
\]
If \(r=\Omega(n)\), expanding ordered factorizations into prime words with marked cuts gives
\[
q_\kappa(n)\le
m(n)\kappa(1+\kappa)^{r-1}.
\]
Indeed, there are \(m(n)\) prime words, and the total weight of all cut patterns is
\[
\sum_{j=1}^{r}\binom{r-1}{j-1}\kappa^j
=\kappa(1+\kappa)^{r-1}.
\]
Consequently,
\[
\boxed{C_N(n)\le B_N(1+\kappa)^{\Omega(n)}m(n).}
\tag{23}
\]

Let
\[
P_M(1)=\sum_{p\le M}\frac1p.
\]
Prime-word enumeration gives
\[
\sum_{\substack{n\le M\\\Omega(n)=r}}\frac{m(n)}n
\le P_M(1)^r.
\]
Therefore
\[
H_{\le K}
\le B_N\sum_{r=0}^{K}\bigl((1+\kappa)P_M(1)\bigr)^r.
\tag{24}
\]

For completeness, an elementary sufficient bound is
\[
P_M(1)=O(\log\log M).
\]
Take \(s=1+1/\log M\). For \(p\le M\), \(p^{-1}\le e p^{-s}\), so
\[
P_M(1)
\le e\sum_p p^{-s}
\le e\log\zeta(s)
\le e\log(1+\log M).
\]

Since \(\log M\asymp\log U\), the logarithm of the sum in (24) is
\[
O(\log(K+1))+K\,O(\log\log\log U).
\]
Under (20), this is \(o(\log U)\). Equation (19) follows because every fixed \(K=\lfloor A L(U)\rfloor\) satisfies (20). ∎

Thus the entire fixed-\(A\) range is already harmless:
\[
\boxed{
\sum_{\substack{x\in S\\\Omega(x)>A L(U)}}\frac{C_N(x)}x
=(1-o(1))H
\quad\text{for every fixed }A>0.
}
\tag{25}
\]
Here we used (14), (19), and \(H\ge U^{3/2-o(1)}\).

### 3.3 A stronger necessary rank for suppliers

**Theorem 2 — PROVED under \(W_2\).** At cubic terminal events,
\[
\boxed{
\Omega(y)\ge(2-o(1))L(u).
}
\tag{26}
\]
The same bound holds for the assigned heavy proper divisor.

**Proof.** Suppose \(r=\Omega(y)\le(2-\delta)L(u)\), where \(\delta>0\) is fixed. Apply (23) at the event horizon and use \(m(d)\le\Omega(d)!\):
\[
F_t(y)
\le \tau(y)B_t(1+\kappa)^r r!.
\]
Since \(B_t=u^{1+o(1)}\), \(\tau(y)=u^{o(1)}\), and
\[
\log(r!)\le r\log r,
\]
we obtain
\[
\log F_t(y)
\le \log u+r\log r+O(r)+o(\log u)
\le(3-\delta+o(1))\log u.
\]
This contradicts \(F_t(y)>u^3\).

For a designated divisor, use \(C_t(d)\ge u^{3-o(1)}\) and (23) directly. Thus, for every fixed \(\delta>0\), the displayed lower bounds with coefficient \(2-\delta\) hold at every sufficiently late cubic event. ∎

This improves the coefficient \(1\) obtained from the newer envelope alone. It still leaves ranks comparable to \(\log u\) available.

There is a further conditional localization. If
\[
\widehat\mu+\widehat h<5,
\tag{27}
\]
then every assigned heavy divisor has \(\Omega(d)>A L(U)\), eventually, for every fixed \(A\). Indeed, (13) gives
\[
\frac{C_N(d)}d
\ge U^{6-\widehat\mu-\widehat h-o(1)},
\]
which would exceed the entire low-rank bound (19) by a fixed power if \(\Omega(d)\le A L(U)\).

In particular, at vertex \(A\), the heavy divisors must escape every fixed multiple of \(L(U)\).

## 4. The high-rank count and optimization of the split

### 4.1 A uniform count in the required range

Put
\[
A_{\ge r}(X)=\#\{n\le X:\Omega(n)\ge r\},
\qquad
A_r(X)=\#\{n\le X:\Omega(n)=r\}.
\]

**PROVED.** For \(X\ge3\) and integer \(r\ge2\),
\[
\boxed{
\left\lfloor\frac{X}{2^r}\right\rfloor
\le A_{\ge r}(X)
\le C rX2^{-r}(1+\log X)^{2e},
}
\tag{28}
\]
with an absolute constant \(C\).

The lower bound counts multiples of \(2^r\).

For the upper bound, set \(z=2-1/r\). Then
\[
\begin{aligned}
A_{\ge r}(X)
&\le z^{-r}\sum_{n\le X}z^{\Omega(n)}\\
&\le Xz^{-r}
 \prod_{p\le X}(1-z/p)^{-1}.
\end{aligned}
\]
The \(p=2\) factor is \(2r\). For \(p\ge3\), the terms beyond the linear term in the logarithm have uniformly bounded sum, so
\[
\prod_{3\le p\le X}(1-z/p)^{-1}
\le C\exp\left(z\sum_{p\le X}\frac1p\right)
\le C(1+\log X)^{2e}.
\]
Finally \(z^{-r}\ll2^{-r}\), proving (28).

For exact rank, there is the explicit lower bound
\[
\boxed{
\pi\!\left(\frac{X}{2^{r-1}}\right)-1
\le A_r(X)\le A_{\ge r}(X),
}
\tag{29}
\]
obtained from \(n=2^{r-1}p\), \(p>2\).

In the range
\[
\log\log X=o(r),\qquad r=o(\log X),
\]
(28), and (29) with the standard prime-counting lower bound, give
\[
A_{\ge r}(X)=X\exp(-(\log2+o(1))r),
\]
\[
A_r(X)=X\exp(-(\log2+o(1))r).
\tag{30}
\]
These are logarithmic-scale estimates, not a claim of a uniform asymptotic \(Xr2^{-r}\) without additional factors.

The same exponential scale remains inside \(S\). For example, multiples of \(3\cdot2^{r-1}\) give a lower bound for the high-rank part of the \(3\)-branch; values \(3\cdot2^{r-2}p\), \(p>3\), give an exact-rank lower bound.

### 4.2 The proposed cutoff produces no fixed power saving

Take
\[
r=\lfloor\varepsilon L(U)\rfloor+1,\qquad X=U^a,
\]
where \(\varepsilon,a>0\) are fixed. Then
\[
\frac{A_{\ge r}(X)}X
=
\exp\left(
-(\varepsilon\log2+o(1))
\frac{\log U}{\log\log U}
\right)
=U^{-o(1)}.
\tag{31}
\]

The density tends to zero, but for every fixed \(\delta>0\) it is eventually larger than \(U^{-\delta}\). Likewise,
\[
2^r=U^{o(1)}.
\tag{32}
\]
Neither fact yields a fixed exponent improvement at this cutoff.

### 4.3 Combining the count with the pointwise capacity

Let
\[
\Delta_r=C r2^{-r}(1+\log M)^{2e}.
\]
Equation (28) gives \(A_{\ge r}(Y)\le\Delta_rY\) uniformly for \(Y\le M\).

Partial summation gives
\[
\sum_{\substack{x>X\\\Omega(x)\ge r}}\frac1{x^2}
\le\frac{2\Delta_r}{X}.
\]
Using (3),
\[
\sum_{\substack{x>X\\\Omega(x)\ge r}}\frac{C_N(x)}x
\le\frac{2MH\Delta_r}{X}.
\tag{33}
\]
The total-mass alternative is \(N/X\).

Similarly,
\[
\sum_{\Omega(x)\ge r}C_N(x)
\le MH\Delta_r(1+\log M).
\tag{34}
\]

For every fixed \(s>\rho\), the inherited moment bound is
\[
D_s^{\mathrm{hi}}
=\sum_{\Omega(x)\ge r}\frac{C_N(x)}{x^s}
\le U^{1+o(1)}.
\]
Hölder therefore gives
\[
H_{\mathrm{hi}}
\le
U^{1/s+o(1)}
\min\{N,MH\Delta_r(1+\log M)\}^{1-1/s}.
\tag{35}
\]

But throughout the scalar region,
\[
\widehat\mu+\widehat h-\widehat\nu
\ge3-\frac{\widehat\nu}{2}
\ge3-\rho>0.
\tag{36}
\]
Because \(\Delta_r=U^{-o(1)}\), the second mass bound in (35) is larger than \(N\) by a fixed power. Thus it does not improve the mass bound.

The resulting exponent is
\[
\frac1\rho+\left(1-\frac1\rho\right)\widehat\nu,
\]
which is strictly larger than \(\rho\), since
\[
\widehat\nu\ge3>\rho+1.
\]
The existing extraction transfer \(H\le U^{\rho+o(1)}\) remains stronger.

**Conclusion of the requested optimization.** For every fixed \(\varepsilon>0\), the low-rank contribution is \(U^{1+o(1)}\), but the listed high-rank counting, pointwise, mass, and moment estimates retain the upper exponent \(\rho\). Optimizing fixed \(\varepsilon\) does not produce \(\sigma<3/2\).

Taking \(\varepsilon\) to grow with \(U\) is not licensed by Theorem 4 of ANS-033A: its constant \(D_A\) is only controlled for fixed \(A\). Even the larger cutoff range in (20) still gives only a subpower density saving.

### 4.4 Why the old kernel can genuinely concentrate at high rank

The failure is not merely a loose estimate of how many high-rank integers exist.

**PROVED about the ordered-factorization envelope.** Fix \(1<s<\rho\). Choose a finite \(B\) such that
\[
Z_B(s):=\sum_{m=2}^{B}m^{-s}>1.
\]
Consider all length-\(k\) words with letters in \(\{2,\ldots,B\}\), weighted by the inverse \(s\)-power of their product. Their total weight is \(Z_B(s)^k\).

There are only \(O_B(k^{\pi(B)})\) possible products, because their prime exponents are \(O_B(k)\). Thus some product \(n_k\) satisfies
\[
\frac{q(n_k)}{n_k^s}
\ge \frac{Z_B(s)^k}{O_B(k^{\pi(B)})},
\tag{37}
\]
while
\[
2^k\le n_k\le B^k,\qquad
k\le\Omega(n_k)\le k\log_2B.
\]

Append a factor \(3\) to each word to place the products inside the \(3\)-branch. This changes the bound by only a constant.

For example, set \(U=B^k\). These products are at most \(3U\), have rank \(\asymp\log U\), and satisfy
\[
\frac{q(3n_k)}{(3n_k)^s}
\ge U^{\delta_s-o(1)}
\]
for some \(\delta_s>0\).

Therefore deleting all ranks up to any fixed multiple of \(L(U)\) does not remove the polynomial growth of the old envelope below its abscissa. This is an envelope obstruction, **not** a construction of actual counters or a \(W_2\) trajectory.

## 5. Closed values and per-tick bounds: what remains unconverted

The cumulative inverse-count estimate is valid:
\[
C_N(x)\le\mathcal I(R_x(N)+\beta_x),
\qquad
\mathcal I(z)\sim\frac{z\log z}{\log\log z}.
\tag{38}
\]
I use \(\mathcal I\) to distinguish this inverse function from the harmonic sum \(H\).

Its multiplicative loss is subpower when applied once. It is not harmless when iterated through an uncontrolled number of divisor levels. The uniform multinomial theorem controls this iteration over its stated rank range; it does not give the missing high-rank moment estimate.

The per-tick inequality in ANS-031B, lines 725–740, is
\[
n_y(I_u)\le
\left(
1+\sum_{\substack{d\mid y\\3\le d<y\\d\ne3}}n_d(I_u)
\right)G_{\mathcal Q}(Z_y).
\tag{39}
\]
This retains two quantities that have not been controlled in aggregate:

1. the number of active sources \(y\);
2. the repeated use of a proper-divisor event across different sources.

The bounds for \(6,9,3q,8\), and \(12\) in ANS-031B, lines 744–796, do not supply such aggregate control. The harmonic localization (25) also shows that controlling any fixed-rank collection is insufficient.

I therefore do **not** assert that the complete chronological hypotheses have been shown incapable of proving a stronger transfer. What is proved is that the specified rank split and its scalar counting estimates do not provide that transfer.

## 6. Feeding the cubic events into the two-step harmonic inequality

### 6.1 The correct ratios

At a sufficiently late cubic terminal event, write the local segment as
\[
z,\ y,\ x,\ 3,\ w,
\]
at positions \(t-1,t,t+1,t+2,t+3\), with \(U_t=u\). Then
\[
x>(u+2)^3,\qquad w=u+3.
\tag{40}
\]

The relevant two-step ratios are
\[
\frac{x}{z},\qquad
\frac3y,\qquad
\frac{u+3}{x}.
\tag{41}
\]
They are not the one-step ratios \(x/y\) and \(3/x\).

Also, the available hypotheses do not force \(x/y>1\): the supplier can be as large as \(u^{2\rho+o(1)}\), whereas the target is only known to exceed \(u^3\).

### 6.2 Exact accounting of the truncation gain

Put
\[
r_t=\frac{a(t+2)}{a(t)},\qquad
w_t=(1+\log r_t)_+,
\]
and
\[
D_N=\sum_{t=2}^{N-2}(-1-\log r_t)_+.
\]
Since \(v_+=v+(-v)_+\), telescoping gives the exact identity
\[
\boxed{
\sum_{t=2}^{N-2}w_t
=
N-3+\log\frac{a(N-1)a(N)}2+D_N.
}
\tag{42}
\]

At a cubic event, its heavy divisor satisfies
\[
C_t(d)\ge u^{3-o(1)}.
\]
Since \(C_t(d)/d\le H_t\le u^{\rho+o(1)}\),
\[
y>d\ge u^{3-\rho-o(1)}.
\tag{43}
\]
The two contractions in (41) consequently contribute at least
\[
\begin{aligned}
\left(\log\frac y3-1\right)_+
+
\left(\log\frac{x}{u+3}-1\right)_+
&\ge(3-\rho-o(1))\log u+(2-o(1))\log u\\
&=(5-\rho-o(1))\log u.
\end{aligned}
\tag{44}
\]

For distinct cubic terminal events, these selected pairs of two-step indices are disjoint. Two such terminal positions cannot be adjacent, or separated by two positions, because the successor of the intervening \(3\) is \(u+3>3\). Removing endpoint events costs only \(O(1)\) terms.

There is one terminal event per tick, and all but \(o(U)\) ticks are cubic. Hence
\[
\sum_{\text{cubic ticks}}\log u=(1-o(1))U\log U.
\]
Thus
\[
\boxed{D_N\ge(5-\rho-o(1))U\log U.}
\tag{45}
\]

This is a valid strengthened numerator. Combining it with the unchanged layer-cake upper bound gives
\[
\boxed{
H^2\ge
\frac{N-3+(5-\rho-o(1))U\log U}
     {e\mathfrak h_M}.
}
\tag{46}
\]

### 6.3 Why this does not give \(H\ge N^{0.577}\)

Because \(U\le N^{1/3+o(1)}\),
\[
U\log U=o(N).
\tag{47}
\]
Thus (46) has the same fixed exponent \(1/2\).

Moreover, the selected terminal terms have total contribution at most
\[
O(U\log M)=O(U\log U).
\]
So their directly forced contribution is indeed \(\Theta(U\log U)\), not a hidden polynomially larger quantity.

There is also an absolute limitation of this particular numerator argument:
\[
0\le w_t\le1+\log M,
\]
hence
\[
\boxed{\sum_t w_t\le N(1+\log M).}
\tag{48}
\]
Therefore strengthening only the lower estimate for this sum, while retaining
\[
\sum_t w_t\le e\mathfrak h_MH^2,
\]
cannot force any fixed exponent greater than \(1/2\).

Obtaining \(H\ge N^{0.577}\) through this framework requires a polynomial improvement in the **upper capacity estimate**, or additional inequalities beyond this logarithmic numerator. A numerator of order \(N^{1.154+o(1)}\) is impossible by (48).

This is a limitation of the stated argument, not a proof that the desired harmonic lower bound is false.

### 6.4 Building the counters does not create disjoint cubic costs

The old chronological example in ANS-023A is not a valid witness for the enlarged system: it already violates the cubic maximum condition. I do not reuse it as such.

The remaining stock-versus-expenditure distinction can be stated without that example. At horizon \(N\), the correct accumulated demand is
\[
\sum_i\bigl(Q(x_i)+1\bigr)
\le
\sum_d m(d)C_N(d),
\tag{49}
\]
where \(m(d)\) counts selected suppliers having \(d\) as a proper divisor.

The heavy-divisor theorem forces some \(m(d)\) to be large; it does not bound it from above. Replacing the right side by \(\sum_d C_N(d)=N\) would discard this multiplicity.

A monotone stock reaching size \(u^3\) at clock \(u\) requires total growth of order \(U^3\), rather than \(\sum_{u\le U}u^3\asymp U^4\), if the accumulated stock remains usable.

At vertex \(A\), the scalar placement
\[
C_N(d)=U^{3+o(1)},\qquad d=U^{3/2+o(1)}
\]
has harmonic cost
\[
\frac{C_N(d)}d=U^{3/2+o(1)}=N^{1/2+o(1)}.
\tag{50}
\]
Equation (13) actually forces this value scale at that vertex. By Section 3, such a divisor must have very large rank.

This is a compatible scalar placement, not a constructed chronological counter history. Excluding it requires information about how its visits and outputs can occur.

## 7. Line-specific assessment and the exact missing estimate

| Passage | Verdict | Explanation |
|---|---|---|
| the request: the three proposed contradiction criteria | **CORRECT** | Each contradicts the retained cubic bounds and transfer/harmonic inequalities. |
| Lines 16–18: a uniform prime-zeta-range moment would now finish | **CORRECT** | The complete implication is written below. |
| Lines 21–22: sixth- and fourth-power capacities | **CORRECT, redundant at fixed-power level** | Equations (4)–(7); both follow at exponent level from (9). |
| Lines 29–31: the multinomial envelope “replaces … the kernel” | **GAP if interpreted globally** | It supplies a truncated estimate; the unrestricted weighted series has multiplier \(D_AL(U)P(s)\). |
| Lines 32–34: low-rank loss \(U^{\varepsilon+o(1)}\) | **CORRECT, improvable** | Theorem 1 gives low-rank harmonic mass \(U^{1+o(1)}\) for every fixed \(\varepsilon\). |
| Lines 35–37: high-rank counting might yield a fixed exponent saving | **NOT OBTAINED** | The density loss at the proposed cutoff is \(U^{-o(1)}\); equations (33)–(36) retain the old exponent. |
| Lines 41–42: supplier “counter \(>u^3\)” | **CORRECT only for \(F_t(y)\)** | The own count \(C_t(y)\) need not exceed \(u^3\). A proper divisor has count \(u^{3-o(1)}\). |
| Lines 42–44: scale expansion followed by contraction | **GAP as stated** | \(x/y>1\) is not forced, and the two-step ratios are (41). |
| Lines 44–45: charging the terminal contractions to the harmonic sum | **CORRECT after repair, insufficient** | It yields (46), whose added term is \(o(N)\). |
| ANS-033A, lines 444–462: charging all cubic demands to separate positions | **GAP remains** | The multiplicities \(m(d)\) in (49) cannot be dropped. |

Here is a precise sufficient missing statement.

**Unproved hypothesis.** For \(s_*=1.45\), for every \(\delta>0\), all sufficiently large horizons under \(W_2\) satisfy
\[
\sum_{\substack{x\in S\\\Omega(x)>L(U)}}\frac{C_N(x)}{x^{s_*}}
\le U^{1+\delta}.
\tag{51}
\]

The low-rank part is \(U^{1+o(1)}\) by Theorem 1, since \(x^{-s_*}\le x^{-1}\). The outside-\(S\) part is \(U^{1+o(1)}\) by ANS-023B (26), since \(s_*>\lambda\). Thus (51) would imply
\[
D_{s_*}:=\sum_xC_N(x)x^{-s_*}\le U^{1+o(1)}.
\tag{52}
\]

The inherited extraction uses counts \(r(x)\le C_N(x)\) satisfying
\[
H\le\frac43\sum_x\frac{r(x)}x+O(1),
\qquad
\sum_xr(x)\le A_{N+2}(Q),
\qquad Q\le U^{1+o(1)}.
\]
Applying (52) at the shifted horizon,
\[
A_{N+2}(Q)\le Q^{s_*}D_{s_*}.
\]
Hölder then gives
\[
\sum_x\frac{r(x)}x
\le D_{s_*}^{1/s_*}
     (Q^{s_*}D_{s_*})^{1-1/s_*}
=D_{s_*}Q^{s_*-1}
\le U^{s_*+o(1)}.
\]
Consequently,
\[
N\le H^2N^{o(1)}
\le U^{2.9+o(1)},
\]
contradicting
\[
N\ge(2-o(1))U^3.
\]

All inequalities in this conditional chain have the required direction. The missing step is specifically (51), with uniformity over the growing high-rank range.

## 8. Verification and scope

**NUMERICAL sanity checks only.** The program `sanity.py` (not included here) performed:

- evaluation of \(\rho,\lambda,\beta,\sigma_0\), with 100 terms in the Möbius formula for the prime-zeta evaluation;
- substitution of all four vertices into the listed scalar inequalities;
- 14,997 exact integer checks of
  \[
  q_\kappa(n)\le m(n)\kappa(1+\kappa)^{\Omega(n)-1}
  \]
  for \(2\le n\le5000\) and \(\kappa=1,2,3\);
- 24 rank-count lower-bound checks at \(X=100,1000,5000\).

All checks passed. Saved output is in `sanity_results.json` (not included here). These computations support the algebraic sanity checks; the asymptotic conclusions above rest on the written proofs.

**Search record.** On 2026-12-06 JST, I searched:

- `"A384336" infinitely`;
- `site:arxiv.org "A384336"`;
- `site:github.com/the-omega-institute/trureturing "A384336"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`.

The retrieved [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the general recurrence assertion as conjectural. This was a limited indexed search, not an exhaustive audit of repository contents or pending submissions; no priority claim is made.

Final verification time, read from `TZ=Asia/Tokyo date`: **2026-12-06 11:24:29 JST**.
