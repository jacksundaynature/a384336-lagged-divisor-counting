> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its Theorems 1, 2, 4, 5, 6 were checked by Claude (`ANS-032-claude-referee-of-ANS-029-031.md`): correct (Theorem 6 given the density of the certified closed set). **§3, §4, §5, §7, §9 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-031A — Uniform multiplicity bounds and the limits of local closedness

**Executive summary**

- **PROVED under \(W_2\):** there is a constant \(C\), independent of \(y\) and its rank, such that
  \[
  \mu(y)\le C^{\Omega(y)+1}\bigl(\Omega(y)!\bigr)^2
  \qquad(y\notin S).
  \]
  This includes integers with small prime factors. An explicit, computable divisor recursion using only a fixed cutoff for closed primes is also given below.
- **PROVED:** a gap hypothesis restricted to \([L,N]\) gives
  \[
  C_N(x)\le L-1+(g-1)(R_x(N)+1),
  \]
  not the asserted estimate without a low-output term.
- **PROVED:** if \(Q(z)\ge\lambda z-B\), cumulative skipping gives the sharper estimate
  \[
  C_N(x)\le(\lambda^{-1}-1)(R_x(N)+\beta_x)+B/\lambda.
  \]
  Relative lower density \(\delta\) among non-\(S\) integers permits every coefficient \(\kappa>2/\delta-1\).
- **PROVED:** the correct chain kernel is
  \[
  \sum_{n\ge1}\frac{q_\kappa(n)}{n^s}
  =\frac1{1-\kappa(\zeta(s)-1)}.
  \]
  Its abscissa satisfies \(\zeta(\rho_\kappa)=1+1/\kappa\). The outside-\(S\) envelope has no emitter factor, but still has nontrivial chain multiplicities.
- **PROVED:** the resulting mass and harmonic inequalities do not contradict the supplied bounds on \(U\) and \(M\). A static family satisfies even \(C(x)\le R_x+2\), bounded outside-\(S\) counts, and those scalar inequalities.
- **PROVED for the local automaton:** with closed proper divisors, put
  \[
  h_y=\#\{d\mid y:1<d<y,\ d\le V_{A(y)}+4\}.
  \]
  The two-visit word has outputs \(2^k+1+h_y\) and \(2^{k+1}\).
- **PROVED for the local automaton:** for every squarefree rank \(k\ge3\), whenever that two-visit word is admissible, another word is admissible. Thus the proposed compulsory-output test does not characterize forced closedness.
- **NUMERICAL:** exhaustive scalar enumeration covered all 53 values of \(h\) for \(k=3,4,5\), plus three frozen-factor models. None had a singleton two-visit language. Explicit alternatives were replayed on the full Boolean divisor lattice for all \(6+24+120\) permutations of strongly separated prime labels.
- **REMAINING GAP:** positive density of the actual closed set, a rank-independent closedness theorem, and a contradiction to \(W_2\) remain unproved. The local alternatives do not construct their \(E\)-suppliers. No polynomial-in-\(\tau(y)\) lifetime bound is established.
- **Scope of the numerical completion:** all clock-order types relevant to the closed-proper-divisor test are covered by the scalar reduction. This is not an exhaustive enumeration of full divisor lattices allowing arbitrary exceptional proper-node histories.

## 1. Definitions and retained inputs

Throughout, assume \(W_2\), and write
\[
S=3\mathbb N_{>0}\cup4\mathbb N_{>0},
\qquad
C_t(x)=\#\{i\le t:a(i)=x\},
\qquad
\mu(x)=C_\infty(x).
\]
Also put
\[
U=C_N(3),\qquad V=C_N(4),\qquad
M=\max_{t\le N+1}a(t),
\]
and
\[
H=\sum_x\frac{C_N(x)}x,\qquad
F_N(x)=\sum_{d\mid x}C_N(d),\qquad
G=\sum_{x\le M}\frac{F_N(x)}x.
\]

For \(x\ge5\), its \(j\)-th visit has successor
\[
\beta_x+j+R_x(t),
\qquad
\beta_x=2+2\mathbf1_{2\mid x},
\qquad
R_x(t)=\sum_{\substack{d\mid x\\3\le d<x}}C_t(d).
\tag{1}
\]

A closed value \(m\ge5\) has exactly its two compulsory arrivals \(A(m),B(m)\). Therefore a source other than \(3,4\) never outputs it. This exact avoidance statement is ANS-029A, lines 633–637.

The retained conditional inputs are:

1. All sufficiently large primes are closed.
2. Every fixed integer outside \(S\) has finite multiplicity.
3. \(V_t\sim\sqrt{U_t}\); see ANS-010, lines 164–199.
4. The certified closed set \(\mathcal Q\) of ANS-029A satisfies
   \[
   Q(z):=\#(\mathcal Q\cap[1,z])
   \sim \frac{z\log\log z}{\log z}.
   \tag{2}
   \]
5. The harmonic inequality is
   \[
   N-3\le eHG,\qquad G\le\mathfrak h_M H.
   \tag{3}
   \]
6. The supplied maximum and time bounds are
   \[
   M\le\frac{N+T_N^2}{2},\qquad T_N=N^{o(1)},
   \qquad
   U\le\sqrt{N/2}+O(\sqrt N/\log N).
   \tag{4}
   \]

The calculations below remain compatible even with the stronger, literal bound \(U\le\sqrt{N/2}\).

## 2. What closed-set density actually gives

### 2.1 A finite gap theorem

**Theorem 1 — PROVED.**  
Fix a horizon \(N\), integers \(L,g\ge1\), and a set \(\mathcal C\) of closed values. Suppose every integer interval of \(g\) consecutive values contained in \([L,M]\) meets \(\mathcal C\). Then, for every \(x\ge5\),
\[
\boxed{
C_N(x)\le L-1+(g-1)(R_x(N)+1).
}
\tag{5}
\]

**Proof.** Successive outputs of \(x\) strictly increase, so at most \(L-1\) of them are below \(L\).

Partition its remaining visits into blocks on which the proper-divisor count is constant. Within a block, the outputs are consecutive integers avoiding \(\mathcal C\), so the block has at most \(g-1\) visits. There are at most \(R_x(N)+1\) blocks. ∎

Thus a hypothesis only on \([N^\delta,N]\) leaves an additive \(O(N^\delta)\). It does not give an \(O(1)\) additive term.

For a gap hypothesis beginning at a fixed \(L\), the linear coefficient is \(g-1\), with an additive constant depending on \(L,g\).

### 2.2 A stronger cumulative inequality

Let \(\mathcal C\) be any set of closed values and write
\[
Q_{\mathcal C}(z)=\#(\mathcal C\cap[1,z]).
\]

**Theorem 2 — PROVED.**  
Suppose
\[
Q_{\mathcal C}(z)\ge\lambda z-B
\qquad(z\ge0),
\qquad 0<\lambda\le1.
\tag{6}
\]
Then
\[
\boxed{
C_N(x)\le
\frac{1-\lambda}{\lambda}\bigl(R_x(N)+\beta_x\bigr)
+\frac B\lambda
\qquad(x\ge5).
}
\tag{7}
\]

**Proof.** Put \(K=C_N(x)\). If \(K>0\), let \(t_*\) be its last visit by \(N\), and put \(R_*=R_x(t_*)\). Its last output is
\[
z=\beta_x+K+R_*.
\]
The \(K\) outputs are distinct members of \([1,z]\), all outside \(\mathcal C\). Consequently
\[
Q_{\mathcal C}(z)\le z-K=\beta_x+R_*.
\]
Combining this with (6),
\[
\lambda K\le(1-\lambda)(\beta_x+R_*)+B.
\]
Now \(R_*\le R_x(N)\). The zero-visit case is immediate. ∎

This strengthens the use of \(Q(C_N(x))\) proposed in the request: retaining the entire last output subtracts \(1\) from the coefficient.

Since
\[
\#([1,z]\setminus S)=z/2+O(1),
\]
relative lower density \(\delta>0\) among non-\(S\) integers implies (6) for every
\[
0<\lambda<\delta/2
\]
with some fixed \(B\). Hence it gives
\[
C_N(x)\le\kappa R_x(N)+b_\kappa
\tag{8}
\]
for every
\[
\boxed{\kappa>2/\delta-1.}
\tag{9}
\]

In particular, density one within the complement of \(S\) gives coefficients arbitrarily close to \(1\), not arbitrarily close to zero.

## 3. The exact divisor-chain calculation

Assume, for this section, that fixed constants \(\kappa>0,b\ge3\) satisfy
\[
C_N(x)\le b+\kappa R_x(N)\qquad(x\ge5).
\tag{10}
\]

### 3.1 The kernel and pointwise envelope

Define
\[
q_\kappa(1)=1,\qquad
q_\kappa(n)=\kappa\sum_{\substack{d\mid n\\d<n}}q_\kappa(d)
\quad(n>1),
\tag{11}
\]
and
\[
w_\kappa(n)=\sum_{d\mid n}q_\kappa(d).
\tag{12}
\]

Thus \(q_\kappa(n)\) counts ordered factorizations of \(n\), with weight \(\kappa^\ell\) for a factorization of length \(\ell\).

**Theorem 3 — PROVED.**
\[
\boxed{
C_N(x)\le
b\,w_\kappa(x)
+U\,\mathbf1_{3\mid x}q_\kappa(x/3)
+V\,\mathbf1_{4\mid x}q_\kappa(x/4).
}
\tag{13}
\]

**Proof.** The right side is the solution of the full proper-divisor recursion with forcing
\[
b+U\mathbf1_{x=3}+V\mathbf1_{x=4}.
\]
It dominates \(C_N(1)=3,C_N(2)=2,U,V\) at \(1,2,3,4\). At every other integer, induction over proper divisors and (10) establish domination. Including divisors \(1,2\) only enlarges the upper bound. ∎

For \(x\notin S\), both emitter terms vanish:
\[
\boxed{C_N(x)\le b\,w_\kappa(x).}
\tag{14}
\]

The disappearance of \(U\) is real. The disappearance of chain multiplicities is not.

For example,
\[
w_\kappa(p^a)=(1+\kappa)^a.
\tag{15}
\]
For a squarefree integer with \(r\) prime factors,
\[
q_\kappa(p_1\cdots p_r)
=\sum_{j=1}^r \kappa^j j!\,{r\brace j}
\ge\kappa^r r!.
\tag{16}
\]
Therefore neither a uniform constant bound nor a bound \(O(g^{\Omega(x)})\) follows from the linear recursion.

### 3.2 Dirichlet series and abscissa

Expanding by factorization length gives
\[
\boxed{
\mathcal D_\kappa(s):=
\sum_{n\ge1}\frac{q_\kappa(n)}{n^s}
=\frac1{1-\kappa(\zeta(s)-1)}
}
\tag{17}
\]
and
\[
\boxed{
\sum_{n\ge1}\frac{w_\kappa(n)}{n^s}
=\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
}
\tag{18}
\]

Both series have abscissa
\[
\boxed{\zeta(\rho_\kappa)=1+1/\kappa.}
\tag{19}
\]
Indeed, their nonnegative geometric expansion converges exactly when
\(\kappa(\zeta(s)-1)<1\).

The case \(\kappa=1\) is the standard ordered-factorization series; see [Fink, *Properties of the recursive divisor function and the number of ordered factorizations*](https://arxiv.org/abs/2307.09140). Equations (17)–(19) are also derived directly above.

**Numerical values:**
\[
\begin{array}{c|c}
\kappa&\rho_\kappa\\ \hline
1&1.72864723899818\ldots\\
2&2.18528545178748\ldots\\
3&2.52138975790328\ldots
\end{array}
\]

### 3.3 The restricted outside-\(S\) series

The complement of \(S\) consists of \(3\)-free integers with \(2\)-adic valuation at most one. Put
\[
Z(s)=\zeta(s)(1-2^{-s})(1-3^{-s}),\qquad
D(s)=1-\kappa(Z(s)-1).
\]
Separating the terms with zero or one factor \(2\) gives
\[
\boxed{
\sum_{n\notin S}\frac{w_\kappa(n)}{n^s}
=
\frac{Z(s)}{D(s)}
+\frac{(1+\kappa)2^{-s}Z(s)}{D(s)^2}.
}
\tag{20}
\]

For clarity, this follows by marking the exponent of \(2\) with \(t\), expanding
\[
\frac{Z(s)(1+t2^{-s})}
 {1-\kappa(Z(s)(1+t2^{-s})-1)},
\]
and retaining the coefficients of \(t^0,t^1\).

Its abscissa is the root of
\[
\kappa(Z(s)-1)=1.
\tag{21}
\]
At \(\kappa=1\), this root is numerically
\[
1.24780720848779\ldots.
\]

More generally, restricting to integers whose prime factors are all at least \(P\) replaces \(\zeta(s)\) by
\[
Z_P(s)=\prod_{p\ge P}(1-p^{-s})^{-1}.
\]
The corresponding abscissa solves
\[
\kappa(Z_P(s)-1)=1.
\tag{22}
\]
For every fixed finite \(P\), it is greater than \(1\). It approaches \(1\) as \(P\to\infty\).

### 3.4 Mass and harmonic consequences

Summing (13) gives the precise finite mass bound
\[
\boxed{
N\le
b\sum_{x\le M}w_\kappa(x)
+U\sum_{n\le M/3}q_\kappa(n)
+V\sum_{n\le M/4}q_\kappa(n).
}
\tag{23}
\]

For any fixed \(s>\rho_\kappa\), put
\[
K_s=\mathcal D_\kappa(s)
\left(b\zeta(s)+\frac U{3^s}+\frac V{4^s}\right).
\]
Then
\[
\sum_x\frac{C_N(x)}{x^s}\le K_s,
\]
and therefore
\[
\boxed{
N\le M^sK_s,\qquad
H\le M^{s-1}K_s,\qquad
G\le M^{s-1}\zeta(s)K_s.
}
\tag{24}
\]
The last inequality follows from
\[
\sum_{n\ge1}\frac{F_N(n)}{n^s}
=\zeta(s)\sum_x\frac{C_N(x)}{x^s}.
\]

Combining with the two-step inequality,
\[
\boxed{
N-3\le e\,\zeta(s)M^{2(s-1)}K_s^2.
}
\tag{25}
\]

Hölder gives another useful form:
\[
H\le K_s^{1/s}N^{1-1/s}.
\tag{26}
\]
Together with \(N-3\le e\mathfrak h_MH^2\), this yields, for fixed \(\kappa,b\),
\[
U+1\ge N^{1-\rho_\kappa/2-o(1)}.
\tag{27}
\]
Even at the limiting coefficient \(\kappa=1\), the exponent is only
\[
1-\rho_1/2=0.13567638050090\ldots.
\]
This is weaker than the retained \(W_2\) lower bound from the earlier harmonic-transfer argument.

There is also a structural limitation to using the displayed \(G\): since
\[
H\ge U/3,\qquad
G\ge\frac U3\,\mathfrak h_{\lfloor M/3\rfloor},
\tag{28}
\]
one cannot hope to make this \(HG\) uniformly smaller than a fixed multiple of \(U^2\).

### 3.5 Growing gaps require growing-parameter estimates

For a gap length \(g(N)\), the relevant coefficient in (5) is
\[
\kappa_N=g(N)-1.
\]
One must use \(q_{\kappa_N}\), not a fixed kernel while absorbing its change into \(N^{o(1)}\).

As \(\kappa\to\infty\),
\[
\rho_\kappa=\log_2\kappa+o(1).
\tag{29}
\]
Thus \(g(N)=(\log N)^A\) already produces an abscissa growing on the order of \(\log\log N\).

Also, \(g(N)=N^{o(1)}\) does not imply
\(g(N)^{\Omega(x)}=N^{o(1)}\) uniformly for \(x\le N\).

**Conclusion for item 1.** No contradiction follows from the requested fixed-gap or positive-relative-density hypotheses through these chain, mass, and harmonic comparisons. A weakest gap hypothesis sufficient for an actual dynamical contradiction has not been established here. That question requires information beyond the linear crossing inequality.

## 4. A static obstruction to the proposed scalar contradiction

The following construction shows that the compatibility above is not just an artifact of writing weak exponents.

**Proposition — PROVED about a static relaxation.**  
There are finite count arrays with \(U\to\infty\) satisfying
\[
C(x)\le R_x+2\quad(x\ge5),\qquad
C(x)\le2\quad(x\notin S,\ x\ge5),
\tag{30}
\]
as well as
\[
V\sim\sqrt U,\qquad
N\sim3U^2,\qquad
M\sim\frac54U^2,
\tag{31}
\]
and
\[
N\le eHG,\qquad U\le\sqrt{N/2},\qquad M\le N/2.
\tag{32}
\]

These are count arrays, not trajectories of the recurrence.

**Proof.** Let \(f=q_1\), restricted to \(2,3\)-smooth integers. Its Dirichlet series is
\[
\sum_{n\in\langle2,3\rangle}\frac{f(n)}{n^s}
=
\frac1{2-\bigl((1-2^{-s})(1-3^{-s})\bigr)^{-1}}.
\]
Its abscissa \(\sigma\) satisfies
\[
(1-2^{-\sigma})(1-3^{-\sigma})=\frac12,
\qquad
\sigma=1.43527908366941\ldots.
\tag{33}
\]

There is a sequence of such \(n\) for which
\[
f(n)=n^{\sigma+o(1)}.
\tag{34}
\]
For the upper bound, use convergence at every \(s>\sigma\). If a fixed smaller exponent bounded \(f(n)\) eventually, the series would converge below \(\sigma\), because the sum of \(n^{-\varepsilon}\) over \(2,3\)-smooth integers converges. A diagonal subsequence gives (34).

Put \(q=f(n)\), \(U=\lfloor q/2\rfloor\), and initially assign
\[
C(3d)=Uf(d)\qquad(d\mid n).
\]
Replace the top count by
\[
C(3n)=\lfloor Uq/2\rfloor.
\]
Give every integer through \(U+2\) count at least two, then set
\[
C(1)=3,\quad C(2)=2,\quad C(3)=U,\quad C(4)=\lfloor\sqrt U\rfloor.
\]
Finally give count one to the largest multiple of \(3\) not exceeding \(5U^2/4\).

For a core node \(3d\), the counts at its proper divisors \(3e\), \(e\mid d,e<d\), sum to \(Uf(d)\); reducing the top count preserves the inequality. Every other non-emitter has count at most two. This proves (30).

Since
\[
\sum_{d\mid n}f(d)=2f(n),
\]
the core mass after reducing the top is \(3Uq/2+O(1)\). The remaining additions cost \(O(U)\), giving (31).

The top node gives
\[
H\ge \frac{Uq}{6n}+O(1/n)
=U^{2-1/\sigma+o(1)}.
\]
The reverse exponent bound follows from the Dirichlet upper bounds and
\(\tau(n)=n^{o(1)}\). Therefore
\[
H=U^{2-1/\sigma+o(1)}.
\tag{35}
\]
Since \(2-1/\sigma>1\), we have \(H^2\gg N\). Also \(G\ge H\), proving the harmonic inequality. The remaining assertions follow immediately from (31). ∎

A finite instance was checked:
\[
\begin{array}{c|r}
n&432\\
f(n)&768\\
U&384\\
V&19\\
N&443125\\
M&184320\\
H&1744.4143800614\ldots
\end{array}
\]
The verification used exact rational arithmetic to check the stronger inequality \(N\le2H^2\).

This construction does **not** satisfy or disprove every temporal consequence of \(W_2\). It establishes the insufficiency of the stated static crossing, mass, maximum, and harmonic comparisons.

## 5. Exact clock bookkeeping for squarefree targets

Let
\[
y=p_1\cdots p_k,\qquad p_i\ge P_0\ge5,
\]
with distinct primes. Suppose every nontrivial proper divisor of \(y\) is closed, and choose \(P_0\) large enough that \(A(d)<B(d)\) for all \(d\ge P_0\).

Write
\[
\tau=2^k,\qquad n=\tau-2.
\]
There are \(n\) nontrivial proper divisors.

### 5.1 Which proper divisors have completed?

At \(t=A(y)\), the preceding term is \(3\), so there is no pending delivery from \(4\). Consequently
\[
\boxed{
B(d)<A(y)\iff d\le V_{A(y)}+4
\qquad(1<d<y).
}
\tag{36}
\]
Every proper \(A(d)\) has already occurred.

Define
\[
h=h_y=
\#\{d\mid y:1<d<y,\ d\le V_{A(y)}+4\}.
\tag{37}
\]
The proper-divisor count at \(A(y)\) is exactly
\[
D_A=n+h.
\tag{38}
\]
At \(B(y)\), every proper divisor has completed both visits, so
\[
D_B=2n.
\tag{39}
\]

If \(A(y)\) is the first target visit and \(B(y)\) the second, their outputs are therefore
\[
\boxed{
O_A=2^k+1+h,\qquad O_B=2^{k+1}.
}
\tag{40}
\]

Without the first-visit assumption, the exact \(A\)-output is instead
\[
2+j_A+n+h.
\tag{41}
\]
Thus calling (40) “forced” before excluding earlier \(E\)-visits would be circular.

### 5.2 Explicit separation conditions

The exact condition is (36), not an approximate comparison with \(\sqrt y\).

The stronger clock asymptotic gives
\[
V_{A(y)}+4=(1+o(1))\sqrt y.
\]
For any fixed \(\varepsilon>0\), sufficiently large \(y\) satisfying
\[
d\mid y,\quad d\ne1,y
\quad\Longrightarrow\quad
d\notin[(1-\varepsilon)\sqrt y,(1+\varepsilon)\sqrt y]
\tag{42}
\]
has exactly one completed member from every complementary pair \(d,y/d\). Hence
\[
h=2^{k-1}-1.
\tag{43}
\]
This gives
\[
\boxed{
O_A=3\cdot2^{k-1},\qquad O_B=2^{k+1}.
}
\tag{44}
\]
Both belong to \(S\).

Condition (42) is sufficient for this count formula uniformly in the number of divisors. It is **not** sufficient for closedness.

If only the weaker clock bounds
\[
c\sqrt U/\log(U+2)\le V\le C\sqrt U
\]
are used, divisors below the corresponding lower threshold have completed, and those above the upper threshold have not. Divisors in the intervening band require the exact clock.

## 6. The local closedness conjecture fails as a forcing rule

### 6.1 The complete scalar automaton

Under the closed-proper-divisor hypothesis, every proper-divisor event increases a scalar count \(D\) by one. Thus
\[
D=0,1,\ldots,2n.
\]

A state is \((D,j,\alpha)\), where \(j\) is the number of target visits already made and \(\alpha\in\{0,1,2\}\) records whether neither, only \(A\), or both compulsory target arrivals have occurred.

A target visit emits
\[
2+j+1+D.
\tag{45}
\]
The transitions are:

- A proper-divisor event increases \(D\) by one.
- An \(E\)-visit is allowed whenever (45) belongs to \(S\).
- The \(A\)-visit is compulsory at \(D=n+h\); that level cannot be left before \(A\).
- The \(B\)-visit is compulsory at \(D=2n\), after \(A\).
- Stopping is allowed after \(B\); admissible \(E\)-continuations are also allowed.

This model is finite: \(S\) has no run of three consecutive integers, so at a fixed \(D\) there are at most two target visits.

The identities of the proper divisors do not enter (45). Therefore all their arrival orders with the same \(h\) have the same scalar target language.

### 6.2 When is the two-visit word admissible?

For \(k\ge1\), its \(B\)-output is automatically divisible by four. By (40), its \(A\)-output belongs to \(S\) exactly when
\[
\boxed{
h\equiv-2^k-1\pmod3
\quad\text{or}\quad
h\equiv3\pmod4.
}
\tag{46}
\]

Equivalently:

- for odd \(k\): \(h\equiv0\pmod3\) or \(h\equiv3\pmod4\);
- for even \(k\): \(h\equiv1\pmod3\) or \(h\equiv3\pmod4\).

This is an admissibility criterion, not a uniqueness criterion.

### 6.3 No singleton language at squarefree rank at least three

**Theorem 4 — PROVED for the scalar automaton.**  
For every \(k\ge3\) and every \(0\le h\le2^k-2\), the language is not the singleton two-visit word.

**Proof.** If the two-visit word is inadmissible, the assertion is immediate. Suppose it is admissible.

If \(k\) is even, append one \(E\)-visit after \(B\). Its output is
\[
2^{k+1}+1,
\]
which is divisible by three.

Now suppose \(k\) is odd and \(h<n\). Keep the compulsory \(A\)-visit and insert two \(E\)-visits at \(D=2n-1\). Then make \(B\) at \(D=2n\). The last three outputs are
\[
2^{k+1}-1,\quad 2^{k+1},\quad 2^{k+1}+2,
\tag{47}
\]
divisible respectively by \(3,4,3\).

Finally suppose \(k\) is odd and \(h=n\). Make five early \(E\)-visits at proper counts
\[
0,0,1,2,2.
\]
They output
\[
3,4,6,8,9.
\]
Then make \(A,B\), both at \(D=2n\). Their outputs are
\[
2^{k+1}+4,\qquad 2^{k+1}+5,
\]
divisible respectively by four and three. Since \(k\ge3\), all the prescribed proper-count levels exist. ∎

In the regular separation regime (43), the alternatives are particularly simple:
\[
\begin{array}{c|c|c}
k&\text{two-visit outputs}&\text{alternative}\\ \hline
3&12_A,16_B&12_A,15_E,16_E,18_B\\
4&24_A,32_B&24_A,32_B,33_E\\
5&48_A,64_B&48_A,63_E,64_E,66_B
\end{array}
\tag{48}
\]

These alternatives survive the prohibition of all pre-\(A\) target visits.

The rank-three example already appears in ANS-027A, lines 269–272. The argument above explains its general parity pattern.

### 6.4 Consequences for the proposed equivalence

The proposed criterion has two separate problems.

First, closed proper divisors and admissible compulsory outputs do not force the absence of \(E\)-visits. Theorem 4 disproves that implication within the proposed local language.

Second, the local language does not make closedness of every proper divisor necessary for a two-visit target history. For example, ANS-027A, lines 273–277, permits
\[
\mu(pq)=6,\qquad
pqr:\ 16_A,20_B.
\tag{49}
\]

Neither statement constructs an actual \(W_2\) trajectory. Therefore the appropriate assessment is:

> **The proposed “if and only if” is false as a characterization supplied by the local automaton. Its validity as a separate theorem about the actual sequence is unproved.**

### 6.5 Density consequence

For fixed \(P_0\), the squarefree integers with all prime factors at least \(P_0\) have positive natural density
\[
\prod_{p<P_0}(1-p^{-1})
\prod_{p\ge P_0}(1-p^{-2}).
\tag{50}
\]

The singleton-language method above certifies no squarefree targets of rank at least three under its closed-proper-divisor hypothesis. Adding the independently proved prime and semiprime results still gives a bounded-\(\Omega\) set, of density zero.

Thus this proposed certification method does not produce positive relative density in (50). The density of the **actual** closed set remains undetermined.

## 7. Small prime factors and fixed offsets

Let \(y=az\), with \((a,z)=1\), where \(a\notin S\) is fixed and \(z\) is squarefree with \(k\) new prime factors. Suppose:

1. all visits to the divisors of \(a\) finish before the relevant variable histories;
2. every proper divisor involving a new prime is closed.

Put
\[
b_a=\sum_{e\mid a}\mu(e)-1,
\qquad
n_a=\tau(a)(2^k-1)-1.
\tag{51}
\]
If \(h_a\) variable proper divisors have completed their \(B\)-visits before \(A(y)\), the two-visit word has outputs
\[
\boxed{
b_a+1+n_a+h_a,\qquad b_a+2+2n_a.
}
\tag{52}
\]

This gives the exact fixed-offset version of the rule.

However:

- A finite prefix does not determine the lifetime counts \(\mu(5),\mu(7),\ldots\) under \(W_2\).
- If \(a\) ranges over divisors of a fixed squarefree product, there are finitely many offsets.
- If arbitrary powers of small primes are allowed, \(a\) ranges over an infinite set; the offsets are not a fixed finite collection.
- Even known offsets would establish only two-visit admissibility unless additional visits are excluded.

The uniform multiplicity theorem below avoids these offset difficulties.

## 8. A rank-uniform lifetime bound

### 8.1 An explicit recursion using closed primes only

Choose one integer \(P\ge5\) such that every prime at least \(P\) is closed. This single cutoff is independent of rank.

Let \(\ell_j\) denote the \(j\)-th prime at least \(P\), and define
\[
J_P(s)=\ell_{s+1}-1\qquad(s=0,1,2,\ldots).
\tag{53}
\]

Define \(m_P\) on integers outside \(S\) by
\[
m_P(1)=3,\qquad m_P(2)=2,
\]
and, for \(y\ge5\), by
\[
\boxed{
m_P(y)=
J_P\!\left(
\beta_y+\sum_{\substack{d\mid y\\3\le d<y}}m_P(d)
\right).
}
\tag{54}
\]

This is a finite, computable recursion over proper divisors once \(P\) is specified.

**Theorem 5 — PROVED under \(W_2\).**
\[
\boxed{\mu(y)\le m_P(y)\qquad(y\notin S).}
\tag{55}
\]

**Proof.** The complement of \(S\) is closed under taking divisors. Induct on \(y\).

Let \(Q_P(z)\) count primes at least \(P\) through \(z\). Exact closed-output avoidance gives
\[
Q_P(C_N(y))\le\beta_y+R_y(N).
\]
By induction,
\[
R_y(N)\le\sum_{\substack{d\mid y\\3\le d<y}}m_P(d).
\]
If this right side plus \(\beta_y\) is \(s\), then \(C_N(y)<\ell_{s+1}\), so
\(C_N(y)\le J_P(s)\). This holds for every \(N\), proving (55). ∎

This proof needs no new last-occurrence cutoff as the rank increases. It also works for small prime factors.

The cutoff \(P\) is conditional and is not numerically identified here. Once such a cutoff is supplied, (54) is explicit and requires no unknown lifetime counts.

### 8.2 A factorial-square bound from the certified semiprimes

The stronger count (2) gives a more useful rank envelope.

Define
\[
\mathcal H(s)=\max\{z\in\mathbb Z_{\ge0}:Q(z)\le s\}.
\]
There is a fixed \(K\ge1\) such that
\[
\mathcal H(s)\le
K(s+1)\frac{\log(s+e^e)}{\log\log(s+e^e)}
\qquad(s\ge0).
\tag{56}
\]
This follows by inversion of (2), enlarging \(K\) to cover the bounded initial range. The fixed-rank counting input behind (2) is Landau’s theorem; see, for example, [*Asymptotic density of \(k\)-almost primes*](https://arxiv.org/abs/1401.2694).

**Theorem 6 — PROVED under \(W_2\).**  
There exists one constant \(C\ge1\) such that
\[
\boxed{
\mu(y)\le C^{r+1}(r!)^2
\quad\text{for every }y\notin S,\quad r=\Omega(y).
}
\tag{57}
\]

**Proof.** An integer of rank \(r\) has at most \(\binom ri\) divisors of rank \(i\). Indeed, if its prime exponents are \(a_1,\ldots,a_j\), compare coefficients in
\[
\prod_{\nu=1}^j(1+t+\cdots+t^{a_\nu})
\le_{\rm coeff}(1+t)^r.
\]

Set
\[
B_r=C^{r+1}(r!)^2.
\]
Assume the bound holds at smaller ranks. Then, for \(y\ge5\) of rank \(r\),
\[
\beta_y+\sum_{\substack{d\mid y\\3\le d<y}}\mu(d)
\le4+\sum_{i=0}^{r-1}\binom ri B_i.
\tag{58}
\]
For \(C\ge2\),
\[
\begin{aligned}
\frac1{B_r}\sum_{i=0}^{r-1}\binom ri B_i
&=\sum_{j=1}^r\frac{C^{-j}}{j!(r)_j}\\
&\le\frac{e^{1/C}-1}{r}
\le\frac2{Cr},
\end{aligned}
\tag{59}
\]
where \((r)_j=r(r-1)\cdots(r-j+1)\).

Thus the argument of \(\mathcal H\) is at most
\[
D_r=4+\frac{2B_r}{Cr}.
\]
Uniformly for \(r\ge1\), and for sufficiently large \(C\),
\[
\frac{\log(D_r+e^e)}{\log\log(D_r+e^e)}
\le c_Cr,
\qquad
c_C=O\!\left(1+\frac{\log C}{\log\log C}\right).
\tag{60}
\]
For example, this follows by bounding the numerator by
\(r\log C+2r\log r+O(1)\) and the denominator below by
\(\log r+\log\log C\).

Using (56),
\[
\mathcal H(D_r)
\le Kc_C\left(5r+\frac{2B_r}{C}\right)
\le Kc_C\left(\frac5{C^2}+\frac2C\right)B_r.
\tag{61}
\]
Choose \(C\) large enough that the final coefficient is at most one and that \(B_0,B_1\) cover \(1,2\). Exact cumulative avoidance then gives
\[
\mu(y)\le\mathcal H(D_r)\le B_r.
\]
This completes the induction. ∎

For squarefree \(y\), this implies
\[
\mu(y)\le
\exp\!\bigl(2r\log r+O(r)\bigr)
=\tau(y)^{O(\log\log\tau(y))}.
\tag{62}
\]
It is not a polynomial bound in \(\tau(y)\).

The same argument bounds all successors of \(y\notin S\):
\[
\log\!\left(\sum_{d\mid y}\mu(d)\right)
\le2r\log r+O(r).
\tag{63}
\]
Consequently, a source outside \(S\) emitting a value at least \(U^2\), as \(U\to\infty\), must satisfy
\[
\boxed{
\Omega(y)\ge(1-o(1))\frac{\log U}{\log\log U}.
}
\tag{64}
\]

### 8.3 Where ANS-029B loses uniformity

ANS-029B, lines 486–498, obtains a bound \(D\) from rank \(r-1\), then considers forbidden outputs through \(3D+2\). The sentence

> “Only finitely many occurrences of this fixed finite set exist under \(W_2\).”

is valid for that fixed \(r\). It supplies neither a quantitative bound on their last occurrence nor a common prime cutoff as \(r\) grows.

There is a second uncontrolled quantity: the maximum lifetime multiplicity among the finitely many exceptional sources selected at that rank.

The finite tables do not eliminate either dependence. To apply a table uniformly at rank \(r\), one still needs a cutoff excluding its rank-dependent finite set of possible outside-\(S\) outputs.

Theorems 5–6 repair the multiplicity-bound issue by using **exact avoidance of already closed values**, which holds at every time. They do not repair the separate assertion that every output of every sufficiently rough source belongs to \(S\).

## 9. Numerical enumeration and verification

The programs were written independently from the transition formula (45).

### 9.1 Exhaustive scalar coverage

For each \(k=3,4,5\), all
\[
h=0,\ldots,2^k-2
\]
were enumerated. This gives \(7+15+31=53\) cases.

Histories distinguish the proper-count level \(D\) at every target visit. Their counts should therefore not be identified with earlier counts of words that forget some event placements.

For the regular separation value \(h=2^{k-1}-1\):

| \(k\) | \(h\) | Reachable states | Terminal histories | Minimum length | Maximum length | Singleton \(AB\)? |
|---:|---:|---:|---:|---:|---:|:---:|
| 3 | 3 | 117 | 319 | 2 | 10 | No |
| 4 | 7 | 491 | 510,835 | 2 | 27 | No |
| 5 | 15 | 2,001 | 2,523,708,515,664 | 2 | 58 | No |

Across all 53 cases:

- the admissible \(AB\) cases agree exactly with (46);
- no language is empty;
- no language is the singleton \(AB\).

The reduction to \(D,h\) covers arbitrary proper-arrival orders under the closed-proper-divisor hypothesis. Some enumerated \(h\)-values need not be realizable by the actual asymptotic clocks; including them enlarges coverage.

### 9.2 Frozen-factor separation models

I also enumerated the model in which the first \(k-1\) factors are fixed, their divisor counts have stabilized, and the last prime is sufficiently large.

Writing \(d=2^{k-1}\), its parameters are
\[
b=2d,\qquad D_A=d-1,\qquad D_B=2(d-1).
\]

| Total rank \(k\) | Reachable states | Terminal histories | Possible minimum/maximum length | Singleton \(AB\)? |
|---:|---:|---:|:---:|:---:|
| 3 | 21 | 2 | 2 / 4 | No |
| 4 | 124 | 190 | 2 / 15 | No |
| 5 | 465 | 636,286 | 2 / 28 | No |

All 56 terminal-length sets were independently checked by an iterative reachability implementation.

### 9.3 Full proper-lattice replay of the alternatives

For each rank, abstract logarithmic prime sizes were chosen as a permutation of
\[
1,3,3^2,\ldots,3^{k-1}.
\]
For a divisor with logarithmic size \(w\), its \(A\)- and \(B\)-events were placed at \(w\) and \(2w\). These orders are strict and strongly separated.

Every proper node was assigned exactly its two compulsory visits. The target alternatives in (48) were inserted and every output checked for membership in \(S\).

This succeeded for all:

- \(6\) permutations at rank three;
- \(24\) permutations at rank four;
- \(120\) permutations at rank five.

This verifies compatibility with the proper-node histories in these separation orders. It does not supply actual \(E\)-predecessors.

### 9.4 Reproducibility and execution scope

Files (not included here):

- `enumerate_local.py` (not included here)
- `local_results.json` (not included here)
- `verify_analytics.py` (not included here)
- `analytics_checks.json` (not included here)

The analytic verification also checked 1,536 coefficient-recursion identities: \(1\le n\le512\), \(\kappa=1,2,3\).

The final verification completed at **2026-12-06 10:57:04 JST**, read from `TZ=Asia/Tokyo date`.

## 10. Line-specific assessment and remaining work

| Location in the request | Assessment |
|---|---|
| Lines 17–19: gap control on \([N^\delta,N]\) removes the additive term | **GAP.** Low outputs contribute \(O(N^\delta)\); repaired by (5). |
| Lines 21–24: outside-\(S\) counts are \(g^{\Omega(x)}O(1)\) | **GAP.** Chain multiplicities remain. Equations (14)–(16) give the correction. |
| Lines 24–25, 33–36: compute the chain series and compare with \(U,M,H,G\) | **COMPLETED.** Equations (17)–(29) give the series, abscissae, and comparisons. They do not yield a contradiction. |
| Lines 31–32: positive relative density gives a linear estimate | **CORRECT**, with the factor \(1/2\) converting relative to absolute density. Equation (7) improves the coefficient. |
| Lines 39–44: compulsory-output criterion characterizes closedness | **WRONG as a local-language characterization.** Theorem 4 gives explicit alternative histories. **UNRESOLVED** as a separate assertion about actual \(W_2\) trajectories. |
| Lines 44–46: obtain positive density, including small factors | **UNRESOLVED.** This singleton-language method certifies no higher squarefree ranks; fixed offsets are given by (52). |
| Lines 47–50: obtain a rank-uniform multiplicity bound | **PROVED.** Equations (54)–(57) give an explicit recursion and a uniform factorial-square envelope. A polynomial-in-\(\tau\) bound remains open. |
| Lines 51–52: enumerate \(k=3,4,5\), all separation orders | **COMPLETED for the closed-proper-divisor test**, using the exact scalar order reduction and separate full-lattice witness replays. Arbitrary exceptional proper-node histories were not exhaustively enumerated. |

The unresolved step is not merely the size of a finite local table. A successful closedness argument must exclude admissible \(E\)-deliveries using additional temporal or supplier information. A successful density-to-contradiction argument must use more than the resulting linear divisor recursion and the quoted scalar mass and harmonic inequalities.

On **2026-12-06 JST**, I searched the indexed queries `"A384336"`, `site:arxiv.org "A384336"`, `site:github.com/the-omega-institute/trureturing "A384336"`, and `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`. The indexed [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the recurrence conjecture; direct opening of those pages was unavailable. This was not an exhaustive audit of current submissions, and no priority claim is made.
