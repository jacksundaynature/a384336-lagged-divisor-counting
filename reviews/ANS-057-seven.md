> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). **Not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

PROVED: In the three-emitter \(F_7\) case, for every fixed \(K\), \(\displaystyle \liminf_{N\to\infty}\frac{\log(2+A_K(N))}{\log U_N}\le 2^{-1/3}\), where \(A_K(N)\) counts advance-prime first arrivals supplied by sources \(y\) with \(\Omega(y)\le K\).

## Executive summary

- **Recurrence of \(7\) remains unresolved.** The result above excludes persistent advance-prime domination by any fixed-rank supplier class, including any fixed finite collection containing \(6,8,9,10,12,15\).
- **PROVED:** More generally, if a class produces at least \(U^{\beta-o(1)}\) advance primes at every sufficiently large horizon, and their values are at most \(U^{\alpha+o(1)}\), then necessarily
  \[
  \beta\le 2^{-1/3}\alpha.
  \]
  Positive-density production therefore requires \(\alpha\ge 2^{1/3}\).
- **PROVED using the accepted ANS-055 crossing estimate:** A fresh-semiprime delivery at clock \(u\) has a supplier satisfying
  \[
  \Omega(y)\ge(1-o(1))\frac{\log u}{\log\log u}.
  \]
- **PROVED:** The exact supplier inequality gives only a logarithmic saving against supplier counter mass. The available bounds on \(H,H_G,M\) do not make it \(o(U)\).
- **Correction:** Cumulative advance-prime births and the current advance-prime backlog are different. The proposed identity with cumulative \(D'_N\) needs a subtraction for primes subsequently overtaken by an emitter frontier.
- **PROVED:** The stronger time bound available from harmonic mass is \(N\le U^{2\rho+o(1)}\), rather than merely \(U^{1+2\rho+o(1)}\). Neither extreme case is excluded by time exponents.
- **PROVED:** If \(6\) supplies a positive proportion of the advance-prime births at a horizon, then \(C_N(6)=\Theta(U_N\log U_N)\), and all but \(O(1/\log U_N)\) of its visits must come from predecessors other than large primes. The proposed prime-return loop cannot supply this traffic by itself.
- **NUMERICAL:** Independent generation through position \(1{,}000{,}001\) verified the unconditional statements listed below. A labelled local-history enumeration covered 48 parameter choices; four were nonempty, and their witnesses were independently checked.
- These computations concern the actual sequence and explicitly specified relaxations. They do not simulate an \(F_7\) world.

**Choice of line—three lines of justification.**

1. Supplier accounting is the first attack because it directly measures the missing terminal contribution.
2. Its exact bound exposes a counter-mass requirement stronger than the available estimates.
3. The successful replacement is chronological: advance-prime cohorts force successive increases of the \(4\)-clock, \(5\)-clock, and completed-prime count.

## 1. Definitions, assumptions, and scope

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}\quad(t\ge2),
\]
and
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),\qquad
P_N(x)=F_N(x)-C_N(x).
\]
Thus
\[
a(t+1)=F_t(a(t))-1.
\]
Write
\[
U=C_N(3),\quad V=C_N(4),\quad Z=C_N(5),\quad Y=C_N(6),
\]
when the horizon is clear, and
\[
H_N=\sum_x\frac{C_N(x)}x,\qquad M_N=\max_{t\le N}a(t).
\]

The contradiction hypothesis considered here is
\[
F_7,\qquad E=\{3,4,5\},
\tag{1}
\]
where \(E\) is the full emitter set. Recurrence of \(3,4,5,6\) and the frozen counts
\[
C_N(1)=3,\qquad C_N(2)=2\quad(N\ge5)
\]
are accepted inputs.

Under (1), choose \(P_0\) sufficiently large that every prime \(p\ge P_0\):

- has exactly one compulsory arrival from each of \(3,4,5\);
- has at most four visits altogether;
- consequently has at most one nonemitter arrival.

An **advance prime** is such a prime whose first arrival is from a nonemitter before every compulsory arrival. Its lifetime multiplicity is exactly four.

For a selected class \(\mathscr C\) of advance primes, define
\[
A_{\mathscr C}(N)
=
\#\{p\in\mathscr C:\text{the successor of its first visit is at most }N\},
\]
and
\[
X_{\mathscr C}(N)=\max\bigl(\{p:p\text{ counted by }A_{\mathscr C}(N)\}\cup\{1\}\bigr).
\]
In particular, \(A_K\) selects primes whose first-arrival supplier \(y\) satisfies \(\Omega(y)\le K\). Always
\[
A_{\mathscr C}(N)\le U_N.
\tag{2}
\]

All conditional asymptotic statements are for one fixed hypothetical world. Constants and thresholds may depend on that world and on fixed parameters.

The main fixed-rank theorem below does **not** require ANS-055’s analytic machinery. The growing-rank refinement and the stated global exponents use its accepted crossing and transfer results.

## 2. Uniform bounds for fixed-rank suppliers

### Proposition 1 — PROVED unconditionally

For every fixed integer \(K\ge1\), there is a constant \(c_K\) such that, for all sufficiently large \(U_N\),
\[
\sup_{\Omega(y)\le K}F_N(y)
\le c_K\,U_N\bigl(\log(U_N+2)\bigr)^K.
\tag{3}
\]

**Proof.** First establish the unconditional crossing inequality
\[
\pi(F_N(y)-1)\le P_N(y)+U_N+3,\qquad y\ge3,\ N\ge5.
\tag{4}
\]

The divisor events of \(y\) cross the counter levels
\[
0,1,\ldots,F_N(y)-1.
\]
Every crossed prime level is either an own output of \(y\), or a proper-divisor event. There are \(P_N(y)\) events of the second kind.

Own outputs of a fixed source are distinct. Every distinct odd prime output through source horizon \(N\) has its first visit by \(N+1\), followed by a \(3\) by \(N+2\). Their number is at most \(U_N+2\); allow one further prime for \(2\). This proves (4).

Elementary prime-counting inversion gives
\[
F_N(y)\ll
\bigl(P_N(y)+U_N+4\bigr)
\log\bigl(P_N(y)+U_N+5\bigr).
\tag{5}
\]

Proceed by induction on rank. At rank one, proper divisors contribute only the bounded count of \(1\), giving \(O(U\log U)\). If \(\Omega(y)=k\), there are at most \(2^k\) proper divisors, each of rank at most \(k-1\). The induction hypothesis bounds their total by
\[
O_k\!\left(U(\log U)^{k-1}\right).
\]
Applying (5) adds one logarithm. The values \(1,2\) are covered separately by their frozen counts. ∎

Consequently,
\[
X_K(N)\le U_N^{1+o(1)}
\tag{6}
\]
uniformly over all rank-\(\le K\) suppliers, even when their numerical values are unbounded.

This distinction matters: bounded rank is not the same as a finite set of sources.

## 3. Completed primes and three successive compulsory deliveries

### Proposition 2 — Completed-prime bound, PROVED

Under (1), let
\[
B_N=\#\{p\ge P_0:p\text{ prime and its last visit is at most }N-1\},
\]
after enlarging \(P_0\) if necessary. Then
\[
\binom{B_N}{2}
\le
U_N+V_N+Z_N+C_N(6)+C_N(8)+C_N(9)+C_N(10),
\tag{7}
\]
and therefore
\[
B_N=O\!\left(\sqrt{U_N}\log U_N\right).
\tag{8}
\]

**Proof.** Every fixed integer outside
\[
S=3\mathbb N\cup4\mathbb N\cup5\mathbb N
\]
has finite multiplicity. In particular, \(11\) occurs finitely often. Choose the prime cutoff beyond every value occurring before the last relevant exceptional occurrence.

Take distinct sufficiently large primes \(p,q\). Their lifetimes have lengths three or four. If the first visit to \(pq\) occurred after both lifetimes had finished, its first three outputs would be one of
\[
(9,10,11),\qquad(10,11,12),\qquad(11,12,13).
\]
All three visits must eventually occur, because there are three compulsory product deliveries. Each row contains the forbidden late output \(11\). Thus the first product visit precedes completion of both lifetimes.

At that first visit,
\[
C(p)+C(q)\le7,
\]
and its output is
\[
3+C(p)+C(q)\in\{3,4,5,6,8,9,10\}.
\]
The value \(7\) is excluded by the cutoff.

For every pair of primes counted by \(B_N\), this product successor is counted by \(N\). Distinct pairs give distinct product sources and distinct successor positions. This proves (7).

Equation (5) gives
\[
V_N,Z_N,C_N(6),C_N(9)=O(U_N\log U_N),
\]
and
\[
C_N(8),C_N(10)=O(U_N(\log U_N)^2).
\]
For the latter four sources, the proper-divisor counts are respectively
\[
5+U_N,\quad3+U_N,\quad5+V_N,\quad5+Z_N.
\]
Substitution into (7) proves (8). ∎

### Proposition 3 — Cohort delivery inequalities, PROVED

Let \(T\le N-2\), and consider any selected advance-prime cohort counted by \(A_{\mathscr C}(T)\). Then:

\[
X_{\mathscr C}(T)\le U_N
\quad\Longrightarrow\quad
V_N\ge A_{\mathscr C}(T),
\tag{9}
\]
\[
X_{\mathscr C}(T)\le\min(U_N,V_N)
\quad\Longrightarrow\quad
Z_N\ge A_{\mathscr C}(T),
\tag{10}
\]
\[
X_{\mathscr C}(T)\le\min(U_N,V_N,Z_N)
\quad\Longrightarrow\quad
B_N\ge A_{\mathscr C}(T).
\tag{11}
\]

**Proof.** At source horizon \(N-2\), the three emitter frontiers are
\[
C_{N-2}(3)+2,\qquad C_{N-2}(4)+4,\qquad C_{N-2}(5)+2.
\]
Each is at least its corresponding count at horizon \(N\).

Thus a prime below the indicated clock has received that emitter’s delivery by \(N-1\). An advance prime already has its distinct nonemitter visit. One, two, or three compulsory deliveries therefore give at least two, three, or four prime visits by \(N-1\).

Their corresponding successors are \(4,5,6\). Four visits constitute the entire lifetime under (1), establishing (11). Distinct primes give distinct successor positions. ∎

These inequalities use actual advance cohorts, not an unjustified identification of compulsory completion with lifetime completion.

## 4. The advance-prime growth obstruction

### Theorem 4 — PROVED

Suppose a class \(\mathscr C\) of advance primes satisfies, at every sufficiently large horizon,
\[
A_{\mathscr C}(N)\ge U_N^{\beta-o(1)},
\qquad
X_{\mathscr C}(N)\le U_N^{\alpha+o(1)},
\tag{12}
\]
where \(0<\beta\le1\) and \(\alpha\ge1\). Then
\[
\boxed{\beta\le 2^{-1/3}\alpha.}
\tag{13}
\]

Here (12) means that, for every \(\varepsilon>0\), the respective bounds with exponents \(\beta-\varepsilon\) and \(\alpha+\varepsilon\) hold at all sufficiently large horizons.

**Proof.** Suppose instead that
\[
\beta/\alpha>2^{-1/3}.
\]
Choose
\[
2^{-1/3}<r<\beta/\alpha.
\tag{14}
\]

Because \(U_N\) is unbounded and increases in unit steps, one can choose earlier horizons at any sufficiently large prescribed integer \(3\)-clock.

Apply (9) to a cohort born at a clock slightly smaller than \(U_N^{1/\alpha}\). The bounds (12), with a sufficiently small fixed exponent loss, imply
\[
V_N\ge U_N^{r-o(1)}.
\tag{15}
\]

Next choose a cohort whose maximum prime is below \(U_N^{r-o(1)}\). Equation (10) gives
\[
Z_N\ge U_N^{r^2-o(1)}.
\tag{16}
\]

Finally choose a cohort whose maximum prime is below \(U_N^{r^2-o(1)}\). Equation (11) gives
\[
B_N\ge U_N^{r^3-o(1)}.
\tag{17}
\]

For explicit exponent bookkeeping, choose a small \(\delta>0\) with
\[
r(\alpha+\delta)<\beta-\delta.
\]
The three earlier clocks may be chosen of respective sizes
\[
U_N^{r/(\beta-\delta)},\qquad
U_N^{r^2/(\beta-\delta)},\qquad
U_N^{r^3/(\beta-\delta)}.
\]
Their prime maxima lie strictly below the clocks required in (9), (10), and (11). Floors and fixed endpoint corrections are absorbed by the strict inequalities.

But \(r^3>1/2\), so (17) contradicts
\[
B_N=O(\sqrt{U_N}\log U_N).
\]
This proves (13). ∎

### Corollary 5 — Fixed-rank obstruction, PROVED

For every fixed \(K\),
\[
\boxed{
\liminf_{N\to\infty}
\frac{\log(2+A_K(N))}{\log U_N}
\le 2^{-1/3}.
}
\tag{18}
\]

**Proof.** Proposition 1 gives output exponent \(\alpha=1\). If the displayed lower limit exceeded \(2^{-1/3}\), one could choose a fixed \(\beta\) strictly between them. Then \(A_K(N)\ge U_N^\beta\) eventually, contradicting Theorem 4. ∎

Equivalently, for every \(\varepsilon>0\), there are arbitrarily large horizons with
\[
A_K(N)\le U_N^{\,2^{-1/3}+\varepsilon}.
\tag{19}
\]

**What this does and does not exclude.**

- It excludes \(A_K(N)\ge cU_N\) at every sufficiently large horizon.
- It also excludes uniform growth \(A_K(N)\ge U_N^\beta\) for any \(\beta>2^{-1/3}\).
- It does **not** establish \(A_K(N)=o(U_N)\).
- It does **not** exclude positive-density peaks along a subsequence.

The numerical value
\[
2^{-1/3}\approx0.793700525984
\]
is only an evaluation of the exact threshold; the proof uses the exact inequality \(r^3>1/2\).

## 5. Fresh-semiprime suppliers must have growing rank

Use the accepted uniform crossing estimate of ANS-055, lines 418–462:
\[
C_N(n)\le\kappa P_N(n)+\mathcal B_N,
\qquad
\mathcal B_N\le U_N^{1+o(1)},
\tag{20}
\]
with fixed \(\kappa>0\). The conversion from \(N^{o(1)}\) to \(U^{o(1)}\) is justified by its polynomial bootstrap.

Put \(q=1+\kappa\) and define
\[
W(1)=1,\qquad
W(n)=1+\kappa\sum_{\substack{d\mid n\\d<n}}W(d).
\]
Divisor induction gives \(C_N(n)\le\mathcal B_NW(n)\).

If \(k=\Omega(n)\), let \(m(n)\) be the number of ordered prime words with product \(n\). For each \(j\), the prime words of all rank-\(j\) divisors inject into prime words of \(n\), by appending a fixed ordering of the remaining factors. Hence
\[
\sum_{\substack{d\mid n\\\Omega(d)=j}}m(d)\le m(n).
\]
Induction consequently gives
\[
W(n)\le q^k m(n),
\]
and therefore
\[
F_N(n)
\le
\mathcal B_N(k+1)q^k k!.
\tag{21}
\]

### Proposition 6 — PROVED using (20)

Suppose a sufficiently late composite predecessor \(x\) of \(3\) is delivered by \(y\) at source position \(t\), and put \(u=U_t\). Then, for every \(\varepsilon>0\), eventually
\[
\boxed{
\Omega(y)\ge
(1-\varepsilon)\frac{\log u}{\log\log u}.
}
\tag{22}
\]

**Proof.** Since \(x\) outputs \(3\), it is at its first visit and has no previously visited proper divisor other than \(1\). Every prime factor of \(x\) exceeds \(u+2\). Thus
\[
x>(u+2)^2.
\tag{23}
\]
The supplier satisfies
\[
F_t(y)=x+1>u^2.
\]
Writing \(k=\Omega(y)\), equation (21) implies
\[
u^2
<
u^{1+o(1)}(k+1)q^k k!.
\tag{24}
\]
If
\[
k\le(1-\varepsilon)\frac{\log u}{\log\log u},
\]
then
\[
\log\bigl((k+1)q^k k!\bigr)
\le(1-\varepsilon+o(1))\log u,
\]
contradicting (24). ∎

Under ANS-055’s subcubic maximum bound, these late composite predecessors are semiprimes. The supplier-rank argument itself only needs their roughness, not their rank-two classification.

There is also a growing-rank version of Corollary 5. Fix
\[
0\le\gamma<2^{1/3}-1.
\]
Select advance births whose supplier at birth clock \(u\) satisfies
\[
\Omega(y)\le\gamma\frac{\log u}{\log\log u}.
\]
Equation (21) gives output exponent at most \(1+\gamma\). Thus this class cannot contribute \(cU_N\) advance births at every sufficiently large horizon, for any \(c>0\).

The exact threshold is
\[
2^{1/3}-1\approx0.259921049895.
\tag{25}
\]

## 6. Correct terminal accounting and the supplier inequality

### 6.1 Cumulative births are not the current backlog

At arrival horizon \(H\), define
\[
d_H=
\max\bigl(C_{H-1}(3)+2,\ C_{H-1}(4)+4,\ C_{H-1}(5)+2\bigr),
\]
and the current backlog
\[
\mathcal A_H
=
\#\{p\ge P_0:p>d_H,\ C_H(p)>0\}.
\]

Let \(I_N\) count cumulative advance-prime births whose first successor \(3\) occurs by \(N\). Let
\[
R_N=
\#\{p\text{ counted by }I_N:p\le d_{N-1}\}.
\]
Then exactly
\[
\mathcal A_{N-1}=I_N-R_N.
\tag{26}
\]

Consequently, the accepted terminal decomposition is
\[
\boxed{
U_N
=
\pi(d_{N-1})+I_N-R_N+S_{2,N}+O(1).
}
\tag{27}
\]

If \(D'_N\) denotes cumulative beyond-frontier first visits that output \(3\), then sufficiently late fresh semiprimes are also beyond all frontiers at birth, and
\[
D'_N=I_N+S_{2,N}+O(1).
\]
The corrected proposed identity is therefore
\[
\boxed{
U_N=\pi(d_{N-1})+D'_N-R_N+O(1).
}
\tag{28}
\]

The subtraction is essential. If infinitely many advance primes are born, then \(R_N\to\infty\), since the \(3\)-frontier eventually overtakes every fixed prime.

Also, the thin-set argument below applies to the terminal subset \(D'\), not to the unrestricted count \(D\) of all beyond-frontier first visits.

### 6.2 Exact supplier inequality — PROVED

Fix a clock cutoff \(L\). Define the static counting function
\[
b_L(X)=
\#\{p\le X:p\text{ prime},\ p>L+2\}
+
\#\{pq\le X:p\le q,\ p,q\text{ prime},\ p,q>L+2\}.
\tag{29}
\]

Let \(T_N(L)\) count sufficiently late terminal births by \(N\) whose supplier clock is at least \(L\). For each nonemitter \(y\), let \(c_y(N,L)\) count its source events in this window. Then
\[
\boxed{
T_N(L)
\le
\sum_{\substack{y\notin E\\c_y(N,L)>0}}
\min\!\left(
c_y(N,L),
b_L\!\left(\min(M_N,F_N(y)-1)\right)
\right).
}
\tag{30}
\]

**Proof.** Every selected target belongs to the static set counted by \(b_L\). A source has distinct outputs, each bounded by its final counter minus one. Selected targets also occur by \(N\), so are at most \(M_N\). Apply these two bounds separately to each supplier and sum. ∎

This is the relevant specialization of ANS-043A, Lemma 1, with the moving-clock condition handled by a static superset.

### 6.3 What thinness actually yields

Elementary prime estimates give, for large \(X\),
\[
\pi(X)\ll\frac X{\log X},
\qquad
\#\{pq\le X:p\le q\}
\ll\frac{X\log\log X}{\log X}.
\tag{31}
\]
For the second estimate, sum \(\pi(X/p)\) over \(p\le\sqrt X\), use \(\log(X/p)\ge\frac12\log X\), and use
\[
\sum_{p\le\sqrt X}\frac1p=O(\log\log X).
\]

Thus (30) gives
\[
T_N(L)
\ll
\frac{\log\log L}{\log L}
\sum_{\substack{y\notin E\\c_y(N,L)>0}}F_N(y).
\tag{32}
\]
For advance primes alone, the factor improves to \(O(1/\log L)\).

For any \(X\),
\[
\sum_{y\le X}F_N(y)
=
\sum_{d\le X}C_N(d)\left\lfloor\frac Xd\right\rfloor
\le XH_N.
\tag{33}
\]
If \(G\) is divisor-closed, similarly
\[
\sum_{\substack{y\le X\\y\in G}}F_N(y)\le XH_{G,N}.
\tag{34}
\]

Let
\[
K_N^*=\max_{\substack{y\le M_N\\C_N(y)>0}}F_N(y),
\qquad
b_G(M)=\#\{y\le M:y\notin G\}.
\]
A valid combined estimate is
\[
T_N(L)
\ll
\frac{\log\log L}{\log L}
\min\!\left\{
M_NH_N,\
M_NH_{G,N}+
\min\bigl(M_NH_N,b_G(M_N)K_N^*\bigr)
\right\}.
\tag{35}
\]

The available exponents
\[
M\le U^{1+\rho+o(1)},\quad
H\le U^{\rho+o(1)},\quad
H_G\le U^{1+o(1)}
\]
do not turn (35) into \(o(U)\). Even the retained part \(MH_G\) can be as large as \(U^{2+\rho+o(1)}\).

A sufficient additional input, with \(L=U^\theta\), \(0<\theta<1\), would be
\[
\sum_{\text{active terminal suppliers }y}F_N(y)
=
o\!\left(\frac{U\log U}{\log\log U}\right).
\tag{36}
\]
For primes alone, the corresponding sufficient condition is \(o(U\log U)\).

No such counter-mass estimate follows from the supplied harmonic bounds.

## 7. Time bounds: a stronger upper exponent, but no contradiction

### 7.1 A self-contained harmonic-square inequality — PROVED

Let \(N\ge3\), \(M=M_{N+1}\), and \(h_M=\sum_{n\le M}1/n\). Then
\[
\boxed{
N-2-\log2\le e\,h_MH_N^2.
}
\tag{37}
\]

**Proof.** For \(2\le t\le N-1\), put
\[
x=a(t),\qquad y=a(t+1),\qquad z=a(t+2).
\]
Then
\[
y\le F_N(x),\qquad z\le F_N(y).
\]
Successive pairs \((x,y)\) are distinct.

For fixed \(x\), layer-cake integration and (33) give
\[
\begin{aligned}
\sum_{y\le F_N(x)}
\left(1+\log\frac{F_N(y)}x\right)_+
&=
\int_0^\infty
\#\{y\le F_N(x):F_N(y)>xe^{v-1}\}\,dv\\
&\le
\int_0^\infty
\frac{e^{1-v}}xF_N(x)H_N\,dv\\
&=
eH_N\frac{F_N(x)}x.
\end{aligned}
\]
Summing over sources bounds
\[
\sum_{t=2}^{N-1}
\left(1+\log\frac{a(t+2)}{a(t)}\right)_+
\le
eH_N\sum_{x\le M}\frac{F_N(x)}x.
\]
Moreover,
\[
\sum_{x\le M}\frac{F_N(x)}x
=
\sum_{d\le M}\frac{C_N(d)}d
\sum_{k\le M/d}\frac1k
\le h_MH_N.
\]

Finally,
\[
\sum_{t=2}^{N-1}\log\frac{a(t+2)}{a(t)}
=
\log\frac{a(N)a(N+1)}{a(2)a(3)}
\ge-\log2.
\]
Since \(r_+\ge r\), this proves (37). ∎

Combining (37) with ANS-055’s \(H_N\le U_N^{\rho+o(1)}\) gives
\[
\boxed{N\le U_N^{2\rho+o(1)}.}
\tag{38}
\]
Here \(\zeta(\rho)=5/3\), and the numerical values inherited from ANS-055 are
\[
\rho\approx1.977375433178,\qquad
2\rho\approx3.954750866357.
\]
Thus
\[
U_N\ge N^{1/(2\rho)-o(1)}.
\tag{39}
\]

### 7.2 Occupancy requires a correction term

For a supplier event \(a(t)=y,\ a(t+1)=x\), the valid occupancy bound is
\[
2x\le t+\tau(y)^2.
\tag{40}
\]
It does not state \(t\ge2x\) exactly.

One elementary proof counts positions at which a divisor of \(y\) occurs. If their number is \(F_t(y)\), there are at least \(2F_t(y)-t-1\) adjacent divisor pairs. Each ordered pair of divisor values occurs at most once after the initial exceptional position, because a source has distinct outputs. There are at most \(\tau(y)^2\) pair types. Substitution of \(x=F_t(y)-1\) gives (40), with room in the endpoint constant.

Let
\[
T_N=\max_{n\le N}\tau(n)=N^{o(1)}.
\]
If \(S_{2,N}\) fresh-semiprime terminals have occurred, the largest of their distinct \(3\)-clocks is at least \(S_{2,N}-O(1)\). Equations (23) and (40) imply
\[
\boxed{
S_{2,N}\le
\sqrt{\frac{N+T_N^2}{2}}+O(1).
}
\tag{41}
\]

### 7.3 The two extreme cases

| Case | Necessary lower bound | Available upper bound | Result |
|---|---|---|---|
| \(S_{2,N}\ge cU_N\) | \(M_N\ge(c^2-o(1))U_N^2\), \(N\ge(2c^2-o(1))U_N^2\) | \(M_N\le U_N^{1+\rho+o(1)}\), \(N\le U_N^{2\rho+o(1)}\) | Compatible |
| Advance-prime dominated | \(U_N(1-o(1))\) distinct primes imply \(M_N,N=\Omega(U_N\log U_N)\) | Same upper bounds | Compatible |
| Advance-prime dominated by fixed-rank suppliers at every late horizon | Theorem 4 forces \(B_N\ge U_N^{1-o(1)}\) | \(B_N\le U_N^{1/2+o(1)}\) | Impossible |

In particular, the scalar exponent assignment
\[
H=U^{1+o(1)},\qquad
M,J,N=U^{2+o(1)}
\tag{42}
\]
remains compatible with a positive-density fresh-semiprime contribution. Constants can accommodate the factor \(2\) in occupancy.

For unrestricted advance suppliers, the displayed exponent inequalities also permit the formal assignment
\[
X_{\mathscr C}=U^{2+o(1)},\quad
A_{\mathscr C}=U^{1+o(1)},\quad
V=U^{1/2+o(1)},\quad
Z=U^{1/4+o(1)},\quad
B=U^{1/8+o(1)}.
\tag{43}
\]
This is a feasible exponent projection, not a constructed trajectory.

## 8. The exact \(6\)-stream and why the proposed loop is open

### 8.1 Exact output and skipped-level identities

At the \(j\)-th visit to \(6\), at position \(t_j\),
\[
o_j=4+j+U_{t_j}.
\tag{44}
\]
Hence
\[
o_{j+1}-o_j
=
1+U_{t_{j+1}}-U_{t_j}.
\tag{45}
\]

Every output is beyond the current \(3\)-frontier:
\[
o_j>U_{t_j}+2.
\]
Outputs are consecutive only while the \(3\)-clock is constant.

Let \(Q_6(N)\) count prime outputs of \(6\) through source horizon \(N\). Let
\[
K_6(N)=
\#\{6\le t\le N:
a(t)=3,\ 4+U_t+Y_t\text{ is prime}\}.
\]
Then, unconditionally for \(N\ge5\),
\[
\boxed{
Q_6(N)+K_6(N)
=
\pi(4+U_N+Y_N)-\pi(4).
}
\tag{46}
\]

**Proof.** At horizon \(5\), \(F_5(6)=5\). Thereafter only visits to \(3\) and \(6\) increase this counter. Its crossed levels
\[
5,\ldots,4+U_N+Y_N
\]
are partitioned into own outputs of \(6\) and levels crossed at \(3\)-events. Counting the prime levels proves (46). ∎

Thus the statement that \(6\) outputs *the primes* throughout its counter interval is false. It outputs a subset; the other prime levels can be skipped at \(3\)-events.

For example, in the actual sequence at source horizon \(32\),
\[
(U,V,Z,Y)=(4,4,4,3).
\]
The largest emitter frontier is \(8\), and the \(6\)-counter reaches output level \(11\). Nevertheless \(6\) has output only the prime \(7\); level \(11\) was crossed by a \(3\)-event. This is an unconditional counterexample to the interval inference, not an \(F_7\) counterexample.

### 8.2 The return traffic cannot sustain domination by itself

Let \(A_6(N)\) count advance births supplied by \(6\). Then
\[
A_6(N)\le Q_6(N)
\le\pi(4+U_N+Y_N).
\tag{47}
\]
If \(A_6(N)\ge cU_N\), prime inversion implies
\[
Y_N=\Omega_c(U_N\log U_N).
\]
Conversely, (4), applied to \(6\), gives
\[
Y_N=O(U_N\log U_N).
\]
Thus
\[
\boxed{A_6(N)\ge cU_N\Longrightarrow
Y_N=\Theta_c(U_N\log U_N).}
\tag{48}
\]

Let \(Q_4(N-1)\) count sufficiently large primes whose fourth visits have occurred by \(N-1\). Partition the occurrences of \(6\):
\[
Y_N=Q_4(N-1)+R_6(N),
\tag{49}
\]
where \(R_6\) contains all remaining predecessors, including the fixed initial exceptions.

There are at most \(U_N+O(1)\) distinct relevant primes, so
\[
Q_4(N-1)\le U_N+O(1).
\]
Under the hypothesis of (48),
\[
R_6(N)=Y_N-O(U_N),
\qquad
\frac{R_6(N)}{Y_N}=1-O_c(1/\log U_N).
\tag{50}
\]

Therefore a \(6\)-dominated advance-prime mechanism needs overwhelmingly many \(6\)-visits supplied from outside the proposed prime-return loop.

Moreover, Corollary 5 excludes \(A_6(N)\ge cU_N\) at every sufficiently large horizon, even if that external traffic is supplied.

### 8.3 Arrival order and delayed completion

For an advance prime supplied by \(6\), its four arrival labels have the form
\[
6,\ \sigma(3,4,5),
\]
where \(\sigma\) is one of six permutations. In every case its four outputs are
\[
3,4,5,6.
\]
This is a lifetime statement. Its contribution to \(6\) need not exist at the horizon of its birth.

More generally, if \(X_N\) counts nonemitter prime arrivals and \(D_N^{\rm pending}\) those still awaiting compulsory completion, then
\[
X_N=Q_4(N)+D_N^{\rm pending}.
\tag{51}
\]
Dropping the pending term is invalid.

### 8.4 Other small-source clocks

At a source’s \(j\)-th visit, the exact outputs are:

| Source | Output |
|---|---|
| \(6\) | \(4+j+U_t\) |
| \(9\) | \(2+j+U_t\) |
| \(8\) | \(4+j+V_t\) |
| \(10\) | \(4+j+Z_t\) |
| \(12\) | \(4+j+U_t+V_t+C_t(6)\) |
| \(15\) | \(2+j+U_t+Z_t\) |
| \(25\) | \(2+j+Z_t\) |

For \(10\), the constant \(4\) already incorporates the two occurrences of \(2\); adding \(C(2)\) again would double-count it. The \(12\)-stream depends on the nonemitter count \(C(6)\).

These formulas do not give an autonomous finite-dimensional system. For a fixed target \(v\),
\[
C_{t+1}(v)-C_t(v)
=
\mathbf1_{\{F_t(a(t))=v+1\}},
\tag{52}
\]
and \(a(t)\) can be outside any chosen finite supplier set. Prime completion also requires information about individual prime cohorts.

An externally driven two-clock relaxation is easy to construct: supply every \(6\)-visit externally and increase \(U\) once after each prime output of \(6\). The resulting skipped level is the composite \(p+1\), so all sufficiently large prime levels in that relaxation are emitted. Elementary prime estimates give
\[
U=\Theta(Y/\log Y).
\tag{53}
\]
This shows why a single-source density calculation permits \(Y=\Theta(U\log U)\). It does not supply the external \(6\)-visits, nor satisfy the global completed-prime obstruction.

## 9. Local histories and the failed fast-clock extension

The precise failed line in the \(6\)-proof is ANS-049, line 283:

> “At the first visit, counts \(0,1\) output forbidden \(6,7\).”

Under \(F_7\), output \(6\) is allowed. The exclusion of count \(0\), and the subsequent forced early \(2q\)-visit, therefore fail.

I also enumerated histories specifically containing an advance prime.

### Enumerated model — NUMERICAL

Fix a completed prime \(p\), with \(\mu(p)\in\{3,4\}\), and choose \(q>p\). Impose:

- an advance visit to \(q\) first, followed by exactly three compulsory visits;
- three labelled compulsory chains, each respecting
  \[
  q<2q<pq<q^2;
  \]
- \(e_{2q}\in\{0,1\}\), \(e_{pq}\in\{0,1,2,3,4,5\}\), and \(e_{q^2}\in\{0,1\}\) additional visits;
- all displayed outputs in \(3\mathbb N\cup4\mathbb N\cup5\mathbb N\).

This gives 48 parameter choices. The only nonempty rows were:

| \(\mu(p)\) | \(e_{2q}\) | \(e_{pq}\) | \(e_{q^2}\) | Labelled histories |
|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 0 | 3,720 |
| 3 | 1 | 0 | 1 | 57,180 |
| 4 | 1 | 3 | 0 | 720 |
| 4 | 1 | 3 | 1 | 20,880 |

All other rows in this specified range were empty. These counts are not an enumeration of every possible local history.

### Explicit surviving advance-prime history — PROVED about the local model

For \(\mu(p)=4\), one surviving row has:

| Source | Counts of \(q\) at its visits | Outputs |
|---|---|---|
| \(q\) | — | \(3,4,5,6\) |
| \(2q\) | \(1,2,3,4\) | \(6,8,10,12\) |
| \(pq\) | \(1,1,1,2,4,4\) | \(8,9,10,12,15,16\) |
| \(q^2\) | \(2,4,4\) | \(5,8,9\) |

A compatible order, with \(*\) denoting an additional arrival, is
\[
\begin{aligned}
&q_*,(2q)_*,(pq)_*,(pq)_*,(pq)_*,\\
&q_A,(2q)_A,(pq)_A,(q^2)_A,\\
&q_B,(2q)_B,q_C,(pq)_B,(q^2)_B,(2q)_C,(pq)_C,(q^2)_C.
\end{aligned}
\]
Each labelled stream respects the required value order. Every displayed output is allowed.

In particular, the first \(2q\) follows the advance visit to \(q\) and outputs \(6\), not \(5\). Thus adding advance-prime structure does not repair the old fast-\(5\) argument.

## 10. Numerical verification and reproducibility

Programs and scratch results were written only in the requested working folder:

- `verify.py`, `verification.json`;
- `small_exact.py`, `small_exact.json`;
- `local_clocks.py`, `local_clocks.json`;
- `check_results.py`.

The main generator computes divisors independently from a smallest-prime-factor sieve. Its first 2,001 terms were compared with a second implementation using the literal recurrence.

### Actual sequence — NUMERICAL

| Position \(N\) | \(U_N\) | \(V_N\) | \(Z_N\) | \(C_N(6)\) | \(M_N\) |
|---:|---:|---:|---:|---:|---:|
| 1,001 | 33 | 27 | 26 | 25 | 247 |
| 10,001 | 147 | 123 | 111 | 111 | 1,494 |
| 100,001 | 669 | 548 | 498 | 484 | 9,715 |
| 1,000,001 | 3,455 | 2,805 | 2,546 | 2,419 | 63,231 |

Completed checks:

| Statement | Checked range/count |
|---|---|
| Occupancy \(2a(t+1)\le t+\tau(a(t))^2\) | 999,999 source positions |
| Strict increase of a fixed source’s outputs | 967,852 repeated-source comparisons |
| Small-source formulas in §8.4, including emitter formulas | 21,393 source events |
| Freshness of predecessors of \(3\) | 3,455 events |
| Every \(6\)-output exceeds the current \(3\)-frontier | 2,419 events |
| Unconditional prime crossing | Sources \(3\le y\le500\), at four horizons: 1,992 checks |
| Ordered-clock inequalities | 12 checks |
| Supplier inequality for the static prime/semiprime set | Four horizons |
| Harmonic-square bound with constant \(4\) and \(1+\log M\) | Four horizons |
| Exact partition (46) | Every horizon \(5\le N\le2000\): 1,996 checks |

There were **no composite predecessors of \(3\)** in this computed range. Thus the fresh-semiprime conclusions were not exercised by actual-sequence examples.

Through source position \(1{,}000{,}000\), \(6\) emitted 321 primes, but only two were first visits. These data do not support treating most actual prime outputs of \(6\) as advance births; the conditional free-slot argument is essential.

The clock-only relaxation of §8.4 gave:

| Externally supplied \(6\)-visits | \(U\) | Prime outputs |
|---:|---:|---:|
| 1,000 | 281 | 181 |
| 10,000 | 1,454 | 1,354 |
| 100,000 | 10,570 | 10,470 |

Again, this is a relaxation, not the original sequence.


## 11. Line-specific assessment

| Location and claim | Verdict | Explanation |
|---|---|---|
| the request: terminal objects are large first arrivals | **CORRECT eventually** | Freshness gives (23); the ordered-clock bound makes late fresh semiprimes exceed every frontier. |
| the request: \(U=\pi(d)+D'+O(1)\) for cumulative beyond-frontier births | **GAP, repaired** | Subtract the caught-up count \(R_N\), as in (28). |
| the request: supplier inequality and thinness | **CORRECT for the terminal subset** | Equation (30) is exact. Thinness does not apply to unrestricted \(D\). |
| the request: combine the harmonic bounds to obtain \(o(U)\) | **GAP** | Equation (35) remains much larger than \(U\). A sufficient missing input is (36). |
| the request: time \(\ge2x\) from occupancy | **GAP in the stated exact deduction** | Occupancy includes \(\tau(y)^2\); the asymptotic repair is (41). |
| the request: compare time exponents | **CORRECT approach, no contradiction** | The stronger upper exponent is \(2\rho\), but both unrestricted extreme cases survive. |
| the request: an advance prime later supplies a \(6\) | **CORRECT** | It has exactly four lifetime visits; this is not a same-horizon charge. |
| the request: large counters and low-rank suppliers | **GAP if “above \(U\)” is meant to exclude low rank** | Low-rank counters may exceed \(U\) by logarithmic factors. Equations (3), (21), and (22) give valid thresholds. |
| the request: every \(6\)-output exceeds the \(3\)-frontier; a prime beyond all frontiers is advance | **CORRECT under the stated free-slot hypothesis** | Follows from (44) and the one-extra-arrival cap. |
| the request: \(6\) outputs the primes throughout the stated interval | **WRONG as an inference from the output formula** | Prime levels can be skipped by \(3\)-events; see (46) and the horizon-32 example. |
| the request: a closed prime-return loop | **GAP** | The missing external traffic is quantified by (50). |
| the request: a finite-dimensional clock system | **GAP as an autonomous description** | The clocks need external source traffic and prime-cohort state. Persistent fixed-rank advance domination is nevertheless excluded by Theorem 4. |
| ANS-043A, lines 86–111: exact arrival accounting | **CORRECT** | Re-derived in the restricted form (30). |
| ANS-051, lines 235–300: completed-prime bound | **CORRECT** | Independently re-derived in Proposition 2. |
| ANS-055, lines 815–865: backlog accounting and pending arrivals | **CORRECT** | These distinctions are necessary in the present argument. |
| ANS-049, line 283, extended from \(F_6\) to \(F_7\) | **WRONG extension** | The forbidden output \(6\) becomes allowed; §9 gives surviving histories. |

## 12. Search record and remaining obstruction

Prior-work searches were performed on **2026-12-06**, between the observed timestamps **15:49:33 JST** and **15:55:10 JST**, read using `TZ=Asia/Tokyo date`.

The searches included:

- the [OEIS A384336 entry](https://oeis.org/A384336), which states the general recurrence conjecture;
- exact-name and lagged-divisor searches directed at arXiv, which returned no relevant additional result;
- GitHub searches for `A384336`, including pull-request searches in `the-omega-institute/trureturing`, which returned no matching PR there;
- Left to Solve pull-request searches, which found the [initial statement](https://github.com/lefttosolve2/open-math-agents/pull/62077), the [reduction](https://github.com/lefttosolve2/open-math-agents/pull/154358), and the [H1 submission](https://github.com/lefttosolve2/open-math-agents/pull/195846).


The remaining mathematical obstruction is now more specific:

1. **Fresh-semiprime domination:** its suppliers must have growing rank, but the available counter-mass bounds still permit \(S_{2,N}\asymp U_N\).
2. **Advance-prime domination:** fixed-rank suppliers cannot dominate uniformly in time. High-rank suppliers, or sufficiently intermittent production, remain possible under the established inequalities.
3. **The terminal identity:** even a bound on advance births must be combined correctly with the current backlog, the caught-up term, and \(\pi(d_{N-1})\).
4. **The fourth-emitter case:** it remains a separate unresolved branch and is not settled by the three-emitter argument above.

**No contradiction to the full \(F_7\) hypothesis is proved here. The proved advance is the supplier-growth obstruction (13)–(19), together with the fresh-supplier rank bound (22), exact terminal accounting, and the corrected time and loop analysis.**