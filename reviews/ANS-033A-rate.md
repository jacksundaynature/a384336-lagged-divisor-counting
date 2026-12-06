> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2 (Proposition 1, Theorem 2: the cubic clock bound) was checked by Claude (`ANS-034-claude-referee-of-ANS-033A-sec2.md`, `ANS-036-claude-referee-of-the-W2-inputs.md`): correct, given inputs whose status is listed there. **§3–§10 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# Executive summary

- **Main target unresolved:** I have not excluded \(W_2\), so I have not proved that \(5\) occurs infinitely often.
- **PROVED under \(W_2\):** almost every tick terminates through a fresh integer with exactly **three** prime factors, counted with multiplicity.
- **PROVED under \(W_2\):** the previous square-root clock bound improves to
  \[
  \boxed{U_N\le (N/2)^{1/3}+O\!\left(N^{1/3}/\log N\right).}
  \]
  Equivalently, \(\sum_{u\le H}\ell_u\ge(2-o(1))H^3\).
- **PROVED under \(W_2\):** writing \(y=\prod p_i^{a_i}\) and \(r=\Omega(y)\), the outside-\(S\) lifetime bound improves to
  \[
  \boxed{\mu(y)\le C^{r+1}\frac{(r!)^2}{\prod_i a_i!}\qquad(y\notin S).}
  \]
- **PROVED under \(W_2\):** for every fixed \(A>0\), uniformly for \(r\le A\log U/\log\log U\),
  \[
  C_t(y)\le U\left(D_A\frac{\log U}{\log\log U}\right)^r
                 \frac{r!}{\prod_i a_i!}.
  \]
- **PROVED under \(W_2\):** suppliers at the predominant cubic terminal events satisfy
  \[
  \Omega(y)\ge(1-o(1))\frac{\log u}{\log\log u}.
  \]
  Outside \(S\), the coefficient improves to \(3/2\); for prime-power suppliers the respective coefficients are \(2\) and \(3\).
- **PROVED under \(W_2\):** the terminal events in \(H\le u<2H\) can be assigned to at most \(H^{2\rho-3+o(1)}\) proper divisors with counters \(H^{3-o(1)}\), where \(\zeta(\rho)=2\). Consequently, some such divisor supports at least \(H^{4-2\rho-o(1)}\) events.
- **PROVED about relaxations:** accumulated divisor counts can be shared across many terminal demands. The pointwise bounds and scalar occupancy inequalities do not make these demands disjoint expenditures.
- **PROVED for a local history:** a fresh squarefree triple with closed proper divisors admits the successor word \(3_E,6_E,9_E,15_A,18_E,20_B\). Thus an early \(4\)-output cannot simply be charged to every triple.
- **NUMERICAL:** an independently generated \(1{,}000{,}001\)-term prefix passed the recurrence, fresh-source, occupancy, and finite-avoidance checks described below.
- **Exact remaining gap:** no estimate controls the chronological reuse of the large proper-divisor counters strongly enough to contradict the required cubic terminal events. The surviving clock window is
  \[
  N^{1/(2\rho)-o(1)}\le U_N\le (N/2)^{1/3}(1+o(1)),
  \qquad \frac1{2\rho}\approx0.2892435<\frac13.
  \]

## 1. Chosen line and conventions

**Choice — heuristic, in three lines.**

1. I chose (d): trace the divisor-counter mass behind the terminal fresh composite.
2. Its mandatory large output gives a concrete quantity to charge, and the semiprime classification strengthens that quantity from quadratic to cubic.
3. When disjoint charging failed, I switched to (b), retaining the improved bounds and counting how concentrated the supplying counters must be.

All asymptotic sequence assertions below assume \(W_2\), unless explicitly labelled unconditional or numerical. Results about relaxations are not assertions that a \(W_2\) sequence exists.

Write
\[
C_t(n)=\#\{j\le t:a(j)=n\},\qquad
F_t(n)=\sum_{d\mid n}C_t(d),
\]
\[
U_t=C_t(3),\qquad V_t=C_t(4),\qquad
S=3\mathbb N_{>0}\cup4\mathbb N_{>0}.
\]
The recurrence is
\[
a(t+1)=F_t(a(t))-1.                                      \tag{1}
\]
After the initial segment, \(C_t(1)=3\) and \(C_t(2)=2\).

Let
\[
M_N=\max_{j\le N+1}a(j),\qquad
\mathscr H_N=\sum_n\frac{C_N(n)}n,\qquad
T_N=\max_{2\le t\le N}\tau(a(t)).
\]
Here \(\tau(n)\) denotes the divisor function; tick boundaries are denoted \(\tau_u\), as in the previous answers.

The inherited inputs used are:

| Input | Reference |
|---|---|
| Sufficiently large primes are closed; fixed values outside \(S\) have finite multiplicity | ANS-027A, lines 72–84 |
| \(V_t\sim\sqrt{U_t}\) | ANS-010, Section 2 |
| Only \(O(X^{1/4})\) rough semiprimes at most \(X\) are nonclosed, including squares | ANS-029A, lines 364–395 |
| A certified closed set \(\mathcal Q\) has \(Q(z)\sim z\log\log z/\log z\) | ANS-029A, lines 473–500 |
| \(\mathscr H_N\le U_N^{\rho+o(1)}\), \(M_N\le U_N^{2\rho+o(1)}\), and \(N\le U_N^{2\rho+o(1)}\) | ANS-025A, lines 74–93 |
| \(2a(t+1)\le t+\tau(a(t))^2\) | ANS-025A, lines 284–326 |

Here \(\rho\) is the unique real number greater than one satisfying \(\zeta(\rho)=2\). Since
\[
\zeta(3/2)>2>\zeta(2),
\]
we have
\[
3<2\rho<4.                                               \tag{2}
\]

The proofs below establish the new deductions from these inherited inputs; they do not replace the proofs of those inputs.

## 2. Almost every terminal fresh composite has rank three

### Proposition 1 — PROVED under \(W_2\)

Let \(K_3(N)\) count positions \(t\) such that
\[
t+2\le N,\qquad
a(t)=y,\quad a(t+1)=x,\quad a(t+2)=3,
\]
where \(x\) is fresh and \(\Omega(x)=3\). Then
\[
K_3(N)=U_N-\pi(U_N+2)+O(M_N^{1/4}+1)
      =(1-o(1))U_N.                                     \tag{3}
\]

Moreover, every sufficiently late event counted by \(K_3\), with \(u=U_t\), satisfies
\[
P^-(x)>u+2,\qquad x>(u+2)^3.                             \tag{4}
\]

**Proof.** An eventual successor \(3\) must come from an odd source \(x\). At its visit,
\[
3=2+C_{t+1}(x)
     +\sum_{\substack{d\mid x\\1<d<x}}C_{t+1}(d).
\]
The own count is at least one, so
\[
C_{t+1}(x)=1,\qquad
C_t(d)=0\quad(d\mid x,\ d>1).                             \tag{5}
\]
Thus \(x\) is fresh and every nontrivial proper divisor is unseen.

At a composite terminal event, its supplier \(y\) is not \(3\) or \(4\), eventually. The A-stream has therefore completed its deliveries through \(u+2\). Consequently,
\[
P^-(x)>u+2,\qquad x>(u+2)^{\Omega(x)}.                    \tag{6}
\]
The inherited bound
\[
x\le M_t\le u^{2\rho+o(1)}
\]
and \(2\rho<4\) exclude \(\Omega(x)\ge4\) for all sufficiently late events.

For sufficiently large primes, the first visit is the A-arrival and supplies exactly one \(3\). These account for
\[
\pi(U_N+2)+O(1)
\]
of the occurrences of \(3\) through \(N\).

A rank-two fresh composite receives an E-arrival before either compulsory arrival and hence is nonclosed. Its prime factors exceed the fixed roughness cutoff eventually. Distinct such events have distinct targets, so their number is
\[
O(M_N^{1/4}).
\]
All remaining sufficiently late occurrences of \(3\) have rank-three fresh predecessors. This proves the first equality in (3).

Finally,
\[
M_N^{1/4}\le U_N^{\rho/2+o(1)}=o(U_N),
\]
because \(\rho<2\), and \(\pi(U_N+2)=o(U_N)\). Equation (4) follows from (6). ∎

This sharpens ANS-031B, lines 799–840: the terminal composite is not merely quadratic in the clock on almost every tick. It is cubic.

### Theorem 2 — PROVED under \(W_2\): the cubic clock bound

As \(N\to\infty\),
\[
\boxed{
M_N\ge U_N^3\left(1-O\!\left(\frac1{\log U_N}\right)\right)
}                                                        \tag{7}
\]
and
\[
\boxed{
U_N\le (N/2)^{1/3}
       +O\!\left(\frac{N^{1/3}}{\log N}\right).
}                                                        \tag{8}
\]

**Proof.** Choose the last rank-three terminal event completed by \(N\), and write \(u=U_t\) at its supplier position. Every subsequent occurrence of \(3\) belongs to the prime or rank-two exceptions counted above. Hence
\[
u\ge U_N-\pi(U_N+2)-O(M_N^{1/4}+1)
  =U_N-O(U_N/\log U_N).                                  \tag{9}
\]
Here \(M_N^{1/4}=U_N^{\rho/2+o(1)}=o(U_N/\log U_N)\).

Its target satisfies \(x>(u+2)^3\), proving (7). The unconditional occupancy inequality gives
\[
2(u+2)^3<2x\le t+\tau(y)^2\le N+T_N^2.                  \tag{10}
\]
The elementary divisor bound gives \(T_N=N^{o(1)}\). Since
\(N\le U_N^{2\rho+o(1)}\), its contribution is \(U_N^{o(1)}\).
Thus
\[
N\ge2U_N^3\left(1-O(1/\log U_N)\right).
\]
Inverting this inequality proves (8). ∎

**PROVED consequence.** At tick boundaries,
\[
\boxed{
\sum_{u=1}^{H}\ell_u
=\tau_{H+1}-\tau_1
\ge(2-o(1))H^3.
}                                                        \tag{11}
\]
This is a cumulative statement. It does not imply a lower bound of order \(u^2\) for every individual tick.

The upper bound sought in candidate (a) can consequently be weakened: an upper bound \(o(H^3)\) for the cumulative tick lengths would already contradict \(W_2\).

## 3. Divisor bounds that retain prime multiplicities

For
\[
n=\prod_{i=1}^k p_i^{a_i},\qquad r=\sum_i a_i,
\]
define
\[
m(n)=\frac{r!}{\prod_i a_i!},\qquad m(1)=1.              \tag{12}
\]
This factor equals \(r!\) for squarefree \(n\), and one for a prime power.

### Lemma 3 — PROVED unconditionally

For \(\lambda>1\),
\[
\sum_{\substack{d\mid n\\d<n}}
 \frac{\lambda^{\Omega(d)}m(d)}
      {\lambda^r m(n)}
\le\frac1{\lambda-1}.                                    \tag{13}
\]

For \(C>1\) and \(r\ge1\),
\[
\sum_{\substack{d\mid n\\d<n}}
\frac{C^{\Omega(d)+1}\Omega(d)!\,m(d)}
     {C^{r+1}r!\,m(n)}
\le\frac1{r(C-1)}.                                      \tag{14}
\]

**Proof.** Write a divisor as \(d=\prod p_i^{a_i-b_i}\), and put \(j=\sum b_i\). With falling factorial notation,
\[
T_j=\sum_{\substack{0\le b_i\le a_i\\\sum b_i=j}}
          \prod_i(a_i)_{b_i}
\le(r)_j.                                                \tag{15}
\]
Indeed,
\[
(r)_j=
\sum_{\sum b_i=j}\frac{j!}{\prod b_i!}\prod_i(a_i)_{b_i},
\]
and every multinomial coefficient is at least one.

The left side of (13) is
\[
\sum_{j=1}^r\lambda^{-j}\frac{T_j}{(r)_j}
\le\sum_{j\ge1}\lambda^{-j}.
\]
The left side of (14) is
\[
\sum_{j=1}^r C^{-j}\frac{T_j}{(r)_j^2}
\le\sum_{j=1}^r\frac{C^{-j}}{(r)_j}
\le\frac1r\sum_{j\ge1}C^{-j}.
\]
These are the claimed bounds. ∎

### Theorem 4 — PROVED under \(W_2\): a clock-uniform envelope

Put
\[
L(u)=\frac{\log u}{\log\log u}
\]
for sufficiently large \(u\).

For every fixed \(A>0\), there exist constants \(D_A,u_A\) such that, whenever \(U_t=u\ge u_A\),
\[
\boxed{
C_t(n)\le u\,[D_A L(u)]^r\,m(n)
\quad\text{for all }n\text{ with }r=\Omega(n)\le A L(u).
}                                                        \tag{16}
\]
After increasing \(D_A\) if necessary,
\[
\boxed{
F_t(n)\le2u\,[D_A L(u)]^r\,m(n)
}
                                                               \tag{17}
\]
in the same range.

**Proof.** Let
\[
\mathcal I(s)=\max\{z\ge0:Q(z)\le s\}.
\]
The inherited closed-set estimate gives a fixed \(K\) such that
\[
\mathcal I(s)\le
K(s+1)\frac{\log(s+e^e)}{\log\log(s+e^e)}.                 \tag{18}
\]

For a nonemitter \(n\ge5\), write
\[
P_t(n)=\sum_{\substack{d\mid n\\d<n}}C_t(d).
\]
Its own outputs are distinct and avoid \(\mathcal Q\). Counting the skipped closed values gives
\[
Q(C_t(n))\le P_t(n)-1,
\qquad C_t(n)\le\mathcal I(P_t(n)-1).                    \tag{19}
\]

Fix \(A\), and set \(\lambda=1+D L(u)\). Define
\[
G(n)=u\lambda^{\Omega(n)}m(n).
\]
For \(r\le A L(u)\),
\[
G(n)\le u\lambda^r r!\le u^{\,1+2A+o(1)}
                          \le u^{\,2A+2}               \tag{20}
\]
for sufficiently large \(u\).

Induct on \(n\). The values \(1,2,3,4\) satisfy \(C_t(n)\le G(n)\), since \(V_t\le u\) eventually. At every other \(n\), the induction hypothesis and (13) give
\[
P_t(n)\le\frac{G(n)}{\lambda-1}.
\]
Uniformly for \(3\le P\le u^{2A+2}\), (18) implies
\[
\mathcal I(P-1)\le K_A L(u)P
\]
for a fixed \(K_A\). Choose \(D\ge K_A\). Then
\[
C_t(n)\le K_A L(u)P_t(n)
        \le\frac{K_A}{D}G(n)\le G(n).
\]
This proves the counter bound. Summing proper-divisor contributions gives
\[
F_t(n)\le G(n)\left(1+\frac1{\lambda-1}\right)\le2G(n).
\]
Absorb the harmless distinction between \(\lambda\) and \(D_A L(u)\) into \(D_A\). ∎

The factor \(m(n)\) matters when rank grows. The fixed-rank shorthand \(C_t(n)=O_r(U_tL(U_t)^{r-1})\) does not justify dropping rank-dependent factors.

### Theorem 5 — PROVED under \(W_2\): refined lifetime bound

There is one constant \(C\ge3\), independent of \(n\) and \(r\), such that
\[
\boxed{
\mu(n)\le
C^{r+1}r!\,m(n)
=
C^{r+1}\frac{(r!)^2}{\prod_i a_i!}
\qquad(n\notin S).
}                                                        \tag{21}
\]

**Proof.** The complement of \(S\) is divisor-closed. Put
\[
B(n)=C^{r+1}r!\,m(n).
\]
Choose \(C\) large enough for the initial values \(1,2\). Suppose the bound holds at all proper divisors of \(n\). By (14),
\[
P_N(n)\le\sum_{\substack{d\mid n\\d<n}}B(d)
 \le\frac{B(n)}{r(C-1)}
 \le\frac{2B(n)}{Cr}=:D_n.                               \tag{22}
\]
This bound is independent of \(N\).

Because
\[
C^{r+1}r!\le B(n)\le C^{r+1}(r!)^2,
\]
there is an absolute constant implicit in
\[
\frac{\log(D_n+e^e)}{\log\log(D_n+e^e)}
\le c_Cr,\qquad c_C=O(1+\log C).                         \tag{23}
\]
For large \(r\), this follows by using the factorial lower bound in the denominator and the factorial-square upper bound in the numerator; the finitely many small \(r\) satisfy the same bound after enlarging the constant.

Equations (18), (19), and (22) give
\[
C_N(n)\le Kc_Cr(D_n+1)
 \le Kc_C\left(\frac2C+\frac1{C^2}\right)B(n).            \tag{24}
\]
Here \(r/B(n)\le C^{-2}\). Since \(c_C/C\to0\), choose \(C\) so that the last coefficient is at most one. This completes the induction, uniformly in \(N\), and hence proves the lifetime bound. ∎

For a prime power, (21) becomes
\[
\mu(p^r)\le C^{r+1}r!,
\]
rather than \(C^{r+1}(r!)^2\).

### Corollary 6 — PROVED under \(W_2\): complexity of cubic suppliers

At the rank-three terminal events of Proposition 1,
\[
F_t(y)=x+1>(u+2)^3.
\]
The following lower bounds hold as \(u\to\infty\) along such events:

| Supplier class | Necessary rank |
|---|---:|
| Arbitrary \(y\) | \(\displaystyle \Omega(y)\ge(1-o(1))L(u)\) |
| \(y\) a prime power | \(\displaystyle \Omega(y)\ge(2-o(1))L(u)\) |
| \(y\notin S\) | \(\displaystyle \Omega(y)\ge(\tfrac32-o(1))L(u)\) |
| \(y\notin S\), a prime power | \(\displaystyle \Omega(y)\ge(3-o(1))L(u)\) |

**Proof.** For the first two rows, apply (17), choosing fixed \(A\) larger than the proposed rank threshold. Since \(m(y)\le r!\),
\[
\log F_t(y)\le
\log u+r\log L(u)+\log(r!)+O_A(r).
\]
A rank \(r\le(1-\varepsilon)L(u)\) makes the right side less than \(3\log u\), eventually. For a prime power, \(m(y)=1\), and the corresponding excluded range is \(r\le(2-\varepsilon)L(u)\).

For the last two rows, (21) and (14) bound the full lifetime divisor sum. Its logarithm is at most
\[
2r\log r+O(r)
\]
in general, and
\[
r\log r+O(r)
\]
for prime powers. Compare with \(3\log u\). These arguments hold for every fixed \(\varepsilon>0\), giving the displayed quantifiers. ∎

## 4. The proper heavy divisor and the failure of disjoint charging

### Proposition 7 — PROVED: exact proper-divisor demand

At any visit to a nonemitter \(y\ge5\) with successor \(x\),
\[
\boxed{P_t(y)\ge Q(x)+1.}                                \tag{25}
\]
Consequently, some proper divisor \(d\mid y\) satisfies
\[
\boxed{
C_t(d)\ge\frac{Q(x)+1}{\tau(y)-1}.
}                                                        \tag{26}
\]

**Proof.** Let \(j=C_t(y)\). The \(j\) outputs of \(y\) through this visit are distinct integers at most \(x\), none in \(\mathcal Q\). Therefore
\[
Q(x)\le x-j=P_t(y)-1.
\]
Pigeonholing the proper-divisor sum proves (26). ∎

For the cubic terminal events,
\[
Q(x)\ge u^{3-o(1)},\qquad \tau(y)=u^{o(1)},
\]
so
\[
\boxed{C_t(d)\ge u^{3-o(1)}.}                            \tag{27}
\]
This is a proper divisor, not merely a potentially large own counter.

### The exact failed line

The attempted inference was:

> Each terminal event requires \(u^{3-o(1)}\) earlier visits to a proper divisor, so \(H\) terminal events require \(H^{4-o(1)}\) separate positions.

**GAP.** The earlier visits are not separate. The same accumulated counter can contribute to many different supplier divisor sums.

The correct identity retains this multiplicity. For a finite set of events \(\mathcal E\), all before \(T\), put
\[
m_{\mathcal E}(d)
=\#\{i\in\mathcal E:d\mid y_i,\ d<y_i\}.
\]
Then (25) gives only
\[
\boxed{
\sum_{i\in\mathcal E}(Q(x_i)+1)
\le\sum_d m_{\mathcal E}(d)C_T(d).
}                                                        \tag{28}
\]
Replacing the right side by \(\sum_d C_T(d)=T\) is unjustified.

Likewise, if a fixed supplier emits \(x_i<x_j\), the correct increment identity is
\[
x_j-x_i
=\Delta C(y)+\Delta P(y),                               \tag{29}
\]
and the occupancy bound yields
\[
t_j-t_i\ge2(x_j-x_i)-\tau(y)^2-1.                        \tag{30}
\]
It charges the increase in output, not the entire accumulated output at every event. Intervals for different suppliers may also overlap.

### A concrete relaxation showing the reuse

**PROVED about a counter-array relaxation.** The cubic demand, pointwise counter bounds, and scalar mass/maximum/harmonic bounds allow one shared proper divisor to support \(H\) terminal rows at a total counter scale \(O(H^3)\).

Here is an explicit asymptotic construction. It deliberately does not prescribe the missing intervening emission histories.

Take
\[
H=5^k,\qquad r=2k+6,\qquad d=3^r.
\]
Choose \(H\) distinct products \(x_i\), in increasing order, with one prime factor in each of
\[
(11H,11.1H),\quad(11.4H,11.5H),\quad(11.9H,12H).
\]
There are enough products for all sufficiently large \(H\), by the prime number theorem, and
\[
1331H^3<x_i<1728H^3.                                    \tag{31}
\]
Choose distinct primes \(q_i>3H\), with \(q_i=O(H\log H)\), and set
\[
y_i=dq_i.
\]

At stage \(i\), set \(u_i=H+i-1\), and assign
\[
C(1)=3,\quad C(2)=2,\quad C(3)=u_i,\quad
C(4)=\lfloor\sqrt{u_i}\rfloor,
\]
\[
C(3^j)=H5^{j-1}\qquad(2\le j<r).
\]
Put
\[
P_i=3+u_i+H\sum_{j=2}^{r-1}5^{j-1},
\]
and assign
\[
C(d)=x_i-P_i-4(r-1).                                    \tag{32}
\]
This counter lies between \((549.75-o(1))H^3\) and
\((946.75+o(1))H^3\). It increases with \(i\), since distinct odd \(x_i\) differ by at least two while \(P_i\) increases by one.

Give the proper mixed divisors \(3^jq_i\), \(1\le j<r\), count four; leave \(q_i\) unseen; and give \(y_i\) its first visit. Then
\[
F(y_i)=P_i+C(d)+4(r-1)+1=x_i+1.
\]
Leave the prime factors and proper nontrivial divisors of \(x_i\) unseen. Its first visit consequently gives
\[
y_i\longrightarrow x_i\longrightarrow3.                 \tag{33}
\]
Every supplier uses the same proper divisor \(d\).

For completeness, the scalar system can be padded by assigning count four to other values in \(S\) through \(M_i=4x_i\), with the specified core, suppliers, and emitters excepted, and supplying the mandatory low-value coverage. Its total mass is \(\Theta(H^3)\), with \(M_i\le N_i/2\) eventually. The core harmonic contribution is
\[
H^{\,3-2\log3/\log5+o(1)}
=H^{1.6347876\ldots+o(1)}
=o(H^\rho),                                             \tag{34}
\]
and the padding contributes only \(O(\log H)\).

The construction respects the relevant pointwise capacity bounds:

- Outside \(S\), the assigned noninitial counts are at most two.
- For each fixed \(j\), \(C(3^j)=O_j(H)\).
- In the growing range \(j=O(L(H))\), these counts satisfy (16), since \(D_AL(H)>5\) eventually.
- The shared core has rank \(r\asymp\log H\), beyond that range.
- The cumulative closed-output inequality is compatible with the core: its own counter is at most a fixed multiple of its proper-divisor sum, whereas \(Q(z)=o(z)\).

**Scope of the relaxation.** It specifies monotone counter snapshots and the terminal rows (33). It does not construct the intervening word, enforce every forced output of the padding values, or establish all per-tick avoidance constraints. Those chronological requirements are precisely what a successful argument must use. The relaxation disproves the proposed disjoint-stock inference; it is not a counterexample to the original conjecture.

This is where route (d) stops producing a contradiction. I then switched to the aggregate supplier question in (b).

## 5. What the aggregate supplier count does prove

### Theorem 8 — PROVED under \(W_2\): concentration of the supplying counters

Consider ticks with
\[
H\le u<2H,
\]
and put \(T=\tau_{2H+1}\). For all sufficiently large \(H\), their rank-three terminal events admit assignments to proper divisors \(d_i\) such that

\[
\#\{\text{assigned events}\}=(1-o(1))H,                  \tag{35}
\]
\[
C_{t_i}(d_i)\ge H^{3-o(1)},                             \tag{36}
\]
\[
\#\{d_i\}\le H^{2\rho-3+o(1)}.                          \tag{37}
\]

In particular, some assigned divisor supports at least
\[
\boxed{H^{4-2\rho-o(1)}}                                 \tag{38}
\]
terminal events. These are event occurrences; the suppliers need not all be distinct values.

**Proof.** Proposition 1 leaves only \(o(H)\) exceptional ticks in this block. Apply (26) at every remaining terminal event.

Throughout the block,
\[
x_i>H^3,\qquad
t_i\le T\le H^{2\rho+o(1)},\qquad
y_i\le T.
\]
Thus \(Q(x_i)\ge H^{3-o(1)}\) and \(\tau(y_i)=H^{o(1)}\), uniformly over the block. This proves (36).

Choose a function \(\eta_H\to0\) so that every selected divisor has
\[
C_T(d_i)\ge H^{3-\eta_H}.
\]
Since \(\sum_dC_T(d)=T\),
\[
\#\{d_i\}
\le\frac{T}{H^{3-\eta_H}}
\le H^{2\rho-3+o(1)}.
\]
Pigeonholing the \((1-o(1))H\) events proves (38). ∎

Numerically,
\[
2\rho-3\approx0.4572945,\qquad
4-2\rho\approx0.5427055.
\]

This is stronger than merely requiring growing-rank suppliers: the counter mass supporting the terminal events must be concentrated on relatively few values.

It is nevertheless compatible with the shared-core relaxation. The lifetime bounds outside \(S\) do not remove suppliers in \(S\), and the bounds inside \(S\) permit the growing-rank core in Section 4.

### An exact sufficient missing estimate

For a fixed small \(\varepsilon>0\), define
\[
\mathcal D_H(\varepsilon)
=\{d:C_T(d)\ge H^{3-\varepsilon}\}.
\]
Then
\[
|\mathcal D_H(\varepsilon)|
\le H^{2\rho-3+\varepsilon+o(1)}.                        \tag{39}
\]

A sufficient further theorem would be that every \(d\in\mathcal D_H(\varepsilon)\) is a proper divisor of suppliers at at most
\[
H^{4-2\rho-2\varepsilon}                                \tag{40}
\]
of the rank-three terminal events in the block. Equations (39)–(40) would cover only
\[
H^{1-\varepsilon+o(1)}=o(H)
\]
events, contradicting (35).

**UNRESOLVED:** no bound such as (40) is proved here. Neither lifetime bounds nor divisor-set occupancy alone supply it.

## 6. Why the rank-three targets do not automatically generate a \(4\)-budget contradiction

The cubic reduction suggests charging every rank-three fresh target to an early occurrence of \(4\), as was possible for exceptional semiprimes. The following local history blocks that inference.

### Proposition 9 — PROVED for the local divisor-state relaxation

Let \(p<q<r\) be sufficiently large primes of comparable size, with fixed positive relative separation, and suppose all six nontrivial proper divisors of \(pqr\) are closed.

The following history is locally admissible:

| Visit | Delivery | Counts at \(p,q,r,pq,pr,qr\) | Successor |
|---:|---|---|---:|
| 1 | E, before the primes appear | \((0,0,0,0,0,0)\) | \(3\) |
| 2 | E | \((1,1,0,0,0,0)\) | \(6\) |
| 3 | E | \((2,1,1,0,0,0)\) | \(9\) |
| 4 | A | \((2,2,2,1,1,1)\) | \(15\) |
| 5 | E | \((2,2,2,2,2,1)\) | \(18\) |
| 6 | B | \((2,2,2,2,2,2)\) | \(20\) |

**Proof.** At visit \(j\), the successor is
\[
2+j+D,
\]
where \(D\) is the sum of the six displayed proper-divisor counts. The table therefore gives
\[
3,6,9,15,18,20,
\]
all in \(S\).

The compulsory states are correct. At \(A(pqr)\),
\[
V\sim\sqrt{pqr}.
\]
For comparable primes, all three primes are below this frontier, while their pair products are above it. Thus their counts are \(2,2,2,1,1,1\). At \(B(pqr)\), every proper divisor has completed both visits.

The earlier states also respect the clock order:

- \(D=2\) occurs between \(A(q)\) and \(A(r)\).
- \(D=4\) occurs after \(B(p)\) and before \(A(pq)\), because the corresponding A-clock scales are \(p^2\) and \(pq\), with a fixed relative separation.
- \(D=11\) occurs after two pair-product B-arrivals and before the third.

Uniformly separated prime pairs are closed by ANS-029A, lines 399–416, so the assumed proper-divisor pattern is compatible with that inherited theorem. ∎

**Limitation.** The table does not construct its four E-suppliers. It proves only that this local test cannot force an early \(4\). The remaining issue is again supply and chronology.

## 7. Numerical verification through \(N=10^6\)

**NUMERICAL scope.** These computations concern the actual sequence, not a hypothetical \(W_2\) tail. No conditional cutoff or asymptotic constant was fitted to the data.

An independent C++ generator produced \(1{,}000{,}001\) terms. A separate Python audit:

- compared the first \(2{,}001\) terms with the original eligible-history definition;
- recomputed every relevant divisor-counter transition;
- checked the unconditional occupancy and increment inequalities;
- checked the finite counterparts of closed-output avoidance and the proper-heavy-divisor bound;
- checked the multinomial envelope at four horizons.

For the finite avoidance checks, define
\[
\mathcal Q_N=
\{5\le m\le M_N:
  m\text{ is never output by a nonemitter at positions }2,\ldots,N\}.
\]
This is a finite avoided-output set. Its elements are **not** asserted to be lifetime-closed.

| Check | Executed range | Result |
|---|---:|---|
| Original eligible-history definition | First \(2{,}001\) terms | Passed |
| Recurrence (1) | \(999{,}999\) transitions | Passed |
| \(2a(t+1)\le t+\tau(a(t))^2\) | \(999{,}999\) transitions | Passed |
| Same-source increment identity and interval occupancy | \(967{,}852\) consecutive same-source pairs | Passed |
| Finite versions of (25)–(26) | \(993{,}735\) nonemitter visits | Passed |
| Fresh-source frontier inequality \(x\ge(U_t+3)^{\Omega(x)}\) | \(3{,}454\) fresh-return events | Passed |
| Counter and divisor-sum envelopes from (13) | All visited values at four horizons | Passed |

For the last check, all primes and \(4\) were treated as base values. Let \(B\) be their largest counter, together with \(C(1)\), and let
\[
K=\max\!\left(1,\max_{\substack{n\ge5\\n\text{ composite}}}
                    \frac{C_N(n)}{P_N(n)}\right).
\]
The unconditional finite envelope tested was
\[
C_N(n)\le B(K+1)^{\Omega(n)}m(n),
\]
\[
F_N(n)\le (1+1/K)B(K+1)^{\Omega(n)}m(n).
\]
This tests the combinatorial mechanism of Theorem 4 without assuming its \(W_2\)-dependent value of \(K\).

| \(N\) | \(U_N\) | \(V_N\) | \(C_N(5)\) | Empirical \(K\) |
|---:|---:|---:|---:|---:|
| \(1{,}000\) | 33 | 27 | 26 | 1.050000 |
| \(10{,}000\) | 147 | 123 | 111 | 1.000000 |
| \(100{,}000\) | 669 | 548 | 498 | 1.166667 |
| \(1{,}000{,}000\) | 3,455 | 2,805 | 2,546 | 1.404959 |

Additional numerical findings:

- \(M_N=63{,}231\).
- There are \(3{,}454\) complete ticks, with total length \(999{,}254\).
- All \(3{,}454\) audited fresh-return targets are prime. There are **zero** composite fresh-return events in this prefix.
- The fresh-return suppliers comprise \(1{,}093\) distinct values; their largest observed rank is 14.
- For the finite version of (28), the demand is \(2{,}886{,}543\), and the weighted capacity is \(103{,}552{,}376\).
- The proper divisor \(6\) occurs in the supplier divisor sets of \(3{,}034\) audited events, illustrating repeated use of accumulated counts.

The absence of composite fresh-return events means that the conditional cubic regime itself has no instances in this prefix. It was not numerically “confirmed.” Its unconditional structural components were checked.

**NUMERICAL algebra checks.** Exact rational arithmetic checked (13)–(14) for all \(2{,}713\) exponent partitions of ranks \(1\) through \(20\), at parameters \(2,3,5,10\): \(21{,}704\) inequalities in total. The rank-three history in Section 6 and the stated shared-core arithmetic were also checked.

Artifacts:

- `Independent generator` (not included here)
- `Sequence and inequality audit` (not included here)
- `Numerical results` (not included here)
- `Fresh-return event records` (not included here)
- `Exact algebra checks` (not included here)
- `Algebra results` (not included here)

The sequence binary has SHA-256
```text
9f4471d29cfea10faad01a3ad5154decfb9c5dfa4dac9f04f1c0cc778ef2f95c
```

## 8. Line-specific assessment of the request

| Request passage | Verdict |
|---|---|
| Lines 13 and 20: use the quadratic cumulative lower bound | **CORRECT, but strengthen it.** Theorem 2 gives a cubic cumulative lower bound. Neither bound applies separately to every tick. |
| Lines 14–16: use growing-rank supplier bounds | **CORRECT direction; aggregate GAP remains.** Theorems 4–5 give uniform bounds retaining prime multiplicities. Theorem 8 quantifies the required concentration. |
| Line 16: \(C\le U L^\Omega\) | **GAP if interpreted uniformly with no rank-dependent factor.** A proved replacement is (16), with explicit range and multinomial factor. |
| Lines 17–20: sum E-deliveries using per-value capacities | **GAP.** Pointwise capacities do not bound the number or chronological reuse of active suppliers. |
| Lines 21–22: “every tick” ends through a fresh composite | **WRONG literally.** Prime ticks remain. Proposition 1 proves the stronger valid statement that almost every tick ends through a fresh rank-three value. |
| Lines 22–23: the supplier has “counter \(x+1\)” | **CORRECT only for \(F_t(y)\).** It does not imply \(C_t(y)=x+1\). |
| Lines 23–25: trace a heavy divisor and use occupancy | **CORRECT through (25)–(30); GAP at disjoint charging.** The shared-core relaxation identifies the failure. |
| Lines 26–29: test, identify failure, and switch lines | **DONE within the stated scope.** Route (d) yielded the cubic bound; after its charging obstruction, route (b) yielded Theorem 8 but no contradiction. |

## 9. Search, execution scope, and remaining mathematical task

**Search record.** During this run, I searched:

- `"A384336" infinitely`;
- `site:arxiv.org "A384336"`;
- `site:github.com/the-omega-institute/trureturing "A384336"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`.

The returned [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the full recurrence assertion as conjectural. The targeted searches did not surface a resolving proof. This was a limited indexed search, not an exhaustive repository or submission audit; no priority claim is made.

Final verification time: **2026-12-06 11:13:43 JST**, read from `TZ=Asia/Tokyo date`.

**Remaining gap — UNRESOLVED.** The analysis now reduces the predominant terminal mechanism to fresh rank-three targets requiring divisor sums exceeding \(u^3\). Their supply must pass through a small collection of large proper-divisor counters, but those counters can be reused in the available relaxations. A proof must control that reuse chronologically, exclude the surviving rank-three histories by constructing an unavoidable forbidden output, or establish a cumulative tick upper bound \(o(H^3)\). None of those final steps is proved here.
