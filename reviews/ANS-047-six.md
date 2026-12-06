> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human. It is the first attempt at "6 occurs infinitely often"; its own verdict is UNRESOLVED. It has not been refereed as a whole; the parts used by ANS-049 are re-proved there. Published as context. Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

UNRESOLVED: W₃ is not excluded. The accepted unconditional recurrence range remains 3 ≤ m ≤ 5.

## Executive summary

- **PROVED, conditional on W₃:** the emitters are exactly \(3,4,5\), and every sufficiently large prime has exactly its three compulsory emitter arrivals.
- **Correction:** the cited reduction establishes
  \[
  m(r+3)<\infty\Longrightarrow W_r,
  \]
  not the converse for each fixed \(r\). In particular, \(W_3\) does not justify forbidding the output \(6\).
- **PROVED:** if the emitter set \(E\) is finite and
  \[
  D_N=\max_{e\in E}C_N(e),\qquad U_N=C_N(3),
  \]
  then \(D_N=O(U_N\log(U_N+2))\). Exact identification of the fastest emitter is unnecessary for exponent estimates.
- **PROVED for saturated worlds \(|E|=r\):** the crossing, weighted-transfer, and maximal-counter arguments generalize, but their exponent depends on \(E\).
- Put
  \[
  S_E=\bigcup_{e\in E}e\mathbb N,\qquad
  \delta_E=\operatorname{dens}(\mathbb N\setminus S_E),\qquad
  \zeta(\rho_E)=\frac1{1-\delta_E}.
  \]
  Then
  \[
  H_N\le U_N^{\rho_E+o(1)},\quad
  H_{G_N}\le U_N^{1+o(1)},\quad
  M_N\le U_N^{1+\rho_E+o(1)}.
  \]
- For \(W_3\), \(\delta_E=2/5\) and \(\rho_E<2\). **Numerically**, \(\rho_E=1.977375433178\ldots\).
- Thus **every sufficiently late composite predecessor of \(3\) is a fresh odd semiprime** under \(W_3\).
- **PROVED under \(W_3\):**
  \[
  \min(C_N(4),C_N(5))\ll \sqrt{U_N}(\log U_N)^2.
  \]
  The smallest emitter clock is also \(o\) of the middle emitter clock.
- **PROVED under the stronger assumption \(m(6)<\infty\):**
  \[
  C_N(4)\ll\sqrt{U_N}(\log U_N)^2,\qquad
  \pi(U_N+2)-O(1)\le C_N(5)\ll U_N\log U_N.
  \]
  Consequently \(C_N(5)=U_N^{1+o(1)}\); a fixed power saving for both other emitter clocks is unavailable.
- **The terminal obstruction is explicit:** a fresh \(pq\) can have the locally admissible outputs
  \[
  3,6,9,12,
  \]
  or, even when \(6\) is forbidden,
  \[
  3,8,9,12.
  \]
  Both histories accommodate all three compulsory arrivals and produce neither \(4\) nor \(5\).
- **PROVED:** no sufficiently rough \(pq\), \(p\ne q\), is closed under \(W_3\): three compulsory visits alone would make its last output \(11\).
- The requested \(o(U)\) bound for fresh semiprimes remains unproved. The claimed prime-predecessor bound \(\pi(U+2)\) also requires a clock-order argument not established in \(W_3\).
- For general \(W_r\), two further barriers remain: \(|E|<r\) leaves unused prime slots, and even saturated worlds can have \(\rho_E>2\).
- **NUMERICAL:** an independently generated prefix of \(100{,}001\) terms passed the checks reported below. Local tables were enumerated by two independent finite procedures.
- No new unconditional recurrence of \(6\), \(7\), or a larger value is claimed.

## 1. Definitions, dependencies, and the fixed-\(r\) distinction

Use one-based indexing:
\[
a(1)=1,\qquad a(2)=2,
\]
and, for \(t\ge2\),
\[
a(t+1)=\#\{j<t:a(j)\mid a(t)\}.
\tag{1}
\]

Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),
\]
\[
P_N(x)=\sum_{\substack{d\mid x\\d<x}}C_N(d),\qquad
H_N=\sum_x\frac{C_N(x)}x,
\]
\[
A_N(X)=\sum_{x\le X}C_N(x),\qquad
J_N=\max_x C_N(x),\qquad
M_N=\max_{t\le N+1}a(t),
\]
and
\[
T_N=\max_{1\le x\le N}\tau(x).
\]

The inputs accepted from the request are:

1. H1, hence recurrence of \(3\) and \(4\);
2. the conclusion of ANS-043A, audited in ANS-045, that \(5\) recurs.

The new arguments below are paper proofs. I did not run Lean.

Let
\[
\mu(x)=\lim_{N\to\infty}C_N(x),\qquad
R=\{x\ge3:\mu(x)=\infty\}.
\]
An emitter is an \(e\in R\) having no proper divisor \(d\ge3\) in \(R\). Let \(E\) denote their set.

The precise world definition is
\[
W_r:\quad \mu(p)\le r
\quad\text{for all sufficiently large odd primes }p.
\tag{2}
\]

The \(j\)-th visit to an odd prime outputs \(j+2\). Therefore
\[
\mu(r+3)<\infty\Longrightarrow W_r.
\tag{3}
\]
Indeed, infinitely many primes with at least \(r+1\) visits would give infinitely many distinct occurrences of \(r+3\).

The reverse implication is not supplied by `ranked_successor`: a composite value \(r+3\) may receive infinitely many arrivals from composite predecessors. The statement in §6.0 of the supplied notes is instead
\[
\text{root fails}\iff \exists r\,W_r,
\]
given H1.

Accordingly, I distinguish:

- \(W_3\), the prime-cap world;
- \(F_6\), the stronger assumption \(\mu(6)<\infty\).

We have \(F_6\Rightarrow W_3\). I do not assume \(W_3\Rightarrow F_6\).

## 2. Emitters, compulsory arrivals, and clock size

### Proposition 1 — Structure in \(W_r\) [PROVED]

In \(W_r\):

1. \(E\) is finite and \(3\le |E|\le r\), using the accepted recurrence of \(5\).
2. Every recurring value is divisible by an emitter:
   \[
   R\subseteq S_E:=\bigcup_{e\in E}e\mathbb N.
   \tag{4}
   \]
3. Each emitter delivers every sufficiently large integer exactly once.
4. Every sufficiently large prime receives exactly \(|E|\) compulsory emitter arrivals and has total multiplicity between \(|E|\) and \(r\).
5. If \(|E|=r\), those compulsory arrivals are all its visits.

**Proof.** At consecutive visits to a fixed source, its outputs strictly increase. Once all proper-divisor visits of an emitter \(e\) have ended, its successive outputs increase by exactly one and are unbounded. This proves item 3.

If \(r+1\) distinct emitters existed, their compulsory arrivals would give every sufficiently large prime at least \(r+1\) visits, contradicting \(W_r\). Hence \(|E|\le r\).

Every \(x\in R\) has a divisor minimal among its recurring divisors; that divisor is an emitter. This proves (4). Since \(3,4,5\) recur and have no recurring proper divisors, they belong to \(E\). The remaining assertions follow from compulsory arrivals and the prime cap. ∎

The inclusion (4) is not an equality established by this argument. In particular, membership of \(6\) in \(S_{\{3,4,5\}}\) does not prove recurrence of \(6\).

Call \(W_r\) **saturated** when \(|E|=r\). Saturation is automatic in \(W_3\), because \(3,4,5\in E\). Thus
\[
W_3\Longrightarrow E=\{3,4,5\},
\tag{5}
\]
and sufficiently large primes have exactly three visits.

For an emitter \(e\), put
\[
b_e=\sum_{\substack{d\mid e\\d<e}}\mu(d)-1.
\]
This is finite. After its proper-divisor counts stabilize, an occurrence with inclusive own count \(j\) outputs
\[
j+b_e.
\tag{6}
\]
If \(A_e(m)\) is its compulsory arrival position at a sufficiently large \(m\), then
\[
C_{A_e(m)}(e)=m-b_e.
\tag{7}
\]

For \(e=3,4,5\),
\[
b_3=2,\qquad b_4=4,\qquad b_5=2.
\]
Consequently their output frontiers are, up to the one-position endpoint convention,
\[
U_N+2,\qquad V_N+4,\qquad W_N+2,
\tag{8}
\]
where \(V_N=C_N(4)\), \(W_N=C_N(5)\).

### Proposition 2 — Every fixed emitter clock is controlled by \(U\) [PROVED]

If \(E\) is finite, then
\[
U_N\le D_N:=\max_{e\in E}C_N(e)
\ll_E U_N\log(U_N+2).
\tag{9}
\]

This does not require saturation.

**Proof.** By (6), there is a fixed \(K\) such that, for every sufficiently large \(N\), every sufficiently large prime at most \(D_N-K\) has appeared by position \(N+1\).

The first occurrence of each such prime has successor \(3\), by position \(N+2\). Different primes give different successor positions. Hence
\[
\pi(D_N-K)\le U_N+O_E(1).
\]
The elementary inverse prime-counting bound gives (9). ∎

Thus
\[
D_N=U_N^{1+o(1)}.
\tag{10}
\]
This is sufficient for exponent comparisons even if \(3\) is not the largest clock.

It is not sufficient to conclude
\[
\pi(D_N)=o(U_N):
\]
the upper scale \(D_N\asymp U_N\log U_N\) would give \(\pi(D_N)\asymp U_N\).

## 3. Unconditional inequalities retained by the argument

The following statements use no \(W_r\) hypothesis.

### 3.1 Recurrence, skips, and arrivals [PROVED]

For \(t\ge2\),
\[
a(t+1)=F_t(a(t))-1.
\tag{11}
\]

If \(s<t\) are consecutive visits to \(x\), with \(s\ge2\), then
\[
a(t+1)-a(s+1)-1
=
\#\{s<j<t:a(j)\text{ is a proper divisor of }x\}.
\tag{12}
\]
This follows by subtracting the two eligible-history counts.

Thus the ordered pairs \((a(t),a(t+1))\), \(t\ge2\), are distinct.

For any set \(B\) of positive integers,
\[
C_N(B)-\mathbf1_{a(1)\in B}-\mathbf1_{a(2)\in B}
=
\#\{2\le t\le N-1:a(t+1)\in B\}.
\tag{13}
\]

### 3.2 Occupancy [PROVED]

For \(t\ge2\),
\[
2a(t+1)\le t+\tau(a(t))^2.
\tag{14}
\]
Consequently,
\[
2M_N\le N+T_N^2
\tag{15}
\]
for \(N\ge3\).

**Proof.** Mark the positions \(2,\ldots,t\) whose values divide \(a(t)\). Their number equals \(a(t+1)\): replacing position \(1\) by position \(t\) preserves the count, since both values divide \(a(t)\).

A binary word of length \(t-1\), with \(c\) marked positions and \(i\) adjacent marked pairs, satisfies \(2c\le t+i\). Pair injectivity gives
\[
i\le\tau(a(t))^2.
\]
This proves (14), and taking maxima proves (15). ∎

### 3.3 Two-step harmonic inequality [PROVED]

Let
\[
\mathfrak h_M=\sum_{k=1}^M\frac1k.
\]
Then
\[
N-3\le4\mathfrak h_{M_N}H_N^2.
\tag{16}
\]
In particular,
\[
H_N\ge N^{1/2-o(1)}.
\tag{17}
\]

Here is a short derivation. Set \(b_t=\lfloor\log_2a(t)\rfloor\), and count \(2\le t\le N-1\) for which \(b_{t+2}-b_t\ge r\).

For a fixed source \(x=a(t)\), the intermediate values \(y=a(t+1)\) are distinct and satisfy \(y\le F_N(x)\). The two-step increase implies
\[
F_N(y)\ge 2^{b_t+r}>\frac{x2^r}{2}.
\]
Divisor averaging gives at most
\[
\frac{2F_N(x)H_N}{x2^r}
\]
such intermediate values. Therefore their total number is at most
\[
\frac{2H_N}{2^r}\sum_{x\le M_N}\frac{F_N(x)}x.
\]

For every integer \(d\),
\[
1+d\le\sum_{r\ge0}\mathbf1_{d\ge r}.
\]
The two-step increments telescope, with initial logarithmic contribution \(b_2+b_3=1\). Summing over \(r\) yields
\[
N-3\le4H_N\sum_{x\le M_N}\frac{F_N(x)}x.
\]
Finally,
\[
\sum_{x\le M_N}\frac{F_N(x)}x
\le \mathfrak h_{M_N}H_N.
\]
This proves (16).

### 3.4 Finite return inequality [PROVED]

Let \(G\) be divisor-closed, and write
\[
H_G=\sum_{x\in G}\frac{C_N(x)}x,\qquad
b_G(X)=\#\{1\le y\le X:y\notin G\}.
\]
For a visited source \(x\), put \(X_x=F_N(x)-1\). Then, for every integer \(Q\ge1\),
\[
C_N(x)\le
3+b_G(X_x)+\frac{X_xH_G}{Q}+A_N(Q).
\tag{18}
\]

Indeed,
\[
\sum_{\substack{y\le X\\y\in G}}F_N(y)\le XH_G.
\tag{19}
\]
Among source positions \(2\le t\le N-2\), the first successors are distinct. At most \(b_G(X_x)\) lie outside \(G\); at most \(X_xH_G/Q\) have final counter exceeding \(Q\); all remaining ones have actual second successor at most \(Q\). Those second-successor positions are distinct. At most three source positions were omitted.

If
\[
b_G(X)\le\varepsilon X\quad(1\le X\le N),
\qquad \varepsilon T_N\le\tfrac14,
\]
take \(Q=\lceil4T_NH_G\rceil\) and apply (18) to a source of count \(J_N\). Since \(X_x\le T_NJ_N\),
\[
J_N\le2A_N(Q)+6.
\]
Using \(A_N(Q)\le QH_N\) and \(M_N\le T_NJ_N\) gives
\[
M_N\le16T_N^2H_GH_N.
\tag{20}
\]

These are the unconditional statements in ANS-043A, lines 191–251.

## 4. The analytic generalization in saturated worlds

### Theorem 3 — Crossing and transfer with the correct exponent [PROVED]

Assume \(W_r\) and \(|E|=r\). Define
\[
\delta_E=\operatorname{dens}(\mathbb N\setminus S_E).
\]
Then \(\delta_E>0\). Let \(\rho_E>1\) be the unique solution of
\[
\zeta(\rho_E)=\frac1{1-\delta_E}.
\tag{21}
\]

For every fixed
\[
\kappa>\frac{1-\delta_E}{\delta_E},
\]
there is a uniform crossing bound
\[
C_N(x)\le B_N+\kappa P_N(x),
\qquad
B_N\le(U_N+1)N^{o(1)}.
\tag{22}
\]

Moreover,
\[
H_N\le U_N^{\rho_E+o(1)},\qquad
N\le U_N^{2\rho_E+o(1)}.
\tag{23}
\]

For
\[
K_N=\left\lceil\frac{10\log N}{\log\log N}\right\rceil,\qquad
G_N=\{x:\Omega(x)\le K_N\},
\]
one has
\[
H_{G_N}\le U_N^{1+o(1)}
\tag{24}
\]
and
\[
\boxed{M_N\le U_N^{1+\rho_E+o(1)}}.
\tag{25}
\]

All asymptotic assertions hold at every sufficiently large horizon, with a threshold for each fixed exponent tolerance.

### Proof

**Prime avoidance.** Saturation implies that no source outside \(E\) ever outputs a sufficiently large prime: its arrival would be additional to the \(r\) compulsory emitter arrivals.

Therefore the number of prime outputs of any fixed nonemitter is uniformly bounded by a constant depending only on the world. Its remaining crossed prime levels must be charged to proper-divisor visits. Prime inversion gives
\[
C_N(x)\ll_E (P_N(x)+1)\log(P_N(x)+2)
\qquad(x\notin E).
\tag{26}
\]

**Uniform bounds outside \(S_E\).** The complement of \(S_E\) is divisor-closed and contains no emitter. Induction on \(\Omega(x)\), using (26) and \(\tau(x)\le2^{\Omega(x)}\), gives
\[
x\notin S_E,\quad \Omega(x)\le k
\quad\Longrightarrow\quad
\mu(x),\ \text{every successor of }x
\le \exp(O_E((k+1)^2)).
\tag{27}
\]
To see the growth rate, if \(L_{k-1}\) bounds lower ranks, the proper-divisor count is at most \(2^kL_{k-1}\). Taking logarithms in (26) yields
\[
\log L_k\le\log L_{k-1}+O_E(k+\log\log(L_{k-1}+2)),
\]
which is \(O_E(k^2)\).

**An unconditional small-range envelope.** Counting own prime outputs by the number of first prime visits, and hence by \(U_N+O(1)\), gives
\[
C_N(x)\ll\log(N+3)\bigl(U_N+1+P_N(x)\bigr).
\tag{28}
\]
Divisor induction consequently yields
\[
A_N(X)\le
(U_N+1)\exp\!\bigl(O((1+\log X)\log\log(N+3))\bigr).
\tag{29}
\]

Take a preliminary cutoff \(k_N=C\log\log(N+3)\), with \(C\) sufficiently large. By (27), every occurrence of an outside-\(S_E\) value of rank at most \(k_N\) has a successor at most \(\exp(O_E(k_N^2))\). Its successor position is distinct. Applying (29) gives
\[
\#\{t\le N:a(t)\notin S_E,\ \Omega(a(t))\le k_N\}
\le(U_N+1)N^{o(1)}.
\tag{30}
\]

**Crossing a positive-density set.** The set \(S_E\) is periodic. Its complement has positive density because the residue \(1\) modulo \(\operatorname{lcm}(E)\) belongs to it.

The elementary rank-tail estimate
\[
\#\{n\le X:\Omega(n)>k\}
\ll X(3/2)^{-k}(\log(N+3))^5
\quad(X\le N)
\tag{31}
\]
shows that
\[
\Phi_N=\{x\notin S_E:\Omega(x)\le k_N\}
\]
has initial-segment density at least any fixed \(\delta<\delta_E\), with a bounded additive error, for sufficiently large \(N\).

A source has distinct outputs. Its outputs outside \(\Phi_N\) occupy at most a proportion \(1-\delta\) of its counter range, and its outputs in \(\Phi_N\) are bounded by (30), with a bounded horizon shift. Rearranging gives
\[
C_N(x)\le\frac{1-\delta}{\delta}P_N(x)+(U_N+1)N^{o(1)}.
\]
This proves (22).

**Occupancy envelope.** The divisor-recursion majorant associated with (22) has Dirichlet series
\[
\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
\tag{32}
\]
Thus, for every fixed \(s>\rho_E\), choosing \(\delta\) sufficiently close to \(\delta_E\) gives
\[
A_N(X)\ll_{E,s}(U_N+1)N^{o(1)}X^s.
\tag{33}
\]
The same recursion bounds successors of sources of rank \(O(\log\log N)\) by
\[
Q_N\le(U_N+1)N^{o(1)}.
\tag{34}
\]

**Weighted transfer.** Choose the preliminary rank cutoff so that the high-rank initial-segment proportion is at most \(1/(4\mathfrak h_N)\). Let \(r_N(x)\) count occurrences of \(x\) whose successor has rank below that cutoff. Summing the crossing inequality with weight \(1/x\) gives
\[
H_N\le\frac43\sum_x\frac{r_N(x)}x+O(1).
\tag{35}
\]
Each event counted by \(r_N(x)\) has its actual second successor at most \(Q_N\). Splitting the weighted sum at \(Q_N\),
\[
\sum_x\frac{r_N(x)}x
\le
\sum_{x\le Q_N}\frac{C_{N+2}(x)}x+
\frac{A_{N+2}(Q_N)}{Q_N}.
\tag{36}
\]
Partial summation in (33), followed by (34), gives
\[
H_N\le(U_N+1)^sN^{o(1)}.
\tag{37}
\]

Combining with (17) first proves \(N\le U_N^{O(1)}\). Only after this step do we replace \(N^{o(1)}\) by \(U_N^{o(1)}\). Letting fixed \(s>\rho_E\) approach \(\rho_E\) proves (23).

**The larger rank cutoff and the maximum.** Put \(q=1+\kappa\) and
\[
m(x)=\frac{\Omega(x)!}{\prod_pv_p(x)!}.
\]
Divisor induction in (22) gives
\[
C_N(x)\le B_Nq^{\Omega(x)}m(x).
\tag{38}
\]
Consequently,
\[
H_{G_N}
\le B_N\sum_{j=0}^{K_N}
\left(q\sum_{p\le N}\frac1p\right)^j.
\]
The logarithm of the final factor is
\[
O(K_N\log\log\log N)=o(\log N).
\]
This proves (24).

Finally, \(G_N\) satisfies the density hypothesis of (20). Indeed,
\[
\log T_N\le(2\log2+o(1))\frac{\log N}{\log\log N},
\]
while (31) at \(K_N\) gives a complementary density whose product with \(T_N\) tends to zero, since
\[
10\log(3/2)>2\log2.
\]
Equation (20), together with (23)–(24), proves (25). ∎

### Specialization to \(W_3\)

Here
\[
S=3\mathbb N\cup4\mathbb N\cup5\mathbb N,\qquad
\delta=\frac25.
\]
Thus
\[
\zeta(\rho_3)=\frac53.
\tag{39}
\]

The inequality \(\rho_3<2\) is exact:
\[
\zeta(2)
<
\sum_{n=1}^5\frac1{n^2}+\int_5^\infty\frac{dx}{x^2}
=
\frac{5989}{3600}
<
\frac53.
\]
Therefore
\[
\boxed{W_3\Longrightarrow M_N\le U_N^{1+\rho_3+o(1)}<U_N^3}
\tag{40}
\]
eventually.

The exponent \(1+\rho_3=2.977375433178\ldots\) is a numerical evaluation, not the justification of the strict inequality.

## 5. Complete specification of the \(W_3\) local tables

Choose prime parameters beyond a fixed cutoff so that:

- each parameter prime has exactly three visits;
- none of the relevant source values occurs before the cutoff;
- all forbidden outputs used below have disappeared.

This is legitimate because only a finite set of bounded forbidden outputs is involved. It does not assert that the entire tail lies in \(S\).

At visit \(j\),
\[
p^2:\quad y_j=2+j+C(p),
\]
\[
pq:\quad y_j=2+j+C(p)+C(q),\qquad p\ne q.
\tag{41}
\]

Write \(s_j=C(p)\) for squares and \(s_j=C(p)+C(q)\) for distinct-prime products.

The scalar local rules are:

1. \(s_j\) is nondecreasing.
2. \(0\le s_j\le3\) for squares, and \(0\le s_j\le6\) for pairs.
3. \(2+j+s_j\in S\).
4. Three distinct visits must accommodate the three compulsory labels.
5. For a square, the \(k\)-th selected label requires \(s_j\ge k\); for a pair, it requires \(s_j\ge2k\).
6. The final \(s_j\) equals \(3\), respectively \(6\).

Rule 5 is an exact characterization of label feasibility in this scalar relaxation. Sufficiency follows by ordering prime arrivals as \(p_A,p_B,p_C\) for squares, or \(p_A,q_A,p_B,q_B,p_C,q_C\) for pairs, and assigning each available compulsory label greedily.

These rules characterize a local relaxation, not a complete sequence trajectory.

### Transition table

Each entry lists the allowed \(s_j\). Monotonicity and the label rules must also be imposed.

| Visit \(j\) | \(p^2\) | \(pq\) |
|---:|---|---|
| 1 | 0, 1, 2, 3 | 0, 1, 2, 3, 5, 6 |
| 2 | 0, 1, 2 | 0, 1, 2, 4, 5, 6 |
| 3 | 0, 1, 3 | 0, 1, 3, 4, 5 |
| 4 | 0, 2, 3 | 0, 2, 3, 4, 6 |
| 5 | 1, 2, 3 | 1, 2, 3, 5 |
| 6 | 0, 1, 2 | 0, 1, 2, 4 |
| 7 | 0, 1, 3 | 0, 1, 3, 6 |
| 8 | 0, 2 | 0, 2, 5, 6 |
| 9 | — | 1, 4, 5 |
| 10 | — | 0, 3, 4, 6 |
| 11 | — | 2, 3, 5 |
| 12 | — | 1, 2, 4, 6 |
| 13 | — | 0, 1, 3, 5, 6 |

Why is this finite? A square has only three prime-divisor events available to skip forbidden levels. The fourth forbidden level starting at \(3\) is \(14\), so its last output is below \(14\). With final \(s=3\), its multiplicity is at most \(8\), and multiplicity \(8\) itself has forbidden final output \(13\).

For a pair, the seventh forbidden level is \(22\). Its last output is below \(22\), so its multiplicity is at most \(13\).

Consequently, **proved necessary multiplicity restrictions** are
\[
\boxed{\mu(p^2)\in\{3,4,5,7\}},
\tag{42}
\]
\[
\boxed{\mu(pq)\in\{4,7,8,10,12,13\}}.
\tag{43}
\]
The table has locally feasible paths for every listed multiplicity.

### Exhaustive finite enumeration [NUMERICAL]

The program used both combinations-with-replacement and recursive path generation, and asserted equality of their profile sets.

“Fresh” means \(s_1=0\).

| Source | Multiplicity | All profiles | Fresh profiles | Fresh profiles with no output 4 or 5 |
|---|---:|---:|---:|---:|
| \(p^2\) | 3 | 2 | 0 | 0 |
| \(p^2\) | 4 | 5 | 2 | 1 |
| \(p^2\) | 5 | 12 | 7 | 1 |
| \(p^2\) | 7 | 6 | 5 | 0 |
| \(pq\) | 4 | 19 | 5 | 5 |
| \(pq\) | 7 | 20 | 14 | 1 |
| \(pq\) | 8 | 27 | 20 | 1 |
| \(pq\) | 10 | 10 | 9 | 0 |
| \(pq\) | 12 | 1 | 1 | 0 |
| \(pq\) | 13 | 1 | 1 | 0 |

When \(F_6\) is additionally imposed, delete every transition satisfying \(2+j+s_j=6\). The resulting counts are:

| Source | Multiplicity | All profiles | Fresh profiles |
|---|---:|---:|---:|
| \(p^2\) | 4 | 2 | 1 |
| \(p^2\) | 5 | 3 | 2 |
| \(p^2\) | 7 | 1 | 1 |
| \(pq\) | 4 | 10 | 3 |
| \(pq\) | 7 | 6 | 5 |
| \(pq\) | 8 | 7 | 6 |
| \(pq\) | 10 | 1 | 1 |

All profiles, outputs, and greedy label placements are retained in the accompanying JSON.

### Closedness [PROVED]

Call a sufficiently large value closed if its only visits are its three compulsory arrivals.

The complete closed-square profiles are
\[
(s_1,s_2,s_3)=(1,2,3),\quad(2,2,3),
\]
with outputs
\[
(4,6,8),\quad(5,6,8).
\tag{44}
\]

Indeed, at the second compulsory square arrival, at least two visits to \(p\) have occurred. Count \(3\) would output \(7\), so the count is \(2\). The first count is then \(1\) or \(2\), and the last is \(3\).

No sufficiently rough \(pq\) is closed. At its last compulsory arrival, all three emitter arrivals to both primes have occurred. If that were its third visit, it would output
\[
2+3+3+3=11,
\]
which is forbidden.

Under \(F_6\), (44) also excludes every closed sufficiently rough square.

## 6. What can be proved about the clocks

### Proposition 4 — A slow-clock bound in \(W_3\) [PROVED]

Under \(W_3\),
\[
\boxed{\min(V_N,W_N)\ll\sqrt{U_N}(\log U_N)^2}.
\tag{45}
\]

**Proof.** A first visit to \(pq\) cannot occur after both primes have completed all three visits. Otherwise its successive outputs would be \(9,10,11\), and its three compulsory arrivals make the forbidden third output unavoidable.

Let \(L\) be the minimum of the three emitter frontiers at horizon \(N-2\). Every sufficiently large prime at most \(L\) has completed its visits by \(N-1\). Each distinct product of two such primes therefore has its first visit before then, producing a value in
\[
\{3,4,5,6,8\}.
\]
Distinct products give distinct successor positions. Hence
\[
\binom{\pi(L)-O(1)}2
\le U_N+V_N+W_N+C_N(6)+C_N(8).
\tag{46}
\]

Prime inversion (26) gives
\[
C_N(6)\ll(U_N+1)\log(U_N+2),
\]
\[
C_N(8)\ll(V_N+1)\log(V_N+2).
\]
By (9), the right side of (46) is \(O(U_N(\log U_N)^2)\). Prime-counting bounds then imply
\[
L\ll\sqrt{U_N}(\log U_N)^2.
\]
Since \(L=\min(U_N,V_N,W_N)+O(1)\), the minimum cannot eventually be \(U_N\). This proves (45). ∎

This replaces the \(W_2\) argument, but controls only the smallest of three clocks.

### Proposition 5 — The smallest clock is \(o\) of the middle clock [PROVED]

Let \(L_N\le K_N\le D_N\) be the three emitter counts in increasing order. Under \(W_3\),
\[
L_N=o(K_N).
\tag{47}
\]

**Proof.** Fix a sufficiently large prime \(p\), then take \(q\) so large that every visit to \(pq\) follows the last visit to \(p\). Thus \(s_j=3+C(q)\).

The possible scalar profiles before imposing the compulsory-label placements are
\[
(3,4,4,6),\quad(3,4,5,6),\quad(3,5,5,6),\quad(5,5,5,6).
\]
This short list follows directly from the transition table: reaching \(6\) at visit 1 or 2 prevents a third visit; failing to reach it by visit 4 forces \(s_5\ge5\), whereas visit 6 requires \(s_6=4\).

The first profile cannot accommodate three compulsory labels. Its first visit precedes every visit to \(q\), and only one emitter has reached \(q\) at its next two visits. The complete remaining possibilities are therefore
\[
(3,4,5,6),\quad(3,5,5,6),\quad(5,5,5,6).
\tag{48}
\]

In each case, two compulsory arrivals to \(pq\) precede the third visit to \(q\). Consequently, by completion of \(q\), at least two emitter frontiers have passed \(pq\).

At a large horizon, choose a prime \(q\) between half the smallest frontier and that frontier. It has completed all three visits. Thus the middle frontier is at least \(pq\), giving
\[
K_N\ge (p/2)L_N-O_p(1).
\]
The fixed prime \(p\) can be chosen arbitrarily large; its associated threshold for \(q\) is finite. This proves (47). ∎

Neither proposition identifies which of \(4,5\) is the slowest under \(W_3\) alone.

### Proposition 6 — Under \(F_6\), 4 is slow and 5 has exponent 1 [PROVED]

Assume \(\mu(6)<\infty\). Then
\[
V_N\ll\sqrt{U_N}(\log U_N)^2,
\tag{49}
\]
and
\[
\boxed{\pi(U_N+2)-O(1)\le W_N\ll U_N\log U_N}.
\tag{50}
\]
In particular,
\[
W_N=U_N^{1+o(1)},\qquad V_N=o(U_N),\qquad V_N=o(W_N).
\tag{51}
\]

**Proof.** In (48), forbidding \(6\) leaves only
\[
s=(5,5,5,6),\qquad y=(8,9,10,12).
\tag{52}
\]

Fix one sufficiently large prime \(p>2\). For every sufficiently large \(q\), two compulsory arrivals to \(pq\) precede the third visit to \(q\). Since \(2q<pq\), the corresponding two compulsory arrivals to \(2q\) also precede that third visit.

At visit \(j\) to \(2q\), the output is
\[
4+j+C(q).
\tag{53}
\]
With \(6\) forbidden and three compulsory labels, its complete scalar possibilities are
\[
C(q)=(3,3,3),\qquad y=(8,9,10),
\]
or
\[
C(q)=(0,2,2,2,3),\qquad y=(5,8,9,10,12).
\tag{54}
\]

For completeness: the first count can only be \(0\) or \(3\). Starting at \(3\) forces the first row. Starting at \(0\) makes the first visit additional; the next three counts must be \(2\), since reaching \(3\) earlier encounters forbidden output \(11\) before all compulsory labels can be placed. The final count is \(3\).

The first row contradicts the two arrivals already known to precede the third visit to \(q\). Therefore the second row always holds for sufficiently large \(q\). In particular, \(2q\) has a first visit before any visit to \(q\), and that first visit outputs \(5\).

Every sufficiently large prime at most \(U_N+2\) appears by \(N+1\), through the \(3\)-stream. Its associated output \(5\) from \(2q\) occurs earlier and by \(N\). Distinct primes give distinct such positions. This proves the lower bound in (50); (9) proves its upper bound.

The lower bound is much larger than \(\sqrt U(\log U)^2\). Therefore (45) forces \(V_N\), rather than \(W_N\), to satisfy the slow-clock bound. This proves (49)–(51). ∎

It follows that, under \(F_6\), for every fixed positive integer \(k\),
\[
A_3(kq),A_5(kq)<A_4(q)
\tag{55}
\]
for all sufficiently large primes \(q\).

The relative order of the \(3\)- and \(5\)-streams is still not determined.

## 7. Fresh predecessors and the exact terminal gap

### Proposition 7 — Freshness and rank reduction [PROVED]

After the initial terms, every occurrence of \(3\) has an odd predecessor \(x\) satisfying:

- this is the first visit to \(x\);
- no proper divisor of \(x\) greater than \(1\) has been visited.

If \(x\) is composite and \(u=C_{t-1}(3)\), where \(x=a(t)\), then
\[
P^-(x)>u+2,\qquad
x>(u+2)^{\Omega(x)}.
\tag{56}
\]

Under \(W_3\), every sufficiently late such composite \(x\) has
\[
\Omega(x)=2.
\tag{57}
\]

**Proof.** The three occurrences of \(1\) already contribute \(3\) to the eligible divisor count. An output of \(3\) permits no other contribution. This proves freshness and oddness.

The \(3\)-stream has delivered every odd prime at most \(u+2\) by position \(t\). Since \(x\) is composite, none of these prime deliveries is the current position. Thus none can divide \(x\), proving (56).

Apply (40) at horizon \(t-1\), whose maximum includes \(x\). For any fixed \(\varepsilon<2-\rho_3\), sufficiently large \(t\) gives
\[
x\le u^{1+\rho_3+\varepsilon}<u^3.
\]
Equation (56) excludes \(\Omega(x)\ge3\). ∎

This proves the requested rank reduction in \(W_3\). It does not prove the required counting contradiction.

### 7.1 Prime predecessors

In saturated \(W_3\), the bound available without further clock ordering is
\[
\#\{\text{prime predecessors of }3\text{ by }N\}
\le\pi(D_N+O(1))+O(1).
\tag{58}
\]

The request’s \(\pi(U_N+2)\) bound would follow if all sufficiently large primes first arrived through \(3\). That is not established here.

Equation (9) only makes (58) \(O(U_N)\), not \(o(U_N)\).

### 7.2 Fresh semiprimes do not necessarily supply a slow emitter

Here is an explicit labeled local history under \(W_3\):
\[
s=(0,2,4,6),\qquad y=(3,6,9,12).
\tag{59}
\]
The first visit is additional and fresh. Visits 2, 3, 4 are the compulsory arrivals from emitters \(A,B,C\), respectively. Before each, the corresponding emitter has delivered both prime divisors.

No output is \(4\) or \(5\).

Even under \(F_6\), the history
\[
s=(0,4,4,6),\qquad y=(3,8,9,12)
\tag{60}
\]
survives. One explicit ordering is
\[
\begin{aligned}
&\text{fresh visit to }pq;\\
&p_A,q_A,p_B,q_B;\\
&pq_A,pq_B;\\
&p_C,q_C,pq_C.
\end{aligned}
\tag{61}
\]
Every stream respects \(p<q<pq\), every compulsory label is used once, and every displayed output is allowed even when \(6\) is forbidden.

Under the clock separation proved for \(F_6\), one may take \(A,B\) to be \(3,5\), and \(C\) to be \(4\).

Two further fresh four-visit profiles survive \(F_6\):
\[
(0,4,5,6)\mapsto(3,8,10,12),
\]
\[
(0,5,5,6)\mapsto(3,9,10,12).
\tag{62}
\]

These are counterexamples to the proposed **local inference** that every fresh semiprime must produce \(4\), or even one of \(4,5\). They are not counterexamples to the full recurrence conjecture and do not assert global realizability.

### 7.3 What remains necessary

For this terminal method, sufficient missing estimates are
\[
\#\{\text{prime predecessors of }3\text{ by }N\}=o(U_N),
\tag{63}
\]
and
\[
\#\{\text{fresh semiprime predecessors of }3\text{ by }N\}=o(U_N).
\tag{64}
\]
Together with Proposition 7, they would give \(U_N=o(U_N)\).

Neither (63) nor (64) is proved here. The \(W_2\) assignment to occurrences of \(4\) does not establish (64), because of (60).

## 8. Why the argument does not yet extend to every \(W_r\)

There are two separate additional obstructions.

### 8.1 Unsaturated worlds

If \(c=|E|<r\), compulsory emitter arrivals occupy only \(c\) of the \(r\) available prime slots. A nonemitter arrival at a large prime need not contradict \(W_r\).

Thus the prime-avoidance step (26) is unavailable. Theorem 6.3 of the supplied notes still supplies fixed-rank bounds outside multiples of finite exceptional sets \(X_k\), but it does not provide the uniform growing-rank estimate (27) outside the fixed set \(S_E\).

No argument here proves that every \(W_r\) must be saturated.

### 8.2 The exponent can exceed 2 even under saturation

The \(W_2\) exponent cannot be retained unchanged. It depends on the complement density.

For example, the saturated candidate
\[
E=\{3,4,5,7\}
\]
has
\[
\delta_E=\frac{12}{35},
\qquad
\zeta(\rho_E)=\frac{35}{23}.
\]
Here \(\rho_E>2\), since \(\zeta(2)>35/23\). Numerically,
\[
\rho_E=2.15289474468751\ldots.
\]
The maximum estimate becomes
\[
M_N\le U_N^{3.15289474468751\ldots+o(1)},
\]
which does not exclude fresh predecessors with three prime factors.

More generally, this analytic route gives \(\rho_E<2\) exactly when
\[
\delta_E>1-\frac1{\zeta(2)}.
\tag{65}
\]

Therefore a uniform induction would need to address:

1. unused prime slots when \(c<r\);
2. higher-rank fresh predecessors when (65) fails;
3. the already unresolved terminal counting problem in saturated \(W_3\).

## 9. Line-specific assessment

| Passage | Verdict | Explanation |
|---|---|---|
| the request: “equivalently \(r+3\) occurs finitely often” | **GAP** | The cited ranked-successor argument proves only finite \(r+3\Rightarrow W_r\). The existential equivalence involving some \(r\) is correct. |
| Lines 21–23 and 46: identifying \(W_3\) with finite recurrence of \(6\) | **GAP** | Treat \(F_6\) separately. Under \(W_3\), \(6\) cannot be forbidden without another argument. |
| Lines 24–25: \(|E|\le r\) | **CORRECT** | Proposition 1. |
| Line 25: exactly \(|E|\) visits to each large prime | **CORRECT under saturation; GAP otherwise** | If \(|E|<r\), additional slots remain. |
| Lines 26–29: clock order and power savings | **PARTIALLY RESOLVED** | Equations (45), (47), and (49)–(51). Under \(F_6\), the \(5\)-clock has exponent \(1\). |
| Lines 30–31: unchanged unconditional return and occupancy arguments | **CORRECT** | Equations (14)–(20). |
| Lines 32–33: excluding nonemitter prime outputs | **CORRECT under saturation; GAP otherwise** | Compulsory visits exhaust the prime budget only in the saturated case. |
| Lines 33–34: transfer with the same \(\rho\) | **WRONG as an unchanged-exponent calculation** | The correct equation is \(\zeta(\rho_E)=1/(1-\delta_E)\). |
| Lines 35–36: freshness and roughness | **CORRECT with time indices specified** | Proposition 7. |
| Line 36: prime predecessors counted by \(\pi(U+2)\) | **GAP in \(W_3\)** | The established replacement is (58). |
| Lines 37–43: charging each fresh semiprime to a slow emitter | **WRONG as an inference from the stated local rules** | Histories (59)–(62) require no output \(4\) or \(5\). Global sparsity remains open. |
| Lines 40–41: recurring set equals the union of emitter multiples | **GAP** | The established statement is \(R\subseteq S_E\). |
| Lines 46–47: emitters \(3,4,5\) and exactly three visits to large primes | **CORRECT** | Follows from accepted recurrence of \(5\), \(|E|\le3\), and saturation. |
| ANS-043A, lines 191–251: finite return and maximal-counter bounds | **CORRECT** | The arguments are unconditional and were rederived in §3.4. |

## 10. Numerical verification and reproducibility

The real-sequence generator used the original lagged eligible-history definition. A separate literal history count was compared through source position \(2000\).

The prefix contains \(100{,}001\) terms.

| Check | Executed count |
|---|---:|
| Literal eligible-history comparisons | 1,999 |
| Inclusive recurrence identities | 99,999 |
| Occupancy inequalities | 99,999 |
| Ordered-pair injectivity checks | 99,999 |
| Consecutive-visit skip identities | 94,839 |
| Odd-prime successor identities | 18,095 |
| Successor identities at \(4\) | 548 |
| Odd prime-square successor identities | 1,394 |
| Distinct odd-semiprime successor identities | 18,427 |
| Fresh-predecessor checks for outputs \(3\) | 669 |
| Exact set-arrival identities | 20 |
| Divisor-closed averaging inequalities | 756,600 |
| Finite return inequalities | 176,208 |
| Return-corollary checks satisfying its finite hypothesis | 2 |
| Two-step harmonic inequalities | 5 |
| Maximum reachability checks | 5 |

Harmonic inequality checks used exact rational arithmetic. All assertions passed.

The five snapshot horizons were \(100,1000,5000,20000,100000\). Averaging and return checks used the divisor-closed sets \(\{\Omega\le K\}\) for \(K=0,1,2,3,4,8\).

Selected measurements:

| \(N\) | \(U\) | \(V\) | \(C_N(5)\) | \(M_N\) | \(J_N\) | \(H_N\), approximately |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 9 | 10 | 7 | 44 | 10 | 17.528679 |
| 1,000 | 33 | 27 | 26 | 247 | 33 | 68.135932 |
| 5,000 | 97 | 78 | 70 | 846 | 97 | 200.064290 |
| 20,000 | 233 | 187 | 171 | 2,703 | 233 | 495.004677 |
| 100,000 | 669 | 548 | 498 | 9,715 | 669 | 1,481.308206 |

All 669 observed predecessors of \(3\) were primes. Thus this prefix gives no nonvacuous numerical test of the composite roughness bound (56). It also does not test an eventual \(W_3\) regime.

The local enumerations contained:

- 25 square profiles under the \(W_3\) local rules;
- 78 distinct-prime-product profiles;
- respectively 6 and 24 after additionally forbidding \(6\);
- 2 profiles for \(2p\) when \(6\) is forbidden.

The two enumeration procedures agreed exactly.

Reproducible files:

- `sanity_checks.py`
- `sanity_results.json`
- `local_tables.py`
- `local_tables.json`
- `constants.json`

## 11. Search record and final status

The prescribed clock command returned **2026-12-06 12:33:58 JST**, **12:37:36 JST**, and **12:41:31 JST** during this work.

The external search covered:

- `OEIS A384336`;
- `"A384336" site:arxiv.org`;
- `"A384336" site:github.com/the-omega-institute/trureturing`;
- `"A384336" site:github.com/lefttosolve2/open-math-agents/pull`.

The retrieved [OEIS entry](https://oeis.org/A384336) states the defining recurrence and the full recurrence conjecture. The retrieved [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) states the target \(\forall m\ge3,\ \{i:a(i)=m\}\) infinite. These limited searches found no relevant additional proof; they are not an exhaustive prior-work determination. No novelty claim is made.


**Established here:** the saturated-world analytic extension, the \(W_3\) subcubic maximum bound, the rank-two reduction for fresh composite predecessors of \(3\), the local classifications and obstructions, and the clock bounds above.

**Still unresolved:** exclusion of \(W_3\), including its stronger finite-\(6\) branch, and the full conjecture. Taking the accepted input theorem as given, the unconditional recurrence range remains exactly the established range \(3\le m\le5\); this answer does not extend it.