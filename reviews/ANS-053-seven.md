> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). **Not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

UNRESOLVED

## Executive summary

- I do not prove that \(7\) occurs infinitely often. The accepted recurrence range remains \(3,4,5,6\).
- **PROVED:** the analytic exponent is subcubic for a fourth emitter \(e\) exactly when the admissible \(e\) is odd and \(e\ge53\), or even and \(e\ge34\).
- The complete list of admissible fourth emitters for which this exponent is **not** subcubic is
  \[
  11,13,14,17,19,22,23,26,29,31,37,41,43,47,49.
  \]
- **GAP in the proposed application of T1:** ANS-047 proves its analytic theorem under saturation. The case \(E=\{3,4,5\}\) under \(F_7\) is not saturated. The exponent \(2.977375\ldots\) cannot presently be asserted for that case.
- **PROVED by combining T1 and T2:** if \(E=\{3,4,5,e\}\) with \(e\ge19\), then
  \[
  \boxed{\min_{d\in E}C_N(d)
  =O\!\left((\log U_N)^2\log\log U_N\right).}
  \]
  This improves the previous \(O(\sqrt U(\log U)^2)\) bound, but does not contradict recurrence.
- **PROVED:** the proposed finite-horizon accounting needs two correction terms: primes first delivered ahead of every emitter frontier, and extra prime arrivals awaiting their remaining compulsory deliveries.
- In particular, “nonemitter prime outputs \(\le C_N(6)\)” is not a valid finite-horizon inference. Its corrected version does not close the argument.
- **PROVED about the local model:** fresh products can have outputs \(3,6,9,12\) with three emitters, or \(3,6,9,12,15\) with four. These histories do not charge the slow \(4\)- or \(5\)-clock.
- **NUMERICAL:** 59 projected-history parameter rows were checked by two enumeration procedures; all survived. Additional joint \(q,pq,p^2q\) searches also survived.
- **NUMERICAL:** an independent prefix through position \(100{,}001\) passed the unconditional checks reported below.

**Choice of approach — three lines.**  
I began with the saturated fourth-emitter case, where both toolkits legitimately apply.  
The density calculation and fresh-product histories prevented a direct terminal count, so I switched to counting completed primes against a later second-clock horizon.  
That gives the polylogarithmic slow-clock theorem above; I then audited the three-emitter accounting and identified the remaining missing estimates.

## 1. Definitions and hypotheses

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}\quad(t\ge2),
\]
the defining recurrence of [OEIS A384336](https://oeis.org/A384336).

Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),\qquad
P_N(x)=F_N(x)-C_N(x),
\]
and
\[
U_N=C_N(3),\quad V_N=C_N(4),\quad
Z_N=C_N(5),\quad Y_N=C_N(6),\quad
M_N=\max_{t\le N}a(t).
\]
Thus
\[
a(t+1)=F_t(a(t))-1. \tag{1}
\]

The accepted inputs are that \(C_N(1)=3\), \(C_N(2)=2\) for \(N\ge5\), and that \(3,4,5,6\) recur. I did not rerun their Lean proofs.

Assume throughout the conditional arguments that
\[
F_7:\quad \mu(7):=\lim_N C_N(7)<\infty.
\]

An **emitter** is a recurring value with no recurring proper divisor. Let \(E\) be the emitter set and
\[
S_E=\bigcup_{e\in E}e\mathbb N.
\]

### Proposition 1. Emitter structure — PROVED

Under \(F_7\), either
\[
E=\{3,4,5\}
\quad\text{or}\quad
E=\{3,4,5,e\},
\]
where
\[
e\ge11,\qquad 3\nmid e,\quad4\nmid e,\quad5\nmid e.
\]
Every fixed value outside \(S_E\) occurs finitely often. Every sufficiently large prime has three or four visits; with four emitters it has exactly four.

**Proof.** After an emitter’s proper-divisor counts stabilize, its successive outputs are consecutive and unbounded. It therefore delivers every sufficiently large integer once.

The \(j\)-th visit to an odd prime outputs \(j+2\). A fifth visit supplies a \(7\), so only finitely many primes can have five visits. Five emitters would contradict this cap through their compulsory deliveries. The recurring values \(3,4,5\) are emitters, whereas \(6\) has the recurring proper divisor \(3\). Any further emitter must exceed \(7\) and cannot be divisible by \(3,4,5\), giving the stated restrictions.

Finally, every recurring integer has a divisor minimal among its recurring divisors; that divisor is an emitter. Thus recurrence implies membership in \(S_E\). ∎

All asymptotic assertions below mean: **for each fixed hypothetical world satisfying the stated hypotheses, there are constants and a threshold such that the assertion holds at every later horizon.**

## 2. The density and exponent for every admissible fourth emitter

### Proposition 2. Exact density — PROVED

For \(E_0=\{3,4,5\}\),
\[
\delta_0:=\operatorname{dens}(\mathbb N\setminus S_{E_0})=\frac25.
\]

For an admissible fourth emitter,
\[
\boxed{
\delta_e=
\begin{cases}
\displaystyle \frac25-\frac{2}{5e},&e\text{ odd},\\[6pt]
\displaystyle \frac25-\frac{4}{15e},&e\text{ even}.
\end{cases}} \tag{2}
\]

**Proof.** Avoiding multiples of \(3,4,5\) has density
\[
\left(1-\frac13\right)\left(1-\frac14\right)
\left(1-\frac15\right)=\frac25.
\]

If \(e\) is odd, admissibility gives \(\gcd(e,60)=1\). Among multiples \(ek\), the proportion avoiding \(3,4,5\) is \(2/5\), so the additional removed density is \(2/(5e)\).

If \(e\) is even, admissibility gives \(v_2(e)=1\) and \(\gcd(e,15)=1\). Now \(ek\) avoids \(4\) precisely when \(k\) is odd. The required proportion of \(k\) is
\[
\frac12\cdot\frac23\cdot\frac45=\frac4{15}.
\]
This removes \(4/(15e)\). ∎

Define \(\rho_e>1\) by
\[
\zeta(\rho_e)=\frac1{1-\delta_e}. \tag{3}
\]
Since \(\zeta\) strictly decreases,
\[
1+\rho_e<3
\iff
\delta_e>1-\frac1{\zeta(2)}. \tag{4}
\]

### Corollary 3. Complete subcubic classification — PROVED

Among admissible fourth emitters,
\[
\boxed{
1+\rho_e<3
\iff
\bigl(e\text{ odd and }e\ge53\bigr)
\ \text{or}\
\bigl(e\text{ even and }e\ge34\bigr).
} \tag{5}
\]

The non-subcubic cases are exactly
\[
\boxed{11,13,14,17,19,22,23,26,29,31,37,41,43,47,49.} \tag{6}
\]

**Exact verification of the thresholds.** Put
\[
S_{1000}=\sum_{n=1}^{1000}\frac1{n^2}.
\]
Integral comparison gives
\[
S_{1000}+\frac1{1001}<\zeta(2)
<S_{1000}+\frac1{1000}.
\]
Rational comparisons with these bounds establish
\[
\frac1{\frac35+\frac{2}{5\cdot50}}
<\zeta(2)<
\frac1{\frac35+\frac{2}{5\cdot51}},
\]
and
\[
\frac1{\frac35+\frac{4}{15\cdot33}}
<\zeta(2)<
\frac1{\frac35+\frac{4}{15\cdot34}}.
\]
Monotonicity in \(e\), followed by the admissibility restrictions, proves (5)–(6). These comparisons were also executed using exact rational arithmetic.

The following exponent evaluations are **numerical**, not the justification of the strict inequalities.

| Fourth emitter \(e\) | \(\delta_e\) | \(1+\rho_e\), approximately |
|---:|---:|---:|
| 11 | \(4/11\) | 3.085551302 |
| 13 | \(24/65\) | 3.068146931 |
| 14 | \(8/21\) | 3.032610150 |
| 17 | \(32/85\) | 3.046052658 |
| 19 | \(36/95\) | 3.038602093 |
| 22 | \(64/165\) | 3.012176864 |
| 23 | \(44/115\) | 3.027686624 |
| 26 | \(76/195\) | 3.006744771 |
| 29 | \(56/145\) | 3.017071733 |
| 31 | \(12/31\) | 3.014463477 |
| 34 | \(20/51\) | 2.999757703 |
| 37 | \(72/185\) | 3.008356697 |
| 41 | \(16/41\) | 3.005292290 |
| 43 | \(84/215\) | 3.003976712 |
| 47 | \(92/235\) | 3.001685507 |
| 49 | \(96/245\) | 3.000681807 |
| 53 | \(104/265\) | 2.998904088 |

Thus the favorable direction is **larger fourth emitters**, with a separate parity correction.

## 3. What T1 proves, and where saturation is required

### Proposition 4. Saturated analytic bound — CORRECT under four emitters

Under \(F_7\) and \(|E|=4\), for every \(\varepsilon>0\) there is \(N_\varepsilon\) such that
\[
\boxed{M_N\le U_N^{1+\rho_E+\varepsilon}
\qquad(N\ge N_\varepsilon).} \tag{7}
\]

Here is the chain, including the hypothesis needed at its entrance.

1. **Prime avoidance.** The four compulsory emitter deliveries exhaust every sufficiently large prime’s four visits. Therefore no nonemitter outputs such a prime.

2. **Uniform growing-rank bounds outside \(S_E\).** Crossing prime counter levels gives, for \(x\notin E\),
   \[
   C_N(x)\ll_E(P_N(x)+1)\log(P_N(x)+2).
   \]
   Because the complement of \(S_E\) is divisor-closed, induction on \(\Omega(x)\) gives
   \[
   \sup_{\substack{x\notin S_E\\\Omega(x)\le k}}\sup_N F_N(x)
   \le \exp(O_E((k+1)^2)). \tag{8}
   \]
   Indeed, proper-divisor counts at rank \(k\) are at most \(2^k\) times the preceding bound, and prime inversion increases its logarithm by \(O_E(k+\log\log L)\).

3. **Unconditional occupancy estimate.** The counter argument
   \[
   \pi(F_N(x)-1)\le P_N(x)+U_N+3 \tag{9}
   \]
   yields
   \[
   C_N(x)\ll\log(N+3)\bigl(P_N(x)+U_N+1\bigr).
   \]
   Divisor recursion consequently gives
   \[
   A_N(Q):=\sum_{x\le Q}C_N(x)
   \le (U_N+1)\exp\!\bigl(O((1+\log Q)\log\log(N+3))\bigr).
   \]
   Taking \(k=\lceil20\log\log N\rceil\) in (8), occurrences of outside-\(S_E\), rank-\(\le k\) values have bounded successors. Their distinct successor positions imply that their number is
   \[
   (U_N+1)N^{o(1)}. \tag{10}
   \]

4. **Crossing.** The elementary rank tail
   \[
   \#\{n\le X:\Omega(n)>k\}
   \ll X(3/2)^{-k}(\log(N+3))^5,\qquad X\le N,
   \]
   and periodicity of \(S_E\) imply, for every fixed \(\delta<\delta_E\),
   \[
   C_N(x)\le \kappa P_N(x)+B_N,\qquad
   \kappa=\frac{1-\delta}{\delta},\qquad
   B_N\le(U_N+1)N^{o(1)}. \tag{11}
   \]
   To see this, outputs of a fixed source are distinct counter levels. The proportion outside the low-rank complement is at most \(1-\delta\), up to a constant; outputs inside it are bounded by (10). Rearrangement gives (11).

5. **Envelope and transfer.** The majorant
   \[
   W(n)=1+\kappa\sum_{\substack{d\mid n\\d<n}}W(d)
   \]
   satisfies
   \[
   C_N(n)\le B_NW(n),\qquad
   \sum_n\frac{W(n)}{n^s}
   =\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
   \]
   For any fixed \(s>\rho_E\), choose \(\delta\) sufficiently close to \(\delta_E\) so that this converges.

   The weighted extraction in note 13 gives
   \[
   H_N:=\sum_x\frac{C_N(x)}x
   \le 2\sum_x\frac{r_N(x)}x+O(\log N),
   \]
   where \(r_N(x)\) counts source events whose successor has rank \(O(\log\log N)\). Their second successors are at most
   \[
   Q_N=(U_N+1)N^{o(1)}
   \]
   by (11) and divisor induction. Splitting the weighted sum at \(Q_N\) and using the convergent Dirichlet majorant gives
   \[
   H_N\le(U_N+1)^sN^{o(1)}. \tag{12}
   \]

6. **Return.** For
   \[
   G_N=\left\{x:\Omega(x)\le
   \left\lceil10\frac{\log N}{\log\log N}\right\rceil\right\},
   \]
   the same majorant gives
   \[
   H_{G_N}\le(U_N+1)N^{o(1)}.
   \]
   The rank-tail bound and \(T_N:=\max_{x\le N}\tau(x)=N^{o(1)}\) meet the unconditional return lemma’s hypothesis. Hence
   \[
   M_N\le16T_N^2H_{G_N}H_N
   \le(U_N+1)^{1+s}N^{o(1)}. \tag{13}
   \]
   Since \(N\le M_NH_N\),
   \[
   N\le(U_N+1)^{1+2s}N^{o(1)}.
   \]
   Thus \(\log N=O_{E,s}(\log U_N)\), permitting replacement of \(N^{o(1)}\) by \(U_N^{o(1)}\). Choosing fixed \(s>\rho_E\) arbitrarily close to \(\rho_E\) proves (7).

This is the saturated chain of ANS-047, lines 356–538, with the return-based bootstrap from note 13.

### The three-emitter gap

For \(E=\{3,4,5\}\), the density calculation still gives
\[
\zeta(\rho_0)=\frac53,\qquad
1+\rho_0=2.977375433\ldots.
\]
But this is **not yet an established maximum exponent under \(F_7\)**.

The failing step is item 1 above. A nonemitter can supply the fourth arrival of a large prime. Consequently (8), with its quantitative dependence on growing rank, has not been justified.

This limitation is explicit in ANS-047:

- lines 360–361 assume \(W_r\) **and** \(|E|=r\);
- lines 409–415 use saturation for prime avoidance;
- lines 934–940 identify the unsaturated obstruction.

### Corollary 5. Fresh-predecessor rank reduction — PROVED in the stated four-emitter cases

At every sufficiently late occurrence \(a(t+1)=3\), its predecessor \(x=a(t)\) is fresh and has no previously visited proper divisor greater than \(1\).

If \(x\) is composite and \(u=C_{t-1}(3)\), every prime factor of \(x\) exceeds \(u+2\), so
\[
x\ge(u+3)^{\Omega(x)}. \tag{14}
\]

**Proof.** Equation (1) gives \(F_t(x)=4\). The three \(1\)'s and the current visit to \(x\) already account for all four contributions. This proves freshness and excludes every previously visited proper divisor \(>1\). The \(3\)-stream has delivered every odd prime at most \(u+2\); none can divide composite \(x\). The prime \(2\) was visited initially. ∎

Combining (14) with (7):

- in precisely the cases (5), every sufficiently late composite predecessor of \(3\) has \(\Omega(x)=2\);
- for **every** admissible fourth emitter, it has \(\Omega(x)\le3\).

For the second assertion, \(\delta_e\ge4/11\), while
\[
\zeta(3)<1+\int_1^\infty x^{-3}\,dx=\frac32<\frac{11}{7}.
\]
Thus \(\rho_e<3\), and (7) is eventually subquartic.

Neither assertion currently follows from this chain in the three-emitter case.

## 4. Exact finite-horizon accounting

### 4.1 Prime predecessors of \(3\)

Fix a sufficiently large prime threshold \(P\). At an arrival horizon \(H\), let \(d_H\) be the largest emitter output frontier from source positions through \(H-1\).

In the three-emitter case,
\[
d_H=\max\bigl(C_{H-1}(3)+2,\ C_{H-1}(4)+4,\
C_{H-1}(5)+2\bigr).
\]

Define
\[
A_H=\#\{p>d_H:p\ge P,\ p\text{ prime},\ C_H(p)>0\}.
\]
Then, for every sufficiently large \(H\),
\[
\boxed{
\#\{p\ge P:C_H(p)>0\}
=\pi(d_H)-\pi(P-1)+A_H.
} \tag{15}
\]

**Proof.** Every prime in \([P,d_H]\) has an emitter delivery by \(H\). Every visited prime above \(d_H\) is counted by \(A_H\). These are disjoint and exhaustive. ∎

With four emitters, saturation gives \(A_H=0\). With three emitters, \(A_H\) need not vanish.

Let \(S_{2,N}\) count fresh composite predecessors of \(3\) of rank two, and let \(S_{\ge3,N}\) count those of higher rank. Applying (15) at \(H=N-1\) gives, in the three-emitter case,
\[
\boxed{
U_N=\pi(c_1(N))+A_{N-1}+S_{2,N}+S_{\ge3,N}+O(1),
} \tag{16}
\]
where \(c_1(N)\) is the largest emitter count. Replacing frontiers by counts changes \(\pi\) by only \(O(1)\).

Thus even an additional subcubic theorem would not justify
\[
S_{2,N}=U_N-\pi(c_1(N))+O(1)
\]
without controlling \(A_{N-1}\).

In the saturated subcubic fourth-emitter cases, that identity **does** hold.

### 4.2 Extra arrivals versus fourth visits

Now suppose \(E=\{3,4,5\}\). For \(p\ge P\), let

- \(m_H(p)\): compulsory emitter arrivals by \(H\);
- \(g_H(p)\): nonemitter arrivals by \(H\).

Under \(F_7\),
\[
g_H(p)\in\{0,1\},\qquad C_H(p)=m_H(p)+g_H(p).
\]

Define
\[
X_H=\sum_{p\ge P}g_H(p),
\]
\[
Q_4(H)=\#\{p\ge P:C_H(p)=4\},
\]
and the pending-arrival count
\[
D_H=\#\{p\ge P:g_H(p)=1,\ m_H(p)<3\}.
\]
Then
\[
\boxed{X_H=Q_4(H)+D_H.} \tag{17}
\]

This is an exact partition: an extra arrival has either already joined all three compulsory arrivals, or it has not.

Let \(R_6(H)\) count occurrences of \(6\) through \(H+1\) not supplied by fourth visits to primes \(\ge P\). Then
\[
\boxed{Y_{H+1}=Q_4(H)+R_6(H).} \tag{18}
\]
Consequently,
\[
\boxed{X_H=Y_{H+1}-R_6(H)+D_H.} \tag{19}
\]

The lifetime correspondence is valid: each large prime of multiplicity four has exactly one nonemitter arrival. But that arrival can be its **first** visit, with its fourth visit arbitrarily later as far as these local rules establish. It cannot be charged to a \(6\) at the same horizon.

### 4.3 The proposed self-referential \(6\)-budget

At its \(j\)-th visit, \(6\) outputs
\[
4+j+U_t.
\]
At source horizon \(N\),
\[
F_N(6)-1=4+U_N+Y_N.
\]
Prime crossing therefore gives
\[
\pi(4+U_N+Y_N)
\le 5+U_N+\pi(P-1)+X_{N+1}. \tag{20}
\]
Using (19), the exact resulting system is
\[
\boxed{
\pi(4+U_N+Y_N)
\le 5+U_N+\pi(P-1)
+Y_{N+2}-R_6(N+1)+D_{N+1}.
} \tag{21}
\]

Dropping the negative term produces no useful restriction: already
\[
\pi(4+U_N+Y_N)\le U_N+Y_N+3,
\]
whereas the resulting right side of (21) is larger.

A useful, but insufficient, bound comes instead from distinctness of the primes receiving extra arrivals:
\[
X_{N+1}\le\#\{p\ge P:C_{N+1}(p)>0\}\le U_{N+2}.
\]
Prime inversion in (20) gives
\[
\boxed{Y_N=O(U_N\log U_N).} \tag{22}
\]

This solves the displayed budget system to the extent justified by its available inequalities. It does not yield a contradiction.

## 5. Fresh-semiprime histories and their budgets

### 5.1 Enumeration rules

For distinct large primes \(p,q\), write
\[
s_j=C(p)+C(q)
\]
at the \(j\)-th visit to \(pq\). Its output is
\[
y_j=2+j+s_j. \tag{23}
\]

The finite model imposes:

1. \(s_j\) is nondecreasing, with \(0\le s_j\le R=\mu(p)+\mu(q)\).
2. A fresh first visit has \(s_1=0\).
3. All outputs belong to \(S_E\), with \(7\) forbidden.
4. There must be \(h=|E|\) distinct compulsory own visits.
5. The \(k\)-th selected compulsory visit requires \(s_j\ge2k\), since its emitter has already delivered both prime factors.

For a square \(q^2\), the correct formula is instead
\[
y_j=2+j+C(q), \tag{24}
\]
and the compulsory threshold is \(C(q)\ge k\). The prime divisor is counted once, not twice.

For \(2q\), the baseline \(2\) in (24) becomes \(4\). For completed fixed \(p\), it becomes \(2+\mu(p)\).

The model is finite. If \(B\) is the \((R+1)\)-st forbidden output above the baseline \(b\), no output can reach \(B\): the at most \(R\) variable proper-divisor events cannot skip all \(R+1\) forbidden levels.

Only finitely many forbidden values are used in each row. Choose a time after their last occurrences, then choose the parameter primes beyond the finite initial segment. This does **not** assume that the entire sequence tail lies in \(S_E\).

These are projected histories, not asserted trajectories of the complete recurrence.

### 5.2 Enumeration results — NUMERICAL

Let
\[
T=\{4,5,6,8,9,10,12\}.
\]

| Emitters / fourth emitter | \(R\) | All product profiles | Fresh profiles | Minimum number of outputs in \(T\) |
|---|---:|---:|---:|---:|
| \(\{3,4,5\}\) | 6 | 78 | 50 | 3 |
| \(\{3,4,5\}\) | 7 | 261 | 171 | 3 |
| \(\{3,4,5\}\) | 8 | 644 | 420 | 3 |
| \(e=11\) | 8 | 1,397 | 992 | 2 |
| \(e=13\) | 8 | 983 | 627 | 2 |
| \(e=14\) | 8 | 949 | 586 | 2 |
| \(e=17\) | 8 | 1,005 | 661 | 3 |
| \(e=19\) | 8 | 815 | 576 | 3 |
| \(e=22\) | 8 | 376 | 267 | 3 |
| \(e=23\) | 8 | 312 | 214 | 3 |
| \(e=26\) | 8 | 273 | 178 | 3 |
| Any admissible \(e\ge29\) | 8 | 270 | 175 | 3 |

In **every row**, each individual member of \(T\) has minimum multiplicity zero among the fresh profiles. The minimum number of outputs in \(\{4,5,6\}\) is also zero.

The reduction \(e\ge29\) is exhaustive for these product tables: the first nine forbidden core levels are
\[
7,11,13,14,17,19,22,23,26,
\]
and there are at most eight variable proper-divisor events.

For completeness, the square counts were:

| Emitters / fourth emitter | \(\mu(q)\) | All square profiles | Fresh square profiles |
|---|---:|---:|---:|
| \(\{3,4,5\}\) | 3 | 25 | 14 |
| \(\{3,4,5\}\) | 4 | 64 | 33 |
| \(e=11\) | 4 | 78 | 38 |
| \(e=13\) | 4 | 54 | 34 |
| \(e=14\) | 4 | 43 | 28 |
| \(e=17\) | 4 | 22 | 10 |
| \(e=19,22,23,26\), or \(e\ge29\) | 4 | 20 | 8 |

Depth-first generation and breadth-first expansion agreed on all 59 parameter rows, comprising 12,826 row-profile entries. This total includes overlap between unrestricted and fresh-only rows.

### 5.3 Explicit surviving histories — PROVED about the local model

With three emitters and three visits per prime,
\[
s=(0,2,4,6),\qquad y=(3,6,9,12). \tag{25}
\]
With four emitters,
\[
s=(0,2,4,6,8),\qquad y=(3,6,9,12,15). \tag{26}
\]

For either history, first visit \(pq\) freshly. Then, for each emitter label \(i\), perform
\[
p_i,\quad q_i,\quad(pq)_i.
\]
This respects every compulsory stream order \(p<q<pq\). All displayed outputs belong to \(3\mathbb N\), and none is \(7\).

Thus fresh products need not produce \(4,5,8,\) or \(10\). The fourth-emitter history works for every admissible \(e\).

There is also a separate horizon issue. If a fresh product appears by \(N\), its compulsory future arrivals need not have occurred by \(N\). A lifetime output budget cannot automatically be charged to \(C_N(4),\ldots,C_N(12)\).

For example, the enumerated lower bound of three outputs in \(T\) can be charged at \(N\) to fresh products whose compulsory arrivals have all occurred by \(N-1\). No comparison showing that these constitute most fresh products seen by \(N\) has been established.

## 6. Combining T1 and T2: a polylogarithmic slow-clock bound

This section supplies the stronger conditional result announced in the summary.

### Lemma 6. Forced completed-prime history — PROVED

Assume
\[
E=\{3,4,5,e\},\qquad e\ge19.
\]
There are fixed cutoffs such that, whenever \(p,q\) are sufficiently large distinct primes and all visits to \(p\) precede every visit to \(pq\), the complete \(pq\) history is
\[
\boxed{
C(q)=(1,1,1,2,4,4),\qquad
y=(8,9,10,12,15,16).
} \tag{27}
\]
In particular, \(pq\) produces each of \(8,9,10\) before the second visit to \(q\).

**Proof.** The values
\[
7,11,13,14,17
\]
are outside \(S_E\), hence finite. Work after their last occurrences.

Since \(\mu(p)=4\), the \(j\)-th output of \(pq\) is
\[
6+j+c_j,\qquad 0\le c_j\le4.
\]
There are four compulsory product arrivals.

The five forbidden levels \(7,11,13,14,17\) cannot all be skipped with only four increments of \(c_j\). Hence every own output is below \(17\).

A visit with \(c_j=4\) can therefore occur only at \(j=2,5,6\): the corresponding output is \(j+10\). Reaching \(c=4\) at \(j=2\) prevents a third visit, whose output would be \(13\), and cannot accommodate four compulsory arrivals.

Before reaching \(c=4\), a visit with \(c=3\) could occur only at \(j=1\) or \(j=3\). Starting with \(c_1=3\) permits at most two visits; reaching \(c_3=3\) permits no fourth visit. Neither accommodates four compulsory arrivals.

Thus the third and fourth compulsory labels must both occur with \(c=4\), at visits \(5,6\). The preceding counts are at most two. At visit \(4\), only \(c_4=2\) avoids \(11\); at visit \(3\), only \(c_3=1\) avoids \(11\); monotonicity and the forbidden first output \(7\) force \(c_1=c_2=1\).

This proves (27). A seventh visit would output \(17\), so the history ends there. Its first three visits have \(C(q)=1\), proving the chronological assertion. ∎

### Lemma 7. Saturated small-source bounds — PROVED

In the four-emitter case,
\[
C_N(8)\ll_E(V_N+1)\log(V_N+2), \tag{28}
\]
\[
C_N(10)\ll_E(Z_N+1)\log(Z_N+2). \tag{29}
\]

**Proof.** Neither \(8\) nor \(10\) is an emitter. Saturation bounds their prime outputs by a fixed constant. Their proper-divisor counters are respectively \(5+V_N\) and \(5+Z_N\). Crossing prime levels and applying prime inversion gives (28)–(29). ∎

### Theorem 8. Completed-prime and slow-clock bounds — PROVED

Assume \(F_7\) and \(E=\{3,4,5,e\}\), \(e\ge19\). Fix a sufficiently large \(P\), and define
\[
B(n)=\#\{p\ge P:p\text{ prime and its entire lifetime finishes by }n\}.
\]
Then
\[
\boxed{B(n)=O_E((\log M_n)^2).} \tag{30}
\]
Consequently,
\[
\boxed{
\min_{d\in E}C_n(d)
=O_E\!\left((\log U_n)^2\log\log U_n\right).
} \tag{31}
\]

**Proof.** Sort the emitter counts as
\[
c_1(N)\ge c_2(N)\ge c_3(N)\ge c_4(N).
\]

Fix a sufficiently large \(n\), and put \(M=M_n\). Every prime counted by \(B(n)\) is at most \(M\).

At large horizons \(c_2(n)\le M_n\): among two emitters attaining the two largest counts, at least one has its latest source position before \(n\), and its corresponding output is visible by \(n\) and is at least its own count.

Every emitter recurs, so \(c_2(N)\to\infty\). Moreover, this integer order statistic increases by at most one at a step. Choose the first later horizon \(N\) such that
\[
c_2(N)=M^2. \tag{32}
\]

Every sufficiently large prime
\[
M<q\le M^2
\]
has received at least two emitter deliveries by \(N-1\). This is the usual two-position endpoint argument: after stabilization, an emitter’s output at inclusive count \(j\) is \(j+b_d\), with \(b_d\ge2\).

For each such \(q\) and every \(p\) counted by \(B(n)\):

- \(p\)'s lifetime finishes by \(n\);
- \(pq>M_n\), so no visit to \(pq\) occurs by \(n\);
- Lemma 6 applies;
- its outputs \(8,9,10\) occur before the second visit to \(q\), hence by \(N\).

The products are distinct because \(p\le M<q\). Their corresponding output positions are distinct. Therefore
\[
B(n)\bigl(\pi(M^2)-\pi(M)\bigr)
\le \min\{C_N(8),C_N(10)\}. \tag{33}
\]

Since
\[
\min(V_N,Z_N)\le c_2(N)=M^2,
\]
Lemmas 7 and monotonicity of \(x\log x\) bound the right side by
\[
O_E(M^2\log M).
\]
Elementary prime bounds give
\[
\pi(M^2)-\pi(M)\gg \frac{M^2}{\log M}.
\]
Division proves (30).

Put \(L_n=\min_{d\in E}C_n(d)\). Every sufficiently large prime up to \(L_n\) has received all four compulsory arrivals by \(n-1\); these are its entire lifetime. Thus
\[
\pi(L_n)-O_E(1)\le B(n).
\]
Prime inversion and (30) give
\[
L_n=O_E\!\left((\log M_n)^2\log\log M_n\right). \tag{34}
\]

Finally, the saturated analytic estimate (7) implies
\[
\log M_n=O_E(\log U_n).
\]
Substitution in (34) proves (31). ∎

This is a genuine combination of the two toolkits. It applies to every admissible \(e\ge19\), including the cases whose analytic exponent exceeds three.

It does **not** cover \(e=11,13,14,17\), where (27) is not the unique local history. Nor does (31) itself contradict recurrence: a clock can diverge while remaining below this polylogarithmic bound.

### Additional adjoining-prime search

I also searched the joint \(q,pq,p^2q\) model after all visits to fixed \(p,p^2\) have finished.

For the core-restricted four-emitter square tables, the possible lengths are
\[
\mu(p^2)\in\{4,6,10\}.
\]
The \(j\)-th \(p^2q\) output is
\[
6+\mu(p^2)+j+C(q)+C(pq).
\]

For each of these three lengths, a labeled joint history survived, even with outputs restricted to \(3\mathbb N\cup4\mathbb N\cup5\mathbb N\). The respective \(p^2q\) histories had 12, 13, and 14 visits. Every compulsory label followed the same label at its proper divisor. The explicit histories and direct replays are saved in `joint_results.json`.

This search supplies additional local witnesses, not an exhaustive global analysis of adjoining arbitrary factors.

## 7. Why the remaining budget inequalities still do not contradict one another

The ordered-clock inequalities are
\[
C_N(k+2)\ge\pi(c_k(N))-O_E(1),\qquad 1\le k\le |E|. \tag{35}
\]
For collections consisting only of odd-prime sources and \(4\), the explicit constant \(-2\) is valid. A general composite emitter requires the world-dependent startup correction.

The completed-prime argument of ANS-051 also remains valid:
\[
\binom{B_N}{2}
\le U_N+V_N+Z_N+Y_N+C_N(8)+C_N(9)+C_N(10), \tag{36}
\]
where \(B_N\) counts prime lifetimes completed by \(N-1\).

For clarity, its key step is that the first visit to \(pq\) must precede joint lifetime completion. Otherwise the first compulsory outputs include forbidden \(11\) in the three-emitter case, or a forbidden member of \(\{11,13\}\) in the four-emitter case. Its first output therefore lies in
\[
\{3,4,5,6,8,9,10\},
\]
and distinct products give distinct successor positions.

Even adding the subcubic rank reduction and the stronger bound (31) does not make the displayed scalar budgets contradictory.

For example, consider the following **formal asymptotic assignment**, not a sequence construction, in a saturated subcubic case such as \(e=53\):
\[
U=X,\quad V=X^{3/4},\quad
Z=\frac{X^{3/4}}{\log X},\quad
C(e)=\log\log X,
\]
\[
Y=C(9)=C(12)=C(15)=X,\qquad
C(8)=C(10)=X^{3/4}.
\]

This is compatible with:

- the ordered-clock lower bounds;
- the slow-clock bounds (31) and (36);
- the saturated crossing upper bounds for \(6,8,9,10,12,15\);
- a population of order \(X\) fresh products using history (26), whose later outputs charge \(6,9,12,15\).

For instance,
\[
C(10)=X^{3/4}
=O\bigl(Z\log Z\bigr),
\]
and the compulsory fresh-product outputs require no occurrences of \(4,5,8,10\).

This establishes only that these **scalar inequalities and the displayed local histories** do not provide the missing contradiction. It does not establish compatibility with all chronological constraints of the actual recurrence.

The remaining issues are substantive:

1. In the three-emitter case, justify a quantitative replacement for saturation in T1.
2. Control extra first arrivals ahead of the emitter frontiers.
3. Relate fresh products already seen to their later compulsory-output budgets.
4. In the fourth-emitter case, turn a very slow but divergent clock into an impossibility, or obtain an incompatible lower bound.

## 8. Numerical checks and reproducibility

The generator used the original eligible-history definition
\[
a(t+1)=\sum_{j<t}\mathbf1_{a(j)\mid a(t)}.
\]
A divisor-count implementation was independently compared with literal history counting through source position \(2000\).

The generated prefix contains \(100{,}001\) terms.

| Executed check | Count |
|---|---:|
| Literal eligible-history comparisons | 1,999 |
| Odd-prime successor identities | 18,095 |
| Fresh-predecessor checks for outputs \(3\) | 669 |
| Successor identities at \(6\) | 484 |
| Ordered-clock inequalities for sources \(3,4,5,11\) | 399,976 |
| Unconditional prime-crossing inequalities | 126,100 |
| General extra-arrival accounting identities | 5 |
| First-prime/frontier accounting identities | 5 |

All assertions passed.

Prime crossing was checked for every \(1\le x\le N\) at
\[
N=100,\ 1000,\ 5000,\ 20000,\ 100000.
\]

| \(N\) | \(U_N\) | \(V_N\) | \(Z_N\) | \(Y_N\) | \(M_N\) |
|---:|---:|---:|---:|---:|---:|
| 100 | 9 | 10 | 7 | 8 | 44 |
| 1,000 | 33 | 27 | 26 | 25 | 247 |
| 5,000 | 97 | 78 | 70 | 69 | 846 |
| 20,000 | 233 | 187 | 171 | 172 | 2,703 |
| 100,000 | 669 | 548 | 498 | 484 | 9,715 |

All 669 observed predecessors of \(3\) were prime. Thus this prefix gives no nonvacuous numerical test of a fresh composite predecessor, and does not test an eventual \(F_7\) regime.

The extra-arrival accounting was checked in its unconditional form. If \(m_H(p)\) counts deliveries from \(3,4,5\) and \(k=C_H(p)\), then
\[
k-m_H(p)
=\max(k-3,0)+\min(3,k)-m_H(p).
\]
Summing verifies the accounting even when actual primes have more than four visits. Under \(F_7\)'s three-emitter restrictions, this specializes to (17).

Exact inclusion–exclusion density calculations were checked for all 197 admissible \(e\) in \(11\le e\le500\). Formula (2) and the threshold proof cover all admissible \(e\), not just that finite range.

Reproducible programs and outputs:

- `density_checks.py` and `density_results.json`
- `local_tables.py` and `local_results.json`
- `joint_adjoin.py` and `joint_results.json`
- `sanity_checks.py` and `sanity_results.json`

The final rerun of all four programs completed with exit status zero.

## 9. Line-specific assessment

| Passage | Verdict | Missing point or repair |
|---|---|---|
| the request: applying “\(M\le U^{1+\rho_E+o(1)}\)” to \(E=\{3,4,5\}\) under \(F_7\) | **GAP** | ANS-047’s theorem assumes saturation. Its prime-avoidance entrance is unavailable here. Not repaired. |
| the request: fourth-emitter density question | **CORRECT question; resolved** | Formula (2) and classification (5) cover every admissible \(e\), including composite and even emitters. |
| the request: fresh-semiprime conclusion “if \(M<U^3\)” | **CORRECT with a strict exponent margin** | Equations (7) and (14) prove it in the classified saturated cases. |
| the request: explicit \(-2\) for sorted emitter counts | **CORRECT for odd-prime sources and \(4\); GAP for a general composite emitter** | Use the world-dependent constant in (35), as ANS-051 itself does. |
| the request: “first visits of primes number \(\pi(\text{max clock}+c)\)” | **GAP in the three-emitter case** | The exact correction is \(A_H\) in (15). The assertion is valid after saturation removes nonemitter arrivals. |
| the request: fresh-product output budgets | **CORRECT as a problem to investigate; insufficient as a terminal argument** | Histories (25)–(26) avoid the proposed slow clocks. Later compulsory outputs also require horizon control. |
| the request: \(2+j+C(p)+C(q)\) | **CORRECT for distinct primes** | For \(p=q\), use \(2+j+C(p)\); a divisor is counted once. |
| the request: “total number of prime outputs of non-emitters is \(\le\) primes with four visits \(\le C(6)\)” | **CORRECT as lifetime accounting; GAP at a common finite horizon** | The exact correction is (17)–(21). The pending term cannot be omitted. |
| ANS-047, lines 360–415: saturated analytic entrance | **CORRECT** | Its saturation hypothesis must be preserved. |
| ANS-051, lines 235–310: completed-prime and slow-clock bounds | **CORRECT** | The distinction between compulsory completion and lifetime completion is essential. |
| ANS-051, lines 408–425: surviving fourth-emitter histories | **CORRECT as local witnesses** | Independently reproduced; the stronger adjoining search also survives. |
| the request: fourth-emitter analogue of the \(6\)-proof | **UNRESOLVED** | For \(e\ge19\), Theorem 8 strengthens the slow-clock bound to polylogarithmic size. No contradictory lower bound was obtained. |

## 10. Search record, limitations, and final status

Clock readings bracketing the external searches were **2026-12-06 14:46:49 JST** and **2026-12-06 14:51:32 JST**, obtained from the prescribed `TZ=Asia/Tokyo date` command. The final verification reading was **2026-12-06 14:53:57 JST**.

The searches included:

- `"A384336" site:oeis.org`;
- `"A384336" site:arxiv.org`;
- `"A384336" site:github.com/the-omega-institute/trureturing`;
- `"A384336" site:github.com/lefttosolve2/open-math-agents/pull`;
- `"A384336" "7" "proof"`.

The retrieved [OEIS entry](https://oeis.org/A384336) states the defining recurrence and the general recurrence conjecture. These limited searches returned no additional relevant proof. They are not an exhaustive prior-work determination, and I make no novelty claim.

The attempt to open the Left to Solve problem page failed in the web tool. The environment also rejected process-priority adjustment and process-list inspection. The initial unpruned enumeration was interrupted through its existing command session; the completed checks used short, pruned computations. No permission workaround was used.


**Final status:** the density classification, exact accounting corrections, local witnesses, and conditional polylogarithmic slow-clock theorem are established above. Neither emitter case has been excluded. The infinitude of occurrences of \(7\) remains unresolved.