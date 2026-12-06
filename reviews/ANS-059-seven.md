> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). **Not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

PROVED: In the three-emitter \(F_7\) case, every sufficiently late predecessor of \(4,5,6\) has at most \(5,8,11\) prime factors, respectively. Recurrence of \(7\) remains unresolved.

## Executive summary

- **I do not prove that \(7\) occurs infinitely often.** Neither emitter case is eliminated.
- **PROVED:** A polynomial maximum bound implies a uniform rank bound for predecessors of every fixed output. If \(M_N\le U_N^c\) eventually, \(c>1\), then every sufficiently late predecessor \(x\) of \(v\ge3\) satisfies
  \[
  \Omega(x)\le \lceil c(v-2)\rceil-1.
  \]
  A sharper version retains the visit number of \(x\).
- **PROVED using the supplied subcubic theorem:** Under \(F_7\), \(E=\{3,4,5\}\), the bounds for predecessors of \(3,4,5,6\) are \(2,5,8,11\). Even predecessors of \(5\) or \(6\) satisfy the stronger bound \(\Omega(x)\le3\).
- **PROVED:** Late composite predecessors of \(4\) admit the explicit classification in §3.3. They need not be semiprimes under the available inequalities.
- **PROVED:** The return argument extends to a whole family of suppliers, with a single global \(A_N(Q)\) term. It accounts for their actual two-step successors without assuming interval-like outputs.
- **PROVED:** If a proper divisor of \(y\) has already output \(w\), then \(y\) cannot subsequently output \(w\). Consequently, a fourth prime arrival occurring after all three compulsory arrivals must come from outside \(3\mathbb N\cup4\mathbb N\cup5\mathbb N\).
- **PROVED:** Caught-up advance primes contribute distinct \(4\)'s at the same horizon. This does not decide whether a prime with three compulsory visits will receive a fourth visit.
- **NUMERICAL:** Two independent enumerators agreed on 5,114 fresh-product profiles across 23 parameter rows.
- **PROVED about the local model:** A fresh product can have complete outputs
  \[
  (3,8,9,12)
  \quad\text{or, with four emitters,}\quad
  (3,8,9,12,15).
  \]
  Thus it need not supply any \(4\), \(5\), or \(6\), even over its entire lifetime.
- **NUMERICAL:** Independent generation through position \(1{,}000{,}001\) passed the checks in §8. These computations do not test a hypothetical \(F_7\) world.
- The remaining failure is quantitative: the joint return bound still permits enough supplier traffic to support \(U\) terminal births. Bounded predecessor rank does not bound their number by \(o(U)\).

**Choice of line—three lines.**

1. I first followed all outputs of terminal suppliers, because counting only their prime and semiprime outputs loses the return traffic.
2. The joint return inequality retains an uncontrolled occupancy term, so I switched to exact predecessor classifications for \(4,5,6\).
3. Those classifications give bounded-rank theorems, but the complete local histories show why no direct replacement terminal count closes the contradiction.

## 1. Definitions and accepted inputs

Use one-based positions:
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}\quad(t\ge2).
\]

Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),\qquad
P_N(x)=F_N(x)-C_N(x),
\]
and
\[
U_N=C_N(3),\quad V_N=C_N(4),\quad Z_N=C_N(5),
\]
\[
M_N=\max_{t\le N}a(t),\qquad
A_N(Q)=\sum_{x\le Q}C_N(x).
\]

The recurrence gives
\[
a(t+1)=F_t(a(t))-1. \tag{1}
\]

I use the supplied results that \(3,4,5,6\) recur and
\[
C_N(1)=3,\qquad C_N(2)=2\qquad(N\ge5).
\]
In particular, \(U_N\to\infty\).

Let \(F_7\) mean that \(7\) occurs finitely often, and let \(E\) be the **full** emitter set. The accepted structural alternatives are
\[
E=\{3,4,5\}
\quad\text{or}\quad
E=\{3,4,5,e\},
\]
where \(e\ge11\) and \(3\nmid e,\ 4\nmid e,\ 5\nmid e\).

The analytic input used below is ANS-055, lines 674–710:
\[
M_N\le U_N^{1+\rho_E+\varepsilon}
\quad\text{eventually, for every fixed }\varepsilon>0, \tag{2}
\]
where
\[
\zeta(\rho_E)=\frac1{1-\delta_E},
\qquad
\delta_E=\operatorname{dens}\!\left(\mathbb N\setminus
\bigcup_{d\in E}d\mathbb N\right).
\]
For \(E=\{3,4,5\}\), this supplies a fixed \(c<3\) such that
\[
M_N\le U_N^c \quad\text{eventually}. \tag{3}
\]

The new elementary arguments below are written in full. Their conditional applications use (2) as an accepted input; I did not independently re-audit its entire analytic proof or recompile its dependencies.

All conditional eventual statements concern one fixed hypothetical world. Constants and thresholds may depend on that world and on fixed parameters.

## 2. Exact classifications of outputs \(3,4,5,6\)

### Proposition 1 — Exact parity and visit-number table. **PROVED unconditionally**

At a source position \(t\ge6\), let
\[
x=a(t)\ge3,\qquad j=C_t(x),\qquad
D_t(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_t(d).
\]

Then
\[
a(t+1)=
\begin{cases}
2+j+D_t(x),&x\text{ odd},\\
4+j+D_t(x),&x\text{ even}.
\end{cases} \tag{4}
\]

Consequently, the following table is exhaustive.

| Output | Source parity | Possible \((j,D_t(x))\) |
|---:|---|---|
| \(3\) | odd | \((1,0)\) |
| \(3\) | even | none |
| \(4\) | odd | \((1,1),(2,0)\) |
| \(4\) | even | none |
| \(5\) | odd | \((1,2),(2,1),(3,0)\) |
| \(5\) | even | \((1,0)\) |
| \(6\) | odd | \((1,3),(2,2),(3,1),(4,0)\) |
| \(6\) | even | \((1,1),(2,0)\) |

**Proof.** For odd \(x\), its divisor counter consists of the three occurrences of \(1\), its \(j\) own visits, and \(D_t(x)\). Subtracting one gives the first formula. For even \(x\), the two occurrences of \(2\) contribute an additional two. Enumerating positive integers \(j\) and nonnegative integers \(D_t(x)\) proves the table. ∎

For example, a first visit producing \(4\) has exactly one previously visited proper divisor at least \(3\), and that divisor has occurred exactly once. A second visit producing \(4\) has no previously visited proper divisor at least \(3\).

These are exact counter conditions. They do not, by themselves, restrict the first case to semiprimes.

## 3. Polynomial maxima force bounded-rank predecessors

### Lemma 2 — Small-divisor rank inequality. **PROVED unconditionally**

Let \(x\ge2\), \(k=\Omega(x)\), \(L\ge1\), and \(1\le r<k\). If fewer than \(r\) proper divisors of \(x\) in \([2,L]\) are available, then
\[
x^r>L^k. \tag{5}
\]

Here “available” means simply that the divisors exist; no sequence hypothesis is involved.

**Proof.** List the prime factors with multiplicity:
\[
q_1\le q_2\le\cdots\le q_k.
\]
The \(r\) distinct numbers
\[
q_1,\ q_1q_2,\ \ldots,\ q_1\cdots q_r
\]
are proper divisors of \(x\). Thus the hypothesis forces
\[
q_1\cdots q_r>L.
\]
The average of the first \(r\) logarithms is at most the average of all \(k\), so
\[
(q_1\cdots q_r)^k\le x^r.
\]
Combining these inequalities proves (5). ∎

### Theorem 3 — Rank bound for every fixed output. **PROVED**

Suppose that, for some fixed \(c>1\),
\[
M_N\le U_N^c
\]
at every sufficiently large horizon.

For each fixed integer \(v\ge3\), there is a threshold \(T_v\) such that every \(t\ge T_v\) satisfying \(a(t+1)=v\), with
\[
x=a(t),\qquad j=C_t(x),
\]
satisfies
\[
\boxed{\Omega(x)<c(v-1-j).} \tag{6}
\]
In particular,
\[
\boxed{\Omega(x)\le\lceil c(v-2)\rceil-1.} \tag{7}
\]

**Proof.** Outputs of any fixed source strictly increase. Hence, after discarding finitely many events, \(x\notin\{1,2,3\}\).

Put
\[
u=C_{t-1}(3)=U_t,\qquad L=u+2.
\]
The \(3\)-stream has delivered every integer from \(3\) through \(L\) by position \(t\); \(2\) has also appeared. If such an integer is a proper divisor of \(x\), its delivery cannot be the current occurrence of \(x\), so it has appeared earlier.

Let
\[
B_t(x)=\sum_{\substack{d\mid x\\2\le d<x}}C_t(d).
\]
Equation (1) gives
\[
v=2+j+B_t(x).
\]
Set
\[
r=B_t(x)+1=v-1-j\ge1.
\]
There are at most \(r-1\) proper divisors of \(x\) in \([2,L]\), because each contributes at least one to \(B_t(x)\).

Write \(k=\Omega(x)\). If \(k\le r\), then \(k<cr\). If \(k>r\), Lemma 2 gives
\[
L^k<x^r\le M_t^r\le u^{cr}.
\]
Since \(L>u>1\), this again implies \(k<cr\). Finally \(j\ge1\), proving (7). ∎

### Corollary 4 — Three-emitter bounds. **PROVED using (3)**

Under \(F_7\), \(E=\{3,4,5\}\), every sufficiently late predecessor of \(3,4,5,6\) has rank at most \(2,5,8,11\), respectively.

For odd predecessors, retaining the visit number gives:

| Output \(v\) | Visit number \(j\) | Maximum \(\Omega(x)\) |
|---:|---:|---:|
| \(3\) | 1 | 2 |
| \(4\) | 1 | 5 |
| \(4\) | 2 | 2 |
| \(5\) | 1 | 8 |
| \(5\) | 2 | 5 |
| \(5\) | 3 | 2 |
| \(6\) | 1 | 11 |
| \(6\) | 2 | 8 |
| \(6\) | 3 | 5 |
| \(6\) | 4 | 2 |

**Proof.** Choose the fixed \(c<3\) in (3). Equation (6) gives
\[
\Omega(x)<3(v-1-j),
\]
and rank is integral. ∎

### Proposition 5 — Even predecessors of \(5\) and \(6\). **PROVED using (3)**

Under the same hypotheses, every sufficiently late even predecessor of \(5\) or \(6\) is
\[
\boxed{x=2p\quad\text{or}\quad x=2pq,} \tag{8}
\]
where \(p,q\) are odd primes, possibly equal.

**Proof.** Since \(4\) recurs, a sufficiently late predecessor of an output at most \(6\) cannot be divisible by \(4\): its divisor counter would already exceed \(7\). Thus write \(x=2z\), with \(z>1\) odd.

The table gives \(D_t(x)\le1\). Suppose \(z\) is composite. If a prime divisor \(p\mid z\) satisfied \(2p\le L=u+2\), then \(p\) and \(2p\) would be distinct proper divisors of \(x\), both previously visited. This would give \(D_t(x)\ge2\), a contradiction.

Therefore every prime factor of \(z\) exceeds \(L/2\). If \(\Omega(z)\ge3\), then
\[
x=2z>2(L/2)^3=L^3/4.
\]
This contradicts \(x\le u^c\), \(c<3\), for all sufficiently large \(u\). Hence \(\Omega(z)\le2\). ∎

### 3.3 Complete late predecessor classification for \(4\)

Under three-emitter \(F_7\), every sufficiently late predecessor \(x\) of \(4\) is in exactly one of these counter classes:

1. **Second visit, \(D_t(x)=0\).**  
   The source is a prime or a semiprime. In the semiprime case, all its prime factors are still unseen.

2. **First visit, \(D_t(x)=1\).**  
   There is exactly one visited proper divisor at least \(3\). It is a prime \(p\), visited once. Every other proper divisor greater than \(1\) is unseen. The possible forms are
   \[
   \boxed{
   p^a\ (2\le a\le5),\qquad
   p^a q\ (1\le a\le3),\qquad
   pqr,
   } \tag{9}
   \]
   where \(q,r\) are unseen primes different from \(p\), and \(q=r\) is permitted.

**Proof.** The second-visit case follows from the rank-two row of Corollary 4 and the exact table.

For the first-visit case, let \(d\) be the unique visited proper divisor. If \(d\) were composite, every prime factor of \(x\) would be unseen: any visited prime factor would be another visited proper divisor. Thus every prime factor would exceed \(L\). Since \(d\) is a proper composite divisor, \(\Omega(x)\ge3\), giving \(x>L^3\), contrary to (3). Hence \(d=p\) is prime.

Write \(x=p^a z\), with \(p\nmid z\). Every prime factor of \(z\) exceeds \(L\).

- If \(\Omega(z)\ge3\), then \(x>L^3\), impossible.
- If \(\Omega(z)=2\) and \(a\ge2\), the proper divisor \(p^2\) is unseen, so \(p^2>L\). Again \(x>L^3\). Thus \(a=1\).
- If \(\Omega(z)=1\) and \(a\ge4\), then \(p^2>L\), giving \(p^a z>L^3\). Hence \(a\le3\).
- If \(z=1\), Corollary 4 gives \(a\le5\).

These are precisely (9). ∎

This is a necessary classification, not an assertion that every listed form occurs.

### 3.4 A bound covering every fourth-emitter case

The same method gives a uniform statement in both \(F_7\) branches.

For every admissible emitter set,
\[
\delta_E\ge\frac4{11}.
\]
Indeed, the three-emitter density is \(2/5\), and the fourth-emitter formulas are
\[
\delta_e=
\begin{cases}
\frac25-\frac{2}{5e},&e\text{ odd},\\[3pt]
\frac25-\frac{4}{15e},&e\text{ even}.
\end{cases}
\]
Their minimum over admissible \(e\) is attained at \(e=11\).

Furthermore,
\[
\zeta(9/4)
<
1+2^{-9/4}+\int_2^\infty x^{-9/4}\,dx
=
1+\frac{13}{10}2^{-5/4}
<
\frac{11}{7}.
\]
The last inequality follows from \(2^{5/4}>91/40\), whose fourth-power comparison is
\[
81\,920\,000>68\,574\,961.
\]
Thus \(\rho_E<9/4\), and (2) implies
\[
M_N\le U_N^{13/4}
\quad\text{eventually}. \tag{10}
\]

Theorem 3 consequently gives, in **every** \(F_7\) world, predecessor-rank bounds
\[
\boxed{3,\ 6,\ 9,\ 12\quad\text{for outputs }3,4,5,6.} \tag{11}
\]
The even-source argument gives rank at most \(4\) for even predecessors of \(5\) or \(6\).

These finite-rank reductions do not eliminate any emitter branch.

## 4. Following all outputs of a supplier family

### Proposition 6 — Joint return inequality. **PROVED unconditionally**

Fix \(N\ge4\), a finite source set \(\mathcal Y\), a divisor-closed set \(G\subseteq\mathbb N\), and an integer \(Q\ge1\). Define
\[
K=\#\{2\le t\le N-2:a(t)\in\mathcal Y\},
\]
\[
X_y=\min\{M_N,F_N(y)-1\},\qquad
H_{G,N}=\sum_{d\in G}\frac{C_N(d)}d,
\]
and
\[
b_G(X)=\#\{1\le z\le X:z\notin G\}.
\]

Then
\[
\boxed{
K\le
\sum_{y\in\mathcal Y}b_G(X_y)
+\frac{H_{G,N}}Q\sum_{y\in\mathcal Y}X_y
+A_N(Q).
} \tag{12}
\]

The occupancy term appears **once**, not once per supplier.

**Proof.** For fixed \(y\), its outputs at the selected source positions are distinct and at most \(X_y\).

Outputs outside \(G\) account for at most \(b_G(X_y)\) positions. For the remaining outputs, divisor-closed averaging gives
\[
\sum_{\substack{z\le X_y\\z\in G}}F_N(z)
\le X_yH_{G,N}.
\]
Therefore at most \(X_yH_{G,N}/Q\) of these distinct outputs have \(F_N(z)>Q\).

Every remaining selected source position \(t\) satisfies
\[
a(t+2)=F_{t+1}(a(t+1))-1\le Q.
\]
The positions \(t+2\) are distinct across the entire supplier family and lie at most \(N\). Their number is at most \(A_N(Q)\). Summing the first two charges and making this last charge globally proves (12). ∎

### Corollary 7 — A useful normalized form. **PROVED**

Put \(W=\sum_{y\in\mathcal Y}X_y\). Suppose \(K>0\), \(W\le RK\), and
\[
b_G(X_y)\le \frac{X_y}{4R}
\quad(y\in\mathcal Y).
\]
Taking \(Q=\lceil4RH_{G,N}\rceil\) gives
\[
\boxed{K\le2A_N(Q).} \tag{13}
\]

This follows by absorbing the first two terms of (12), each at most \(K/4\).

### Terminal thinness and the remaining term

For a fixed clock cutoff \(L\), let \(\mathcal T_L\) contain the primes greater than \(L+2\) and the semiprimes whose prime factors both exceed \(L+2\). Standard prime estimates give
\[
\#(\mathcal T_L\cap[1,X])
\le \eta_LX,\qquad
\eta_L\ll\frac{\log\log L}{\log L}, \tag{14}
\]
uniformly in \(X\), for sufficiently large \(L\).

If \(T\) selected terminal births come from \(\mathcal Y\), distinct outputs of each supplier give
\[
T\le\eta_LW.
\]
Under the hypotheses of Corollary 7,
\[
\boxed{T\le2\eta_LR\,A_N(\lceil4RH_{G,N}\rceil).} \tag{15}
\]

This is a valid implementation of the proposed “follow all outputs” approach. It does not establish \(T=o(U_N)\).

Even with \(R=U^{o(1)}\) and \(H_G\le U^{1+o(1)}\), the available occupancy estimate permits
\[
A_N(U^{1+o(1)})\le U^{1+\rho_E+o(1)}.
\]
A logarithmic factor from \(\eta_L\) does not reduce that to \(o(U)\).

### Why prime density does not give a per-visit cost

The inference
\[
\text{supplier visits}\gtrsim
(\text{prime deliveries})\log U
\]
does not follow from level-crossing bookkeeping.

In a finite crossing relaxation, designate prime levels as own events and every other level as a proper-divisor event. Every own event then outputs a prime:
\[
C=\#\{\text{selected prime levels}\},
\]
while the numerous other levels are charged to \(P\), not to \(C\).

This relaxation respects distinct own outputs and exact level crossing. It can also allocate each selected prime to only one nonemitter. It is **not** a trajectory of the recurrence. Its role is to identify the missing step: a prime-density argument must control the proper-divisor traffic, not merely the number of own visits.

### Proposition 8 — Simultaneous prime-skipping constraint. **PROVED under three-emitter \(F_7\)**

Choose \(P_0\) so that every prime \(p\ge P_0\) has at most one nonemitter arrival. Define
\[
\pi_{P_0}(X)=\#\{P_0\le p\le X:p\text{ prime}\}.
\]

For any finite collection of nonemitters \(y_1,\ldots,y_r\), ordered so that
\[
F_N(y_1)\ge\cdots\ge F_N(y_r),
\]
one has
\[
\boxed{
\sum_{i=2}^r\pi_{P_0}(F_N(y_i)-1)
\le \sum_{i=1}^rP_N(y_i).
} \tag{16}
\]

**Proof.** If a prime level is crossed by \(m\) of these sources, at most one crossing is an own output. At least \(m-1\) crossings must be proper-divisor events. Summing over prime levels gives the result; the largest counter contains the union of their prime-level intervals. ∎

Thus different suppliers cannot independently use the same free prime slots. Nevertheless, (16) still permits large proper-divisor mass and does not close (15).

## 5. What the \(4\)-clock certifies

### Proposition 9 — Divisor precedence for equal outputs. **PROVED unconditionally**

Suppose a source \(d\) outputs \(w\) at position \(s\ge2\), and \(d\) is a proper divisor of \(y\). Then \(y\) cannot output \(w\) at any later source position \(t>s\).

**Proof.** At the earlier event,
\[
F_s(d)=w+1.
\]
At a later own event of \(y\), all divisor contributions to \(F_s(d)\) remain present, and the current occurrence of \(y\) is an additional contribution because \(y\nmid d\). Hence
\[
F_t(y)\ge F_s(d)+C_t(y)\ge w+2,
\]
so \(a(t+1)\ge w+1\). ∎

### Corollary 10 — Late fourth arrivals have outside-\(S\) suppliers. **PROVED**

Assume three-emitter \(F_7\), and put
\[
S=3\mathbb N\cup4\mathbb N\cup5\mathbb N.
\]

Suppose a sufficiently large prime \(p\) has received all three compulsory deliveries by horizon \(H\), but has exactly three visits at \(H\). If it later receives a fourth visit, its supplier lies outside \(S\).

**Proof.** A fourth arrival cannot come from an emitter, since each emitter has already delivered \(p\). If its supplier \(y\) were in \(S\), some emitter would be a proper divisor of \(y\) and would already have output \(p\). Proposition 9 excludes this. ∎

This locates a prospective fourth supplier. It does not prove that no such supplier exists.

### Proposition 11 — Same-horizon charge for caught-up advance primes. **PROVED**

Use the corrected ANS-057 notation:
\[
d_H=\max\{C_{H-1}(3)+2,\ C_{H-1}(4)+4,\ C_{H-1}(5)+2\}.
\]
Let \(I_N\) count advance-prime births whose first successor \(3\) occurs by \(N\), and let
\[
R_N=\#\{p\text{ counted by }I_N:p\le d_{N-1}\}.
\]
Then
\[
\boxed{R_N\le V_N.} \tag{17}
\]

**Proof.** Every counted prime already has its nonemitter first visit and has received an emitter delivery by position \(N-1\). Its second visit therefore occurs by \(N-1\), and its second successor is \(4\), by position \(N\). Distinct primes give distinct successor positions. ∎

A prime with precisely three compulsory visits can still have either lifetime multiplicity three or a pending fourth visit. Both continuations survive the one-prime local rules:
\[
(3,4,5)
\quad\text{and}\quad
(3,4,5,6).
\]
This is a statement about that relaxation, not a claim that two complete trajectories share the same clocks. It explains why the existing clock inequalities do not justify treating compulsory completion as lifetime completion.

## 6. Complete local histories: changing the target to \(4\) or \(6\) does not close the count

### 6.1 Enumeration rules

For a fresh product \(pq\), \(p<q\), write
\[
s_j=C(p)+C(q)
\]
at its \(j\)-th visit. The output is
\[
y_j=2+j+s_j.
\]

The enumerated scalar histories satisfy:

1. \(s_1=0\), and \(s_j\) is nondecreasing.
2. \(s_j\le R=\mu(p)+\mu(q)\).
3. Every displayed output belongs to \(S_E\).
4. There are \(h=|E|\) distinct compulsory indices
   \[
   2\le j_1<\cdots<j_h
   \]
   satisfying \(s_{j_k}\ge2k\).

For a square, use \(s_j=C(p)\), \(R=\mu(p)\), and thresholds \(s_{j_k}\ge k\).

Remaining factor events may occur after the last product visit; imposing \(s_\ell=R\) would be incorrect.

The enumeration is finite: the \((R+1)\)-st forbidden counter level cannot be crossed using only \(R\) factor events. Only finitely many forbidden values are involved in each row, so their exclusion follows after a fixed cutoff. No assertion that the entire sequence tail lies in \(S_E\) is needed.

These are complete histories in the stated projection, not complete recurrence trajectories.

### 6.2 Three-emitter results — **NUMERICAL**

| Source | \(R\) | Profiles | No \(4\) | No \(4,5\) | No \(4,5,6\) |
|---|---:|---:|---:|---:|---:|
| \(pq\) | 6 | 50 | 17 | 7 | 3 |
| \(pq\) | 7 | 171 | 57 | 18 | 5 |
| \(pq\) | 8 | 420 | 147 | 50 | 15 |
| \(p^2\) | 3 | 14 | 7 | 2 | 0 |
| \(p^2\) | 4 | 33 | 17 | 6 | 1 |

For distinct-prime products, the history
\[
s=(0,4,4,6),\qquad y=(3,8,9,12) \tag{18}
\]
avoids all of \(4,5,6\).

A compatible labelled order is
\[
(pq)_*,\
p_A,q_A,p_B,q_B,\
(pq)_A,(pq)_B,\
p_C,q_C,(pq)_C.
\]
Each emitter respects \(p<q<pq\). Therefore (18) is a **proved local witness**, independently of the enumeration.

For a square with \(\mu(p)=4\), another witness is
\[
s=(0,4,4,4),\qquad y=(3,8,9,10).
\]
Its fresh visit precedes all prime visits; its three compulsory square deliveries follow them.

### 6.3 All fourth-emitter classes — **NUMERICAL**

Here primes have exactly four visits.

| Fourth emitter | Fresh \(pq\) profiles | Fresh square profiles | \(pq\): no \(4,5,6\) | Square: no \(4,5,6\) |
|---:|---:|---:|---:|---:|
| 11 | 992 | 38 | 26 | 2 |
| 13 | 627 | 34 | 32 | 0 |
| 14 | 586 | 28 | 32 | 0 |
| 17 | 661 | 10 | 22 | 0 |
| 19 | 576 | 8 | 11 | 0 |
| 22 | 267 | 8 | 8 | 0 |
| 23 | 214 | 8 | 8 | 0 |
| 26 | 178 | 8 | 8 | 0 |
| Every admissible \(e\ge29\) | 175 | 8 | 8 | 0 |

The last row is exhaustive for these tables. For the core emitter set, the first nine forbidden levels above \(2\) are
\[
7,11,13,14,17,19,22,23,26.
\]
A product has only eight variable factor events, so no output reaches the last of these levels. An emitter \(e\ge29\) therefore cannot change the table.

For every admissible fourth emitter,
\[
s=(0,4,4,6,8),\qquad
y=(3,8,9,12,15) \tag{19}
\]
is a labelled local witness avoiding \(4,5,6\).

Depth-first profile generation and a separate level-by-level dynamic program agreed on all 23 rows, containing 5,114 profiles.

## 7. Exact remaining obstruction and line-specific assessment

### 7.1 The terminal identity remains open

The accepted three-emitter decomposition, with the backlog correction, is
\[
\boxed{
U_N=\pi(d_{N-1})+I_N-R_N+S_{2,N}+O(1),
} \tag{20}
\]
where \(S_{2,N}\) counts fresh-semiprime predecessors of \(3\).

The results above establish:

- \(R_N\le V_N\);
- bounded rank for predecessors of \(4,5,6\);
- a joint return inequality for their suppliers;
- a restriction on suppliers of fourth prime arrivals after compulsory completion.

They do **not** establish
\[
\pi(d_{N-1})+I_N-R_N+S_{2,N}<U_N-O(1).
\]

In particular, the necessary rank classification does not bound the number of sources of any listed type. Nor does it bound the occupancy term in (15) by a sufficiently small multiple of \(U_N\).

A simple exponent projection still survives the supplier-return estimates:
\[
T=U,\qquad K\asymp W\asymp U^2,\qquad
R\asymp1,\qquad Q=U^{1+o(1)},\qquad
A_N(Q)=U^{2+o(1)}.
\]
It satisfies
\[
K\le2A_N(Q),\qquad T\le\eta_LW
\]
for \(L=U^\theta\), \(0<\theta<1\), and is compatible with the supplied upper exponent \(1+\rho_E>2\).

This is only a feasible projection of the inequalities, not a constructed counter array or sequence. It shows exactly why the new return inequality does not yet provide a contradiction.

### 7.2 Assessments

| Location | Verdict | Exact issue or conclusion |
|---|---|---|
| the request: advance primes “need suppliers of growing rank” | **GAP if read pointwise** | ANS-057 proves a liminf obstruction to persistent domination by each fixed-rank class. It does not exclude infinitely many fixed-rank advance births or positive-density peaks. Fresh-semiprime suppliers do have the stated eventual growing-rank requirement. |
| the request: typical nonterminal outputs have small counters from \(H_G\) | **GAP as a pointwise inference** | \(H_G\) gives an average over possible output values. Proposition 6 supplies the required exceptional-set allocation for actual outputs. |
| the request: logarithmically many supplier visits per prime delivery | **GAP without a proper-divisor budget** | Prime levels may be the own events while other levels are skipped. Equations (15)–(16) retain the necessary terms, but do not give \(o(U)\). |
| the request: overtaken advance primes force \(4\)'s | **CORRECT** | Equation (17) gives a same-horizon version with explicit endpoints. |
| the request: use primes with three visits and no future fourth visit | **GAP in the proposed clock criterion** | Three compulsory visits do not certify lifetime completion. Corollary 10 restricts a future supplier but does not exclude it. |
| the request: exact characterization of predecessors of \(4\) | **CORRECT for late events** | Proposition 1 gives the inclusive-counter formula and the complete table for \(3,4,5,6\). |
| ANS-055, lines 1067–1072: \((3,6,9,12)\) avoids \(4,5\) | **CORRECT** | The stronger local witness (18) also avoids \(6\). |
| ANS-057, lines 316–327: scope of the fixed-rank advance theorem | **CORRECT as stated** | Its subsequence qualification must be preserved. |
| ANS-057, lines 429–470: backlog versus cumulative births | **CORRECT** | Equation (20) retains the subtraction \(R_N\). |

The fourth-emitter branch remains separate. The rank bounds in §3.4 and the local tables do not eliminate it, including the cases where the analytic exponent is not subcubic.

## 8. Numerical checks, provenance, and limitations

### Actual sequence — **NUMERICAL**

An independent smallest-prime-factor/divisor-counter implementation generated positions \(1\) through \(1{,}000{,}001\). A separate literal evaluation checked source positions \(2\) through \(2{,}000\).

At the final horizon:
\[
(U,V,Z,C(6),C(7),M)
=(3455,2805,2546,2419,2327,63231).
\]

| Check | Verified range or count |
|---|---:|
| Literal defining recurrence | 1,999 source positions |
| Strict increase of repeated-source outputs | 967,852 comparisons |
| Exact parity formula (4) | 999,995 source positions |
| Arithmetic rank lemma (5) | 40,154 applicable instances |
| Joint return inequality (12), exact rational arithmetic | 240 instances |
| Divisor precedence for equal outputs | 17,310 source-pair comparisons |
| Agreement of independent local-history enumerators | 23 rows, 5,114 profiles |

The arithmetic rank checks used \(2\le x\le10{,}000\),
\[
L\in\{2,3,5,10,20,50,100\},
\qquad 1\le r<\min(\Omega(x),5).
\]
The return checks used horizons \(100,500,2000\), four source families, rank cutoffs \(1,2,3,4\), and \(Q\in\{1,4,16,64,256\}\).

Observed small-output classes were:

| Output | Odd predecessor classes: \((j,D)\mapsto\) count | Even predecessor classes |
|---:|---|---|
| \(3\) | \((1,0)\mapsto3455\) | none |
| \(4\) | \((2,0)\mapsto2804\) | none after the initial exception |
| \(5\) | \((3,0)\mapsto2483\) | \((1,0)\mapsto63\) |
| \(6\) | \((1,3)\mapsto1,\ (4,0)\mapsto2271\) | \((1,1)\mapsto144,\ (2,0)\mapsto3\) |

All omitted allowable classes had count zero in this range. The initial \(4\) at position \(6\) has predecessor \(2\), outside Proposition 1.

There were no composite predecessors of \(3\) or \(4\) in this prefix. Accordingly, the hypothetical composite classifications were not exercised by actual-sequence examples; the arithmetic lemma received separate nonvacuous checks. No finite computation here establishes any conditional asymptotic statement.

Programs and results were written only in the requested working folder:

- `check059.py`, `checks059.json`;
- `local059.py`, `local059.json`;
- `finite059.py`, `finite059.json`;
- corresponding standard-output records.


### Prior-work search

Searches were performed on **2026-12-06**, within the observed interval **16:01:57–16:12:50 JST**; both timestamps were read using `TZ=Asia/Tokyo date`.

The search scope was:

- the exact identifier `A384336` and its [OEIS entry](https://oeis.org/A384336), whose indexed content states the recurrence conjecture;
- an arXiv-directed exact-identifier search, which returned no relevant result; opening the arXiv search page failed;
- GitHub searches for `A384336`, including a pull-request search in `the-omega-institute/trureturing`, which returned no matching PR;
- Left to Solve repository pull requests, which returned the [initial statement](https://github.com/lefttosolve2/open-math-agents/pull/62077), [reduction](https://github.com/lefttosolve2/open-math-agents/pull/154358), and [H1 submission](https://github.com/lefttosolve2/open-math-agents/pull/195846).


**Final status:** the bounded-rank predecessor theorem, the explicit \(4\)-predecessor classification, the joint supplier-return inequality, and the divisor-precedence restriction are proved above. The terminal estimate needed to contradict \(F_7\) is not proved.