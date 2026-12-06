> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). Its Corollary 2 (a fourth emitter is slow) received a light check by Claude (`ANS-048` §7: no error seen; not a full referee). **The rest is not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

PROVED: Under \(F_7\), for every \(\varepsilon>0\), \(M_N\le U_N^{1+\rho_0+\varepsilon}\) eventually, where \(\zeta(\rho_0)=5/3\), except possibly when the full emitter set is \(\{3,4,5,14\}\).

## Executive summary

- **Recurrence of \(7\) remains unresolved.** Neither the three-emitter branch nor the complete four-emitter branch is eliminated.
- **PROVED:** Every fourth emitter satisfies
  \[
  C_N(e)=O_E\!\left(\sqrt{U_N}(\log U_N)^4\right)=o(U_N).
  \]
  This includes \(e=13,14\). Consequently, its frontier is eventually below the \(3\)-frontier.
- Thus, in **every** \(F_7\) branch, the frontier question reduces to the clocks of \(4\) and \(5\).
- **PROVED:** For \(E=\{3,4,5,13\}\), the number of completed sufficiently large prime lifetimes is \(O((\log M_N)^3)\), and
  \[
  C_N(13)=O\!\left((\log U_N)^3(\log\log U_N)^3\right).
  \]
- The new ingredient is a two-horizon argument: a completed-prime product either produces \(8,9,10\) before the variable prime’s second visit, or produces \(13\) before its fourth visit.
- Applying the previously proved slow-emitter removal theorem eliminates \(13\) from the exceptional maximum-bound cases. Only \(14\) remains.
- **PROVED:** Exact birth accounting for \(3,4,5,6\) reduces to four prime-cohort variables and thirteen composite-event classes in the three-emitter case. Saturation removes the prime-cohort variables in the four-emitter case.
- These equations are **finite-dimensional accounting identities, not a closed dynamical system**. Their composite-source traffic remains unconstructed.
- **PROVED:** A horizon with \(V_N\ge cU_N\log U_N\) requires \(\Theta(U_N\log U_N)\) composite-\(4\) births. In every subcubic branch, almost all births in the final fixed fraction of that clock are first visits to distinct-prime semiprimes, with one factor visited once and the other unseen.
- **PROVED:** Either a fast \(4\)-clock or a fast \(5\)-clock requires supplier counter mass \(\Omega(U_N(\log U_N)^2)\). The available return and occupancy bounds still permit this.
- **UNRESOLVED:** Whether \(\max(V_N,Z_N)\ge cU_N\log U_N\) can persist in the actual recurrence. Both alternatives survive the explicit accounting projections below; no actual \(F_7\) trajectory is constructed.
- **NUMERICAL:** An independent generator through position \(1{,}000{,}002\) passed the unconditional checks, including 19,999,880 clock-propagation checks. Two independent enumerations verified the relevant finite histories.

## 1. Definitions, quantifiers, and accepted inputs

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}.
\]
Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),\qquad
P_N(x)=F_N(x)-C_N(x).
\]
Then
\[
a(t+1)=F_t(a(t))-1.
\]

Set
\[
U_N=C_N(3),\quad V_N=C_N(4),\quad
Z_N=C_N(5),\quad Y_N=C_N(6),\quad
M_N=\max_{t\le N}a(t),
\]
and
\[
\mathcal H_N=\sum_x\frac{C_N(x)}x,\qquad
A_N(Q)=\sum_{x\le Q}C_N(x).
\]

The accepted inputs are the frozen counts
\[
C_N(1)=3,\qquad C_N(2)=2\qquad(N\ge5),
\]

Let \(F_7\) mean that \(7\) occurs finitely often. An emitter is a recurring value without a recurring proper divisor. Its eventual output at inclusive own count \(j\) is
\[
j+b_e,\qquad b_e\ge2.
\]
The **full** emitter set is
\[
E=\{3,4,5\}
\quad\text{or}\quad
E=\{3,4,5,e\},
\]
where \(e\ge11\) and \(3,4,5\nmid e\).

Every conditional eventual assertion below has the following quantifiers:

> For each fixed hypothetical \(F_7\) world, and each specified fixed parameter, there are constants and a threshold such that the assertion holds at every subsequent relevant horizon.

Constants need not be uniform between hypothetical worlds. A statement about feasible accounting variables or local histories does not assert existence of a recurrence trajectory.

## 2. Consolidated inventory of established constraints

I reread all six preceding answers. The following inventory consolidates distinct mathematical constraints; equivalent formulations are grouped.

| Established constraint | Scope and source |
|---|---|
| The emitter alternatives above; every recurring value is divisible by an emitter. Each emitter eventually delivers every sufficiently large integer exactly once. | Both branches; ANS-051, Proposition 1 |
| Sufficiently large primes have three or four lifetime visits; with four emitters, exactly four. | Both; ANS-051 |
| For sorted emitter counts \(c_1\ge\cdots\ge c_h\), \(C_N(k+2)\ge\pi(c_k)-O_E(1)\). For distinct odd-prime streams together with \(4\), the unconditional correction is \(-2\). | ANS-051, Proposition 2 |
| \(\pi(F_N(x)-1)\le P_N(x)+U_N+3\), and \(\sup_{\Omega(x)\le K}F_N(x)\ll_K U_N(\log(U_N+2))^K\). | Unconditional; ANS-051 and ANS-057 |
| For \(f=4-|E|\), nonemitters collectively deliver any finite set \(\mathcal P\) of sufficiently large primes at most \(f|\mathcal P|\) times over all time; through source horizon \(N\), their total large-prime outputs are at most \(f(U_N+2)\). | Both; ANS-055, Lemma 1 |
| Outside \(S_E=\bigcup_{e\in E}e\mathbb N\), lifetime counters are uniformly bounded at every fixed rank. At most \(f\) sources per rank exceed the localized prime-inversion threshold. | ANS-055, Lemmas 3–4 |
| Removing exceptional divisors above a fixed rank loses arbitrarily little density and gives a divisor-closed retained set with rank-\(k\) counters at most \(\exp(O(k^2))\). | ANS-055, Theorem 5 |
| For every \(\delta<\delta_E\), uniformly in \(x\), \(C_N(x)\le((1-\delta)/\delta)P_N(x)+B_N\), where \(B_N\le(U_N+1)N^{o(1)}\). | Both; ANS-055 |
| With \(\zeta(\rho_E)=1/(1-\delta_E)\), \(M_N\le U_N^{1+\rho_E+\varepsilon}\), \(\mathcal H_N\le U_N^{\rho_E+o(1)}\), and the specified growing-rank harmonic mass is \(U_N^{1+o(1)}\). | Both; ANS-055 |
| The complement densities are \(2/5\), or \(2/5-2/(5e)\) for odd \(e\), or \(2/5-4/(15e)\) for even \(e\). The original density exponent is subcubic exactly for admissible odd \(e\ge53\) or even \(e\ge34\). | ANS-053; this is no longer the sharp classification of available bounds |
| Original outside-\(S_E\) counts at fixed rank are at most \(U^{1+o(1)}\). At rank cutoff \(\lceil11\log\log N\rceil\), the proved original-set bound is \(U^{1+\rho_E+o(1)}\); the retained-set count is near-linear. | ANS-055, §6 |
| Completed sufficiently large prime lifetimes number \(O(\sqrt U\log U)\). With four emitters, the minimum clock is \(O(\sqrt U(\log U)^2)\). | Both / four emitters; ANS-051 |
| For four emitters with \(e\notin\{13,14\}\), completed primes number \(O((\log M)^2)\), and the minimum clock is \(O((\log U)^2\log\log U)\). A polylogarithmically slow emitter can be omitted from the crossing-density calculation. | ANS-061 |
| Advance cohorts force second, third, and completed fourth prime visits after the requisite frontiers overtake them. Persistent production \(A\ge U^{\beta-o(1)}\) with prime sizes at most \(U^{\alpha+o(1)}\) requires \(\beta\le2^{-1/3}\alpha\). | Three emitters; ANS-057 |
| For each fixed supplier rank \(K\), \(\liminf\log(2+A_K(N))/\log U_N\le2^{-1/3}\). The growing-rank cutoff \(\gamma\log U/\log\log U\), \(\gamma<2^{1/3}-1\), also cannot dominate persistently. | Three emitters; ANS-057 |
| Fresh-composite terminal suppliers require rank at least \((1-o(1))\log U/\log\log U\). Corresponding bounds hold for fast-\(4\) composite events and fast-\(5\) composite events other than \(2p\). | ANS-057 and ANS-061 |
| A fixed-output predecessor at its \(j\)-th visit satisfies \(\Omega(x)<c(v-1-j)\) if \(M_N\le U_N^c\) eventually. The uniform \(c=13/4\) gives ranks \(3,6,9,12\) for outputs \(3,4,5,6\). | Both; ANS-059 |
| In subcubic branches the corresponding ranks are \(2,5,8,11\); even predecessors of \(5,6\) are \(2p\) or \(2pq\). ANS-059 also classifies first-visit predecessors of \(4\). | ANS-059; applicability extended by ANS-061 and this answer |
| Terminal accounting requires the current advance backlog, equivalently cumulative advance births minus caught-up births. Caught-up advance primes supply distinct \(4\)'s at the same horizon. | Three emitters; ANS-057 and ANS-059 |
| Extra prime arrivals split into completed fourth visits and pending arrivals. Pending arrivals cannot be charged to an already-produced \(6\). | Three emitters; ANS-053 |
| Only \(O(\sqrt{U\log U})\) fresh composite terminals counted by a horizon can already have received a compulsory product delivery. | Three emitters; ANS-055 |
| Large distinct-prime products have at most \(15\) visits, squares at most \(10\); aggregate semiprime nonemitter arrivals are \(O(U(\log U)^2)\). | Three emitters; ANS-055 |
| The exact terminal supplier bound sums the minimum of own visits and available distinct target values. Thinness controls counter mass, not automatically own visits. | ANS-057 |
| The joint return inequality has one global occupancy term; simultaneous prime skipping also constrains all nonemitters together. | ANS-059, Propositions 6 and 8 |
| A proper divisor that has already output \(w\) prevents a later output \(w\) by its multiple. A fourth prime arrival after all three compulsory arrivals therefore has a supplier outside the core emitter multiples. | Unconditional / three emitters; ANS-059 |
| \(N-2-\log2\le \mathrm e\,h_{M_{N+1}}\mathcal H_N^2\), hence conditionally \(N\le U^{2\rho_E+o(1)}\). Also \(2a(t+1)\le t+\tau(a(t))^2\). | ANS-057 |
| The \(6\)-stream outputs \(4+j+U_t\). Its prime levels partition into own prime outputs and levels skipped at \(3\)-events. Positive-density advance production from \(6\) requires \(Y=\Theta(U\log U)\), mostly supplied by nonprime predecessors. | ANS-057 |

The assertion that every fixed value outside \(S_E\) is finite must never be replaced by “the entire tail lies in \(S_E\).” Local forbidden-output arguments use only finitely many forbidden values, followed by a fixed cutoff.

## 3. The fourth frontier is negligible in every branch

### Proposition 1. Propagation from the minimum clock — PROVED

Suppose \(E=\{3,4,5,e\}\). Put
\[
W_N=C_N(e),\qquad \ell_N=\min(U_N,V_N,Z_N,W_N).
\]
Then
\[
\boxed{
\min(U_N,W_N)
=O_E\!\left((\ell_N+1)(\log(\ell_N+2))^2\right).
} \tag{1}
\]

**Proof.** Let \(K\) absorb the constants in the ordered-clock inequalities, and put \(s=\min(U_N,W_N)\).

There are at least two emitter counts at least \(s\), so
\[
V_N\ge\pi(s)-K.
\]
There are consequently at least three counts—those of \(3,e,4\)—at least
\[
r=\max(0,\pi(s)-K).
\]
Thus
\[
Z_N\ge\pi(r)-K.
\]
For sufficiently large \(s\), this implies
\[
\ell_N\ge\pi(\pi(s)-K)-K.
\]
Applying elementary prime inversion twice gives (1). Bounded \(s\) is absorbed into the constant. ∎

For four odd-prime/\(4\) streams, its unconditional finite version is
\[
\min(U_N,V_N,Z_N,C_N(e))
\ge
\max\!\left(0,\pi\!\left(\max(0,\pi(\min(U_N,C_N(e)))-2)\right)-2\right).
\tag{2}
\]

### Corollary 2. The fourth emitter itself is slow — PROVED

For **every** admissible fourth emitter,
\[
\boxed{
W_N=O_E\!\left(\sqrt{U_N}(\log U_N)^4\right)=o(U_N).
} \tag{3}
\]

For \(e\notin\{13,14\}\), the stronger existing minimum-clock bound gives
\[
\boxed{
W_N=O_E\!\left((\log U_N)^2(\log\log U_N)^3\right).
} \tag{4}
\]

**Proof.** Substitute the corresponding established upper bound for \(\ell_N\) into (1). In both cases the resulting bound for \(\min(U_N,W_N)\) is \(o(U_N)\). Therefore \(W_N<U_N\) eventually, and the minimum is \(W_N\). ∎

For completeness, the general minimum-clock input follows from
\[
\binom{B(N-1)}2
\le U_N+V_N+Z_N+Y_N+C_N(8)+C_N(9)+C_N(10),
\tag{5}
\]
where \(B(n)\) counts completed sufficiently large prime lifetimes.

Indeed, if both prime factors finish before the first \(pq\), its four compulsory visits output \(11,12,13,14\). At least one of \(11,13\) lies outside \(S_E\), a contradiction after the cutoff. Hence every completed pair has an earlier first product output in
\[
\{3,4,5,6,8,9,10\}.
\]
Distinct pairs give distinct positions, proving (5). Prime crossing bounds its right side by \(O(U(\log U)^2)\). Saturation gives
\[
\pi(\ell_N)-O_E(1)\le B(N-1),
\]
and prime inversion supplies the stated minimum-clock bound.

### Consequence for the frontier

At an arrival horizon \(H\), the full frontier is
\[
D_E(H)=\max_{d\in E}\bigl(C_{H-1}(d)+b_d\bigr).
\]
Equation (3), together with fixed \(b_e\), proves that eventually
\[
\boxed{
D_E(H)=D(H):=
\max\{U_{H-1}+2,V_{H-1}+4,Z_{H-1}+2\}.
} \tag{6}
\]

Thus the fourth frontier is no longer an additional obstruction, even for \(e=14\).

This does **not** prove \(\pi(D)=o(U)\): the \(4\)- and \(5\)-frontiers remain uncontrolled at that precision.

## 4. Closing the analytic exception \(e=13\)

Assume throughout this section
\[
F_7,\qquad E=\{3,4,5,13\}.
\]

### Lemma 3. A completed-prime product dichotomy — PROVED

Choose sufficiently large distinct primes \(p,q\), with every visit to \(p\) preceding every visit to \(pq\). At the \(j\)-th product visit, write \(c_j=C(q)\). Then
\[
y_j=6+j+c_j,\qquad 0\le c_j\le4.
\]

Every such product has at least four visits. It satisfies at least one of:

1. it outputs all of \(8,9,10\) before the second visit to \(q\);
2. it outputs \(13\) before the fourth visit to \(q\).

**Proof.** The values \(7,11,14\) are eventually forbidden.

If an output \(13\) occurred with \(c_j=4\), then \(j=3\). A required fourth product visit would subsequently output \(14\), since the prime counter is already final. This is impossible. Therefore every output \(13\), if present, occurs before the fourth \(q\)-visit.

Suppose there is no output \(13\). We may then treat \(7,11,13,14\) as forbidden in this product history.

The first three counts must be
\[
c_1=c_2=c_3=1.
\]
Here is the finite exclusion:

- \(c_1=0,4\) gives \(7,11\).
- Starting with \(c_1=3\) permits at most two visits.
- Starting with \(c_1=2\) cannot continue through four visits without hitting \(11,13,\) or \(14\).
- With \(c_1=1\), taking \(c_2\ge2\) produces the same obstruction.
- With \(c_1=c_2=1\), taking \(c_3\ge2\) either immediately hits \(11,13\), or makes the fourth output \(13\) or \(14\).

Thus the first three outputs are \(8,9,10\), all while \(C(q)=1\). ∎

The distinction from the failed ANS-061 argument is essential: the second alternative is charged at a later, fourth-visit horizon.

### Theorem 4. Completed primes for \(e=13\) — PROVED

There are fixed \(P,C,n_0\) such that
\[
B(n):=\#\{p\ge P:p\text{ prime and its lifetime finishes by }n\}
\]
satisfies
\[
\boxed{B(n)\le C(\log M_n)^3\qquad(n\ge n_0).} \tag{7}
\]

**Proof.** Put \(M=M_n\), \(Q=M^2\). Consider every pair
\[
p\text{ counted by }B(n),\qquad M<q\le Q,\quad q\text{ prime}.
\]
Since \(pq>M_n\), all visits to \(p\) precede all visits to \(pq\). Lemma 3 applies. Products belonging to different pairs are distinct because \(p\le M<q\).

**First horizon.** Let \(N_2\) be the first later horizon at which the second-largest emitter count equals \(Q\).

Such a horizon exists. Also, the second-largest count at \(n\) is at most \(M_n\): at most one emitter can occupy position \(n\), and every other emitter’s latest output is already visible by \(n\).

Every \(q\le Q\) has two compulsory arrivals by \(N_2-1\). Therefore every product satisfying alternative 1 has supplied \(8,9,10\) by \(N_2\).

Saturation and prime crossing give
\[
C_{N_2}(8)\ll(V_{N_2}+1)\log(V_{N_2}+2),
\]
and analogous bounds for \(9\) using \(U\), and \(10\) using \(Z\).

At most one of these three controlling clocks exceeds the second-largest emitter count \(Q\). Hence the number \(G\) of alternative-1 products satisfies
\[
G\ll Q\log Q. \tag{8}
\]

**Second horizon.** By Corollary 2, \(W=C(13)<U\) eventually. The ordered-clock inequalities consequently give
\[
V\ge\pi(W)-K,\qquad
Z\ge\pi(\pi(W)-K)-K.
\]
Choose a sufficiently large fixed constant \(C_0\) and
\[
L=\left\lceil C_0Q(\log Q)^2\right\rceil.
\]
Elementary lower bounds for \(\pi\) ensure that, when \(W=L\), all four emitter counts are at least \(Q\).

Let \(N_4\) be the first later horizon with \(W_{N_4}=L\). Every \(q\le Q\) has all four arrivals by \(N_4-1\). Every product not counted in \(G\) therefore produces its \(13\) by \(N_4\). These occurrences are distinct, so their number is at most
\[
C_{N_4}(13)=L. \tag{9}
\]

Combining (8)–(9),
\[
B(n)\bigl(\pi(M^2)-\pi(M)\bigr)
\ll M^2(\log M)^2.
\]
Since
\[
\pi(M^2)-\pi(M)\gg \frac{M^2}{\log M},
\]
equation (7) follows. ∎

### Corollary 5. The \(13\)-clock is polylogarithmic — PROVED

Under the same hypotheses,
\[
\boxed{
C_N(13)=O\!\left((\log U_N)^3(\log\log U_N)^3\right).
} \tag{10}
\]

**Proof.** Saturation and (7) give
\[
\pi(\ell_N)-O(1)\le B(N-1)
=O((\log M_N)^3).
\]
Thus
\[
\ell_N=O((\log M_N)^3\log\log M_N).
\]
Apply Proposition 1, using \(C_N(13)<U_N\), to obtain
\[
C_N(13)=O((\log M_N)^3(\log\log M_N)^3).
\]
The already available uniform bound \(M_N\le U_N^{13/4}\) converts this to (10). This use of the older polynomial bound avoids circularity. ∎

### Corollary 6. Subcubic maximum for \(e=13\) — PROVED using the established analytic lemmas

For every \(\varepsilon>0\),
\[
\boxed{
M_N\le U_N^{1+\rho_0+\varepsilon}
\quad\text{eventually},\qquad \zeta(\rho_0)=5/3.
} \tag{11}
\]

Here are the hypotheses and chain of the slow-emitter removal argument.

Take
\[
D'=\mathbb N\setminus(3\mathbb N\cup4\mathbb N\cup5\mathbb N),
\qquad \operatorname{dens}(D')=2/5.
\]
The only emitter in \(D'\) is \(13\). Its finite-horizon count is polylogarithmic by (10). Saturation bounds the large-prime outputs of every other source by zero.

The rank induction of ANS-061, §5.1, therefore gives, for \(x\in D'\),
\[
\Omega(x)\le k
\quad\Longrightarrow\quad
F_N(x)\le L_k,
\]
where
\[
\log L_k
=O\!\left(\log\log U_N+k^2+k\log\log\log U_N\right).
\]
At \(k=\lceil11\log\log N\rceil\), the unconditional occupancy envelope bounds the number of these low-rank \(D'\)-occurrences by
\[
(U_N+1)\exp(O((\log\log N)^3))
=(U_N+1)N^{o(1)}.
\]
Crossing their counter levels consequently gives, for every fixed \(\delta<2/5\),
\[
C_N(x)\le\kappa P_N(x)+B_N,\qquad
\kappa=\frac{1-\delta}{\delta},\qquad
B_N\le(U_N+1)N^{o(1)}.
\]

Choose \(r>\rho_0\), then \(\delta\) close enough to \(2/5\) that
\[
\kappa(\zeta(r)-1)<1.
\]
The established divisor majorant, harmonic transfer, and return lemmas give
\[
\mathcal H_N\le(U_N+1)^rN^{o(1)},\qquad
\mathcal H_{G,N}\le(U_N+1)N^{o(1)},
\]
\[
M_N\le16T_N^2\mathcal H_{G,N}\mathcal H_N
\le(U_N+1)^{1+r}N^{o(1)}.
\]
Since \(N\le M_N\mathcal H_N\), one obtains \(\log N=O(\log U_N)\). Letting \(r\downarrow\rho_0\) proves (11).

Finally,
\[
\zeta(2)
<
\sum_{n=1}^{10}\frac1{n^2}+\frac1{10}
=\frac{2095337}{1270080}
<\frac53,
\]
so \(\rho_0<2\).

Together with ANS-055 and ANS-061, this proves the first-line theorem.

### Why this argument still fails for \(e=14\)

The completed-\(p\) profile
\[
c=(1,1,3,4,4),\qquad y=(8,9,12,14,15)
\tag{12}
\]
has four admissible compulsory product visits.

It produces neither all of \(8,9,10\) before the second \(q\)-visit nor \(14\) before the fourth \(q\)-visit. Its \(14\) is produced with \(C(q)=4\).

Therefore reaching a horizon at which \(q\) has four visits does not ensure that this \(14\) has already occurred. The exact failing step is the analogue of (9).

The independent enumeration found nine completed-\(p\) profiles for \(e=13\), all satisfying Lemma 3, and twelve for \(e=14\), eight of which fail its analogous dichotomy.

## 5. Exact birth accounting for \(3,4,5,6\)

### 5.1 Composite-event variables

At a source position \(t\ge6\), put
\[
x=a(t),\qquad j=C_t(x),\qquad
d=\sum_{\substack{r\mid x\\3\le r<x}}C_t(r).
\]
Then, unconditionally,
\[
a(t+1)=
\begin{cases}
2+j+d,&x\text{ odd},\\
4+j+d,&x\text{ even}.
\end{cases} \tag{13}
\]

At source horizon \(H\), let \(J^{\mathrm o}_{j,d}(H)\) and \(J^{\mathrm e}_{j,d}(H)\) count such events from odd and even **composite** sources.

Define
\[
\begin{aligned}
B_3&=J^{\mathrm o}_{1,0},\\
B_4&=J^{\mathrm o}_{1,1}+J^{\mathrm o}_{2,0},\\
B_5&=J^{\mathrm o}_{1,2}+J^{\mathrm o}_{2,1}
       +J^{\mathrm o}_{3,0}+J^{\mathrm e}_{1,0},\\
B_6&=J^{\mathrm o}_{1,3}+J^{\mathrm o}_{2,2}
       +J^{\mathrm o}_{3,1}+J^{\mathrm o}_{4,0}
       +J^{\mathrm e}_{1,1}+J^{\mathrm e}_{2,0}.
\end{aligned} \tag{14}
\]
These thirteen classes exhaust composite predecessors of the four outputs. They are necessary event classes, not freely realizable source populations.

### 5.2 Prime order states and their exact reduction

Fix a sufficiently large prime cutoff \(P\), and define
\[
\pi_P(x)=\max(0,\pi(x)-\pi(P-1)).
\]

A prime’s current arrival history can be recorded as a word:

- with three emitters, the letters are \(3,4,5,*\), each used at most once;
- with four emitters, they are the four emitter labels, each used at most once.

Here \(*\) denotes the single possible nonemitter arrival. There are 64 nonempty partial words in either case.

For the birth counts, the word matters only through its length. Furthermore, the delivered emitter subset is determined by the prime’s value and the current frontiers.

At arrival horizon \(H\), sort the emitter frontiers
\[
C_{H-1}(e)+b_e
\]
as
\[
L_1\ge\cdots\ge L_h.
\]

With three emitters, let \(A_k(H)\), \(0\le k\le3\), count primes having their extra arrival and exactly \(k\) compulsory arrivals by \(H\). Then
\[
0\le A_k\le\pi_P(L_k)-\pi_P(L_{k+1})
\qquad(1\le k\le3), \tag{15}
\]
where \(\pi_P(L_4)=0\). Also \(A_0\ge0\).

If \(Q_j(H)\) counts primes at least \(P\) with at least \(j\) visits, then exactly
\[
\boxed{
\begin{aligned}
Q_1&=\pi_P(L_1)+A_0,\\
Q_2&=\pi_P(L_2)+A_1,\\
Q_3&=\pi_P(L_3)+A_2,\\
Q_4&=A_3.
\end{aligned}} \tag{16}
\]
Indeed, an extra arrival raises a prime with \(k\) compulsory arrivals from \(k\) to \(k+1\) visits.

With four emitters, saturation instead gives
\[
\boxed{Q_j=\pi_P(L_j)\qquad(1\le j\le4).} \tag{17}
\]

### 5.3 The requested finite accounting system

After absorbing finitely many initial and small-prime contributions into fixed constants \(\kappa_v\), the three-emitter system is
\[
\boxed{
\begin{aligned}
U_{H+1}&=\kappa_3+\pi_P(L_1)+A_0+B_3,\\
V_{H+1}&=\kappa_4+\pi_P(L_2)+A_1+B_4,\\
Z_{H+1}&=\kappa_5+\pi_P(L_3)+A_2+B_5,\\
Y_{H+1}&=\kappa_6+A_3+B_6.
\end{aligned}} \tag{18}
\]
For four emitters it is
\[
\boxed{
C_{H+1}(j+2)=\kappa_{j+2}+\pi_P(L_j)+B_{j+2},
\qquad 1\le j\le4.
} \tag{19}
\]

Additional constraints include
\[
\sum_{k=0}^3 A_k\le U_{H+1}+O(1),\qquad
A_3\le B(H)=O(\sqrt U\log U), \tag{20}
\]
the bounds (15), all ordered-clock inequalities, the local composite histories, and the source-indexed crossing and return inequalities listed in §2.

In particular, \(A_0\) is the current advance backlog. It is not the cumulative number of advance births.

These formulas give the exact finite-dimensional birth accounting requested. They do **not** determine the thirteen composite-event variables. Their suppliers, proper-divisor histories, and immediate-successor adjacency belong to the unclosed part of the recurrence.

## 6. What a fast core clock must contain

### 6.1 Frontier multiplicity

Before a source event, sort the three core frontiers as
\[
L_1\ge L_2\ge L_3.
\]
Every proper divisor \(r\ge5\) below \(L_k\) has at least \(k\) previous visits. Hence
\[
k\,\#\{r\mid x:5\le r<x,\ r\le L_k\}\le d. \tag{21}
\]

Consequently:

- every sufficiently late composite predecessor of \(4\) has all prime factors \(>L_2\);
- every sufficiently late odd composite predecessor of \(5\) has all prime factors \(>L_3\);
- an even predecessor of \(5\) is a first visit, and after removing its factor \(2\), all remaining prime factors exceed \(L_1\).

These are unconditional statements after the specified small-counter thresholds.

### Theorem 7. Structure of fast-\(4\) births — PROVED

Fix \(c>0\), \(0<\eta<1\), and a subcubic \(F_7\) branch—now every branch except possibly \(E=\{3,4,5,14\}\).

At every sufficiently large horizon satisfying
\[
V_N\ge cU_N\log U_N,
\]
among the last \((1-\eta)V_N+O(1)\) occurrences of \(4\), all but at most \(3U_N+O(1)\) have predecessors \(pq\) such that:

1. \(p,q\) are distinct odd primes;
2. this is the first visit to \(pq\);
3. one factor has exactly one previous visit and the other is unseen;
4. for a constant \(c_1>0\),
   \[
   pq\ge c_1U_NV_N.
   \]

Their suppliers have rank at least
\[
(1-o(1))\frac{\log U_N}{\log\log U_N}.
\]

**Proof.** During the selected clock segment, the current \(4\)-count is at least \(\eta V_N-O(1)\). Prime inversion gives
\[
U_t\asymp_{c,\eta}U_N.
\]
Also \(V_t>U_t\) eventually. Thus \(L_2\ge U_t+2\), and every factor of a composite-\(4\) predecessor exceeds \(U_t+2\).

The subcubic bound forces such a composite to be a semiprime.

There are at most \(U_N+O(1)\) prime predecessors, because every prime supplying a second-visit \(4\) previously supplied a \(3\).

A composite second visit producing \(4\) has \(d=0\). Its first visit therefore produced \(3\). These events number at most \(U_N\).

A first-visit square producing \(4\) has its prime factor visited once. There is at most one such square per visited prime, hence at most \(U_N+O(1)\).

Every remaining predecessor is a first-visit distinct-prime product with
\[
C(p)+C(q)=1.
\]
The visited factor exceeds \(U_t+2\), while the unseen factor exceeds the largest frontier, in particular \(V_t+4\). This proves the product lower bound.

For its supplier \(y\),
\[
F(y)=pq+1\gg U_N^2\log U_N.
\]
The established factorial counter majorant
\[
F(y)\le U_N^{1+o(1)}(k+1)q_0^k k!,
\qquad k=\Omega(y),
\]
then gives the asserted rank lower bound. ∎

In particular,
\[
\boxed{V_N\ge cU_N\log U_N\Longrightarrow
M_N\gg_c U_N^2\log U_N}
\tag{22}
\]
in every subcubic branch. This remains compatible with \(M_N\le U_N^{1+\rho_0+\varepsilon}\).

The local history
\[
C(p)+C(q)=(1,4,4,6),\qquad
\text{outputs }(4,8,9,12) \tag{23}
\]
shows why these first-\(4\) products need not later charge \(3,5,\) or \(6\). With four emitters, append count \(8\), output \(15\). Both histories admit compulsory labels in the required stream orders.

### 6.2 A fast \(5\)-clock

Suppose
\[
Z_N\ge cU_N\log U_N,\qquad V_N=o(Z_N).
\]
In a final fixed fraction of the \(5\)-clock, \(U_t\asymp U_N\), and the ordered-clock inequality gives
\[
V_t\ge\pi(U_t)-O(1)\gg U_N/\log U_N.
\]
Thus \(L_3\gg U_N/\log U_N\).

In a subcubic branch, odd composite predecessors are semiprimes; even ones are \(2p\) or \(2pq\). Repeated odd predecessors can be charged injectively to an earlier \(3\) or \(4\), so there are at most \(U_N+V_N\) of them. Prime predecessors and first-visit squares contribute only \(O(U_N)\).

Therefore almost all selected births are first visits of:

- distinct-prime products with factor counts \((2,0)\) or \((1,1)\);
- \(2p\), with \(p\) unseen;
- \(2pq\), with the odd prime factors unseen.

All except \(2p\) have size \(\gg U_N^2\) and consequently require growing-rank suppliers. The \(2p\) exception is genuine.

For every admissible fourth emitter, the local \(2p\) history
\[
C(p)=(0,0,1,1,1,2,4,4),
\]
\[
\text{outputs }(5,6,8,9,10,12,15,16) \tag{24}
\]
survives. Four compulsory labels can be assigned at visit indices \(3,6,7,8\). Thus the proposed removal of this exception is false in the local model.

### 6.3 A necessary supplier-mass bound, including the \(2p\) exception

The following estimate improves the crude \(\log\log U/\log U\) thinness factor when targets are rough and polynomially bounded.

**Lemma 8 — PROVED.** For each fixed \(A>1\), uniformly for \(1\le X\le L^A\),
\[
\#\{2\le n\le X:\text{every prime factor of }n>L\}
\ll_A \frac{X}{\log L}. \tag{25}
\]

**Proof.** Such an integer has fewer than \(A\) prime factors. For a fixed number \(r\) of factors, overcount by ordered prime factorizations and choose the last prime last:
\[
\#\{\Omega(n)=r,\ P^-(n)>L,\ n\le X\}
\ll
\frac{X}{\log L}
\left(\sum_{L<p\le L^A}\frac1p\right)^{r-1}.
\]
Partial summation from \(\pi(t)\ll t/\log t\) bounds the reciprocal-prime sum by a constant depending only on \(A\). Sum over the finitely many \(r\). ∎

**Theorem 9 — PROVED in every \(F_7\) branch.** Fix \(c>0\). If
\[
\max(V_N,Z_N)\ge cU_N\log U_N,
\]
select composite predecessors from a final fixed fraction of a corresponding fast clock, and let \(\mathcal Y\) be their supplier set. Put
\[
X_y=\min(M_N,F_N(y)-1),\qquad
W=\sum_{y\in\mathcal Y}X_y.
\]
Then
\[
\boxed{W\gg_c U_N(\log U_N)^2.} \tag{26}
\]

**Proof.** Prime predecessors account for at most \(U_N+O(1)\) births, so the selected composite births number \(\gg U_N\log U_N\).

For the \(4\)-clock, their prime factors exceed a fixed positive multiple of \(U_N\). For the \(5\)-clock, the odd predecessors, and the odd parts of even predecessors, have all prime factors \(\gg U_N/\log U_N\).

The universal maximum bound \(M_N\le U_N^{13/4}\) places all these targets in a fixed-power range of their roughness threshold. Lemma 8, also applied to twice a rough integer, bounds the available targets below \(X_y\) by
\[
O_c(X_y/\log U_N).
\]
Each supplier has distinct outputs. Summing proves (26). ∎

Thus \(2p\) escapes the quadratic **individual target-size** bound, but not the aggregate counter-mass requirement.

## 7. The finite system still permits fast clocks

### 7.1 Explicit fast-\(4\) accounting family

Fix \(0<\theta\le1\), and use a large integer parameter \(X\). Set
\[
U=X,\qquad V=p_{\lfloor\theta X\rfloor}-4,\qquad
Z=\lceil(\log X)^2\rceil,\qquad Y=X.
\tag{27}
\]
With four emitters, set the fourth count to a slowly divergent polylogarithmic quantity, for example \(\lceil\log\log X\rceil\).

Set all current extra-prime cohort variables to zero. Define the composite birth variables by subtracting the prime contributions in (18) or (19). They are nonnegative for sufficiently large \(X\), and
\[
\pi(D)=\lfloor\theta X\rfloor,
\]
\[
B_3=(1-\theta)X+O(1),\qquad
B_4=V-O(X/\log X)\sim V.
\tag{28}
\]

The mass is carried by first-visit composite-\(4\) events. Prefix \((4)\) of (23) supplies the relevant local event.

This family respects the new fourth-clock bounds, the completed-prime scalar bounds, and the established maximum and time exponents. At \(\theta=1\), it permits the frontier term to account for all but \(O(1)\) of \(U\).

It follows that **no coefficient strictly below \(1\)** for \(\pi(D)/U\) is forced by this accounting system.

### 7.2 Explicit fast-\(5\) accounting family

Instead take
\[
U=X,\qquad
V=\pi(X+2),\qquad
Z=p_{\lfloor\theta X\rfloor}-2,\qquad Y=X.
\tag{29}
\]
Again use a polylogarithmic fourth count if present and zero current extra-prime variables.

The prime contributions leave nonnegative residuals, with
\[
B_4=O(1),\qquad B_5\sim Z.
\]
The \(5\)-mass can be assigned in the accounting projection to early \(2p\) prefixes.

There is an additional chronological requirement in the three-emitter branch. The common core frontier is now of order \(U/\log U\), so roughly \(U/(\log U)^2\) primes have three compulsory visits. Only \(O(\sqrt U\log U)\) can already have completed their lifetimes. Almost all the remainder must therefore await a fourth, nonemitter arrival. If that arrival follows compulsory completion, its supplier must lie outside the core emitter multiples.

This debt is not optional. It is also not bounded sufficiently by the existing return estimates.

### 7.3 What these families do not establish

These are exact solutions of the displayed birth accounting, with compatible scalar growth bounds. They are **not** counter arrays satisfying every source-indexed inequality, and are **not** globally synchronized recurrence histories.

In particular, no suppliers realizing all the residual composite births have been constructed. Therefore the statement

> “The finite birth equations permit a fast clock”

is proved, whereas

> “A fast clock can persist in an actual \(F_7\) world”

remains unresolved.

### 7.4 Applying the return lemma

For the supplier set in Theorem 9, the established joint return inequality is
\[
K\le
\sum_{y\in\mathcal Y}b_G(X_y)
+\frac{\mathcal H_{G,N}}Q\,W
+A_N(Q), \tag{30}
\]
where \(K\) counts all relevant supplier-source events through \(N-2\).

Even if \(W\le RK\), the standard absorption gives only
\[
K\le2A_N(\lceil4R\mathcal H_{G,N}\rceil). \tag{31}
\]
There is no available upper bound making the right side too small.

For example, the scalar projection
\[
\begin{aligned}
&M,J,K,A(Q)\asymp U^2(\log U)^2,\qquad W=2K,\\
&\mathcal H,\mathcal H_G\asymp U(\log U)^2,\qquad
N\asymp U^2(\log U)^4
\end{aligned} \tag{32}
\]
is compatible with:

- the subcubic maximum bound;
- the harmonic-square time bound;
- the return inequality;
- the new lower bounds \(M\gg U^2\log U\) and \(W\gg U(\log U)^2\).

Again, (32) is only a projection.

A sufficient missing estimate for frontier negligibility would be an upper bound
\[
W=o(U(\log U)^2)
\]
for these selected fast-clock supplier families. Nothing established here supplies it.

## 8. Candidate facts and surviving relaxations

| Candidate investigated | Verdict |
|---|---|
| \(V,Z\le U+1\), or even \(V,Z=O(U)\) | **CONJECTURAL.** Holds in the tested actual prefix; violated by the accounting projections. No proof obtained. |
| The fourth emitter itself might have a frontier comparable to \(U\log U\) | **EXCLUDED.** Proposition 1 and the completed-prime bound prove \(C(e)=o(U)\) in every four-emitter case. |
| All fast-\(4\) composite predecessors have bounded rank only | **STRENGTHENED.** In subcubic branches, they are semiprimes; almost all fast-\(4\) births have the precise first-visit structure of Theorem 7. |
| Early \(2p\) predecessors of \(5\) disappear under four emitters | **FALSE in the local model.** The universal history (24) survives. |
| Completed-\(p\) products have a useful second-/fourth-visit dichotomy | **PROVED for \(e=13\).** It closes that analytic exception. **FALSE for \(e=14\)** by (12). |
| Roughness gives only a \(\log\log U/\log U\) density saving | **STRENGTHENED.** In the polynomial range, Lemma 8 gives \(O(1/\log U)\). |
| The return bound makes the required fast-clock traffic impossible | **UNRESOLVED.** Equation (32) still survives. |

The surviving historical relaxations are as follows.

| Model family | Retained information | Missing property of the actual recurrence |
|---|---|---|
| Projected \(q^2,2q,pq\), completed-\(p\), and adjoining \(p^2q\) histories | Exact local divisor counters and compulsory visits | Suppliers for extra arrivals and a single global successor sequence |
| Joint labelled \(q,2q,pq,q^2\) histories | Several simultaneous emitter orders | Global clock magnitudes and the traffic realizing every event |
| Three compulsory prime visits followed by a delayed fourth arrival | Prime cap and compulsory labels | A bound on the delay and an actual late supplier |
| Fresh-product histories \((3,6,9,12)\), \((3,8,9,12)\), and four-emitter extensions | Complete local product histories | An early charge to \(4,5,6\), and production of the fresh product |
| Prefix-only LP witnesses, including \((3)\) and one advance-prime cohort | Finite-horizon arrival balances | Same-horizon completion of future compulsory deliveries |
| Unrestricted advance-prime exponent projection | Established cohort-exponent inequalities | Construction of its high-rank suppliers |
| Externally driven \(6\)-stream | Exact \(6\)-counter and skipped levels | External \(6\)-arrivals; persistent fixed-rank advance domination is already excluded globally |
| Prime-level-only own-event model | Distinct own outputs, level crossing, one free prime slot | Shared proper-divisor traffic and actual successor adjacency |
| Joint-return exponent projections | Return, harmonic, and occupancy inequalities | A sufficiently small occupancy or supplier-mass term |
| ANS-061’s \(e=13,14\) joint witnesses | Failure of the proposed third-visit charge | For \(13\), they do not defeat the new two-horizon argument; for \(14\), the fourth-visit timing obstruction remains |
| New fast-\(4\)/fast-\(5\) accounting families | Exact prime and composite birth balances, slow fourth clock | Global supplier closure and synchronization |

The new results remove some unsupported scalar assignments, but they do not remove the source-augmented fast-clock projections.

## 9. Numerical verification

### 9.1 Actual sequence

The independent C++ generator computed each successor by summing actual divisor counts and subtracting the current occurrence. Literal eligible-history counting independently checked source positions \(2,\ldots,2000\).

The generated range was positions \(1,\ldots,1{,}000{,}002\).

| Executed check | Range or instances |
|---|---:|
| Literal defining recurrence | 1,999 |
| Strict increase of repeated-source outputs | 967,853 |
| Exact parity/visit formula | 999,996 |
| Exact birth identities for \(3,4,5,6\) | 3,999,984 |
| Frontier multiplicity inequalities | 2,999,988 |
| Clock-propagation inequalities underlying Proposition 1 | 19,999,880 |
| Candidate \(V_N,Z_N\le U_N+1\) | Every \(8\le N\le10^6\); no failure |

The clock-propagation checks used fourth streams
\[
e\in\{7,11,13,17,19,23,29,31,37,41\}.
\]
They test the unconditional inequality (2), not the conditional slow-clock conclusion.

| \(N\) | \(U_N\) | \(V_N\) | \(Z_N\) | \(Y_N\) | \(C_N(7)\) | \(M_N\) |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 9 | 10 | 7 | 8 | 7 | 44 |
| 1,000 | 33 | 27 | 26 | 25 | 25 | 247 |
| 10,000 | 147 | 123 | 111 | 111 | 104 | 1,494 |
| 100,000 | 669 | 548 | 498 | 484 | 469 | 9,715 |
| 1,000,000 | 3,455 | 2,805 | 2,546 | 2,419 | 2,327 | 63,231 |

Also,
\[
a(1{,}000{,}001)=8192.
\]

At the final displayed horizon, the composite contributions were
\[
(B_3,B_4,B_5,B_6)=(0,0,63,148).
\]
Thus actual composite-\(4\) and odd composite-\(5\) roughness checks were vacuous. This limitation is explicit.

The actual primes have many nonemitter arrivals. Accordingly, the conditional one-extra-arrival equations were tested through their unrestricted counterpart:
\[
Q_j=\sum_{k,r}\mathbf1_{\{k+r\ge j\}}\,n_{k,r},
\]
with actual \(r\), together with exact emitter-delivery masks. No \(F_7\) cap was imposed on the actual sequence.

### 9.2 Nonvacuous finite-counter checks

Using actual prefix counters at
\[
N=100,\ 1000,\ 2000,
\]
the program evaluated every hypothetical next source \(5\le x\le100000\).

It checked:

- 1,203 composite output-\(4\) candidates;
- 2,787 odd composite output-\(5\) candidates;
- 540 composite output-\(4\) candidates satisfying the finite cubic threshold, all of rank two.

For example, at \(N=1000\), \(x=8989\) is a first-visit output-\(4\) candidate with proper-divisor budget \(1\).

These are counter-lemma checks against actual prefixes, not assertions that the hypothetical appended values are actual continuations.

### 9.3 Local histories and accounting projections

Two independent enumerators agreed on:

- 50 early-\(2p\) profiles across the three-emitter row and nine fourth-emitter rows;
- all nine completed-\(p\) profiles for \(e=13\);
- all twelve completed-\(p\) profiles for \(e=14\).

The \(e=13\) dichotomy had no failures. Its \(e=14\) analogue had eight failures.

Twelve finite accounting projections were checked: fast \(4\) and fast \(5\), three and four emitters, and
\[
U=1000,\ 10000,\ 100000.
\]
They verify the displayed accounting and selected scalar inequalities, not the full recurrence.

The rational comparison proving \(\zeta(2)<5/3\) was also checked exactly.

Programs and results:

- `check063.cpp`, `checks063.txt`
- `profiles063.py`, `profiles063.json`
- `completed063.py`, `completed063.json`
- `accounting063.py`, `accounting063.json`

## 10. Line-specific assessment and remaining gaps

| Passage | Verdict | Assessment |
|---|---|---|
| the request: terminal births \(\le(1-c)U\) should suffice if frontier primes are negligible | **GAP** | Frontier negligibility remains unproved. The accounting family with \(\theta=1\) shows why a terminal deficit alone is insufficient for the displayed system. |
| the request: count \(4\)'s and \(5\)'s exactly | **CORRECT; completed as accounting** | Equations (14)–(20) provide the exact decomposition and prime-order reduction. |
| the request: finite-dimensional birth counts determine fast-clock consistency | **GAP if interpreted as a closed recurrence model** | Composite-source traffic remains unclosed. Both fast-clock projections survive, but actual persistence is unresolved. |
| ANS-061, line 191: “the fourth frontier must be retained” | **CORRECT as the earlier accounting requirement; now sharpened** | Corollary 2 proves that this frontier is eventually smaller than the \(3\)-frontier in every four-emitter case. |
| ANS-061, line 638: “The only remaining admissible cases are \(e=13,14\)” | **CORRECT for that answer; strengthened here** | The two-horizon argument removes \(13\) from the exceptional analytic cases. |
| ANS-061, lines 654–689: failure of the proposed third-visit charge for \(13,14\) | **CORRECT** | That charge still fails. The new proof for \(13\) uses a different dichotomy and a later fourth-visit horizon. |
| Extending Lemma 3 and equation (9) to \(e=14\) | **WRONG in the local model** | Profile (12) produces \(14\) only after the fourth prime visit. |
| ANS-059, lines 609–645: unresolved terminal/return budget | **CORRECT; still unresolved** | The sharper rough-target estimate supplies a necessary mass cost, but not a contradictory upper bound. |

The remaining tasks are now:

1. **All branches:** exclude a persistent fast \(4\)- or \(5\)-clock, or obtain a strict combined deficit in the exact \(3\)-birth identity. The fourth frontier has been removed from this issue.
2. **Three emitters:** control advance backlog, fresh-semiprime births, and delayed fourth prime arrivals with their actual suppliers.
3. **Four emitters with \(e\ne14\):** the maximum is subcubic, but fresh-semiprime and fast-core-clock traffic remain possible under the established estimates.
4. **Four emitters with \(e=14\):** additionally replace the failed fourth-visit charge or obtain another subcubic argument.

## 11. Search record and execution limitations

Prior-work searches were performed on **2026-12-06**, between observed readings **16:32:23 JST** and **16:44:59 JST**, obtained using `TZ=Asia/Tokyo date`.

The queries covered the exact identifier `A384336`, including searches directed at OEIS, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests. The retrieved [OEIS entry](https://oeis.org/A384336) records the recurrence and general infinitude conjecture. The [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) states the full recurrence problem. The searches did not identify an additional relevant proof in arXiv or the targeted repository. This was a limited search, not a novelty certification.

The final artifact verification completed at the observed reading **2026-12-06 16:47:12 JST**.



**The proved advance is the removal of the fourth-frontier obstruction and the analytic exception \(e=13\). Infinitude of occurrences of \(7\), including exclusion of persistent fast core clocks, is not proved.**