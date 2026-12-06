> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). Its Theorem 4 (slow-emitter removal) received a light check by Claude (`ANS-048` §7: no error seen; not a full referee). **The rest is not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

PROVED: Under \(F_7\), for every \(\varepsilon>0\), \(M_N\le U_N^{1+\rho_0+\varepsilon}\) eventually, where \(\zeta(\rho_0)=5/3\), except possibly when the full emitter set is \(\{3,4,5,13\}\) or \(\{3,4,5,14\}\).

## Executive summary

- **Recurrence of \(7\) remains unresolved.** Neither the three-emitter branch nor the four-emitter branch is eliminated.
- **PROVED:** The four-emitter polylogarithmic slow-clock bound extends to \(e=11\) and \(e=17\). Thus, for every admissible \(e\notin\{13,14\}\),
  \[
  \min_{d\in E}C_N(d)=O_E((\log U_N)^2\log\log U_N).
  \]
- **PROVED:** A polylogarithmically slow emitter can be omitted from the density calculation used in the crossing argument. This gives the exponent \(1+\rho_0<3\) in every four-emitter case except \(13,14\), including cases previously classified as non-subcubic.
- **NUMERICAL:** \(1+\rho_0=2.977375433178288304\ldots\). The strict inequality \(1+\rho_0<3\) is proved by a rational bound for \(\zeta(2)\).
- **Frontier audit:** The established bound is \(\pi(d)\le U+O(1)\), not \(\pi(d)=o(U)\). No coefficient strictly below \(1\) is established here. Consequently, a terminal-birth bound \((1-c)U\) alone does not yet contradict \(F_7\).
- **PROVED unconditionally:** Multiple completed emitter deliveries impose stronger restrictions on small-output predecessors. In particular, when \(V\ge U\), a composite predecessor of \(4\) has value \(>U^2\).
- **PROVED:** Such composite predecessors require suppliers of unbounded rank. Under \(F_7\), their supplier rank is at least \((1-o(1))\log U/\log\log U\). A corresponding statement holds for fast-\(5\) events, with an essential \(2p\) exception.
- **NUMERICAL:** An independent generator through position \(1{,}000{,}001\) passed the unconditional checks below. Separate finite-counter tests supplied nonvacuous composite examples.
- **PROVED about the local models:** The proposed third-clock argument fails for \(e=13,14\). Six explicitly checked joint \(q,2q,pq,q^2\) histories retain these failures.
- The remaining obstruction includes both terminal births and potentially large frontier clocks. The new results reduce the analytic exceptions; they do not supply the missing terminal deficit.

## 1. Notation, inputs, and quantifiers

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
U_N=C_N(3),\quad V_N=C_N(4),\quad Z_N=C_N(5),\quad
Y_N=C_N(6),\quad M_N=\max_{t\le N}a(t).
\]
Also put
\[
H_N=\sum_x\frac{C_N(x)}x,\qquad
A_N(Q)=\sum_{x\le Q}C_N(x).
\]

The accepted inputs are recurrence of \(3,4,5,6\), and
\[
C_N(1)=3,\qquad C_N(2)=2\qquad(N\ge5).
\]

Let \(F_7\) mean that \(7\) occurs finitely often. An emitter is a recurring value having no recurring proper divisor. Throughout, \(E\) denotes the **full** emitter set, and
\[
S_E=\bigcup_{e\in E}e\mathbb N.
\]

Every conditional asymptotic assertion below has the following quantifiers: for each fixed hypothetical \(F_7\) world and each stated fixed parameter, there are constants and a threshold after which the assertion holds at every horizon. Constants need not be uniform between hypothetical worlds.

## 2. Consolidated inventory of the five preceding answers

The following inventory consolidates the mathematical constraints, rather than repeating equivalent formulations or numerical tables. “Both” means both possible emitter branches.

### 2.1 Structural, analytic, and chronological constraints

| Constraint already proved | Scope | Location |
|---|---|---|
| \(E=\{3,4,5\}\) or \(E=\{3,4,5,e\}\), where \(e\ge11\) and \(3,4,5\nmid e\). Every recurring value belongs to \(S_E\). | Both | ANS-051, Proposition 1 |
| Every emitter eventually outputs consecutive integers \(j+b_e\), with fixed \(b_e\ge2\), delivering every sufficiently large integer once. | Both | ANS-051, Proposition 1 |
| Every sufficiently large prime has \(3\) or \(4\) lifetime visits; with four emitters it has exactly \(4\). | Both | ANS-051, Proposition 1 |
| If \(c_1\ge\cdots\ge c_h\) are sorted emitter counts, \(C_N(k+2)\ge\pi(c_k(N))-O_E(1)\). For streams consisting of odd primes and \(4\), the explicit correction is \(-2\). | Both; explicit version unconditional | ANS-051, Proposition 2 |
| \(\pi(F_N(x)-1)\le P_N(x)+U_N+3\). Consequently, fixed-rank counters satisfy \(\sup_{\Omega(x)\le K}F_N(x)\ll_K U_N(\log(U_N+2))^K\). | Unconditional | ANS-051, Proposition 3; ANS-057, Proposition 1 |
| For every finite set \(\mathcal P\) of sufficiently large primes, nonemitters collectively output members of \(\mathcal P\) at most \(f|\mathcal P|\) times, where \(f=4-|E|\). Through source horizon \(N\), the corresponding total is at most \(f(U_N+2)\). | Both | ANS-055, Lemma 1 |
| On \(D=\mathbb N\setminus S_E\), every fixed-rank lifetime-counter supremum \(\Gamma_K\) is finite. At each rank, at most \(f\) sources can exceed the localized prime-inversion threshold. | Both | ANS-055, Lemmas 3–4 |
| Removing these exceptional sources and their multiples above a fixed rank loses arbitrarily little density and gives \(\log\Lambda_K=O((K+1)^2)\) on the retained divisor-closed set. | Both | ANS-055, Theorem 5 |
| For every \(\delta<\delta_E\), uniformly in \(x\), \(C_N(x)\le ((1-\delta)/\delta)P_N(x)+B_N\), with \(B_N\le(U_N+1)N^{o(1)}\). | Both | ANS-055, Corollary 7 |
| \(M_N\le U_N^{1+\rho_E+\varepsilon}\), \(H_N\le U_N^{\rho_E+o(1)}\), and the specified growing-rank harmonic mass satisfies \(H_G\le U_N^{1+o(1)}\). Here \(\zeta(\rho_E)=1/(1-\delta_E)\). | Both | ANS-055, Theorem 8 |
| The original outside-\(S_E\) count is \(U^{1+o(1)}\) for fixed rank cutoff. For cutoff \(K=\lceil11\log\log N\rceil\), the proved original-set upper bound is \(U^{1+\rho_E+o(1)}\); the retained-set count is near-linear. | Both | ANS-055, §6 |
| The densities are \(\delta_0=2/5\), and \(\delta_e=2/5-2/(5e)\) for odd \(e\), or \(2/5-4/(15e)\) for even \(e\). The original density exponent is subcubic exactly for admissible odd \(e\ge53\) or even \(e\ge34\). | Both / four emitters | ANS-053, §2 |
| If \(B_N\) counts sufficiently large prime lifetimes completed by \(N-1\), then \(\binom{B_N}{2}\le U+V+Z+C(6)+C(8)+C(9)+C(10)\), hence \(B_N=O(\sqrt U\log U)\). | Both | ANS-051, Theorem 4 |
| With four emitters, \(\min_{e\in E}C_N(e)=O(\sqrt U(\log U)^2)\). For \(e\ge19\), the stronger bound is \(O((\log U)^2\log\log U)\). | Four emitters | ANS-051, Theorem 4; ANS-053, Theorem 8 |
| Advance-prime cohorts force successive \(4\)-, \(5\)-, and completed-prime counts when the relevant emitter frontiers overtake them. If \(A\ge U^{\beta-o(1)}\) persistently and prime values are \(\le U^{\alpha+o(1)}\), then \(\beta\le2^{-1/3}\alpha\). | Three emitters | ANS-057, Propositions 2–3 and Theorem 4 |
| For each fixed \(K\), \(\liminf \log(2+A_K(N))/\log U_N\le2^{-1/3}\). This is a subsequence obstruction, not \(A_K=o(U)\). | Three emitters | ANS-057, Corollary 5 |
| Fresh-composite suppliers have rank at least \((1-o(1))\log U/\log\log U\). The growing-rank advance-prime class with rank cutoff \(\gamma\log U/\log\log U\), \(\gamma<2^{1/3}-1\), cannot dominate persistently. | Three emitters | ANS-057, §5 |
| \(N-2-\log2\le e\,h_{M_{N+1}}H_N^2\), hence \(N\le U^{2\rho_E+o(1)}\). Also \(2a(t+1)\le t+\tau(a(t))^2\). | First inequality unconditional; asymptotic application conditional | ANS-057, §7 |
| If \(d\mid y\), \(d<y\), and \(d\) has output \(w\), then \(y\) cannot output \(w\) later. A fourth prime arrival after all three compulsory arrivals therefore has a supplier outside \(S_{\{3,4,5\}}\). | First statement unconditional; application three emitters | ANS-059, Proposition 9 and Corollary 10 |

### 2.2 Small outputs, terminal counts, and supplier constraints

At a sufficiently late source position, with \(j=C_t(x)\) and
\[
D_t(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_t(d),
\]
the exact formula is
\[
a(t+1)=
\begin{cases}
2+j+D_t(x),&x\text{ odd},\\
4+j+D_t(x),&x\text{ even}.
\end{cases}                                                    \tag{1}
\]

Consequently:

1. A predecessor of \(3\) is fresh and has no previously visited proper divisor \(>1\). Every prime factor of a composite such predecessor exceeds the current \(3\)-frontier.
2. Under a bound \(M_N\le U_N^c\), a sufficiently late predecessor \(x\) of fixed \(v\), at its \(j\)-th visit, satisfies
   \[
   \Omega(x)<c(v-1-j).
   \]
3. In the three-emitter branch, predecessors of \(3,4,5,6\) have rank at most \(2,5,8,11\). Even predecessors of \(5,6\) are \(2p\) or \(2pq\).
4. In every branch, the previously available uniform maximum exponent \(13/4\) gives rank bounds \(3,6,9,12\).
5. A late first-visit predecessor of \(4\) in the three-emitter branch has one visited proper divisor, a prime \(p\) visited once. Its possible forms are
   \[
   p^a\ (2\le a\le5),\qquad p^a q\ (1\le a\le3),\qquad pqr,
   \]
   with the other prime factors unseen. A second-visit predecessor is a prime or a semiprime with unseen prime factors.

These are ANS-059, §§2–3.

Further established constraints are:

| Constraint | Scope and source |
|---|---|
| Late fresh composite predecessors of \(3\) are semiprimes whenever the maximum bound is subcubic. | ANS-053, Corollary 5; ANS-055, §7.1 |
| The terminal identity uses the current advance backlog, or cumulative advance births minus the caught-up count. The caught-up count is at most \(V_N\). | Three emitters; ANS-057, §6.1; ANS-059, Proposition 11 |
| Extra prime arrivals equal completed fourth visits plus pending arrivals. Pending arrivals cannot be charged to \(C_N(6)\). | Three emitters; ANS-053, §4.2 |
| Only \(O(\sqrt{U\log U})\) fresh composite predecessors counted by \(N\) can already have received any compulsory product delivery. | Three emitters; ANS-055, §7.3 |
| Large distinct-prime products have lifetime multiplicity at most \(15\); squares at most \(10\). Their nonemitter arrivals have aggregate bound \(O(U\log^2 U)\). | Three emitters; ANS-055, §7.4 |
| For terminal suppliers \(y\), the exact bound is a sum of \(\min\{\text{own visits},\text{available distinct terminal output values}\}\). Thinness bounds counter mass, not automatically own visits. | ANS-057, §6.2–6.3 |
| The joint return inequality has one global occupancy term: \(K\le\sum_y b_G(X_y)+(H_G/Q)\sum_yX_y+A_N(Q)\). | Unconditional; ANS-059, Proposition 6 |
| For nonemitters ordered by descending counters, \(\sum_{i\ge2}\pi_{P_0}(F_N(y_i)-1)\le\sum_iP_N(y_i)\). | Three emitters; ANS-059, Proposition 8 |
| The \(6\)-stream outputs \(4+j+U_t\); prime levels partition into its prime outputs and levels skipped at \(3\)-events. Persistent fixed-rank domination is impossible, and a horizon with \(6\)-supplied advance births \(\ge cU\) requires \(C(6)=\Theta_c(U\log U)\), overwhelmingly supplied by non-prime predecessors. | ANS-057, §8 |

The local-history exclusions and surviving models are recorded in §7 below. None of their existence statements asserts existence of an \(F_7\) trajectory.

## 3. The frontier issue is still real

### 3.1 Exact accounting

Define the three core frontiers at source horizon \(H\) by
\[
D_H=\max\{U_H+2,V_H+4,Z_H+2\}.
\]
In the three-emitter branch, let \(I_N\) count cumulative advance-prime births whose first successor \(3\) is at most \(N\), and let \(R_N\) count those primes already overtaken by \(D_{N-2}\). Let \(S_{2,N}\) count fresh-semiprime predecessors of \(3\).

Then
\[
\boxed{
U_N=\pi(D_{N-2})+I_N-R_N+S_{2,N}+O(1).
}                                                               \tag{2}
\]

Indeed, every sufficiently large prime up to \(D_{N-2}\) has appeared by \(N-1\); any visited prime above it belongs to the current advance backlog. First prime visits give distinct \(3\)'s by \(N\). Subcubic rank reduction accounts for the remaining predecessors.

In particular,
\[
\boxed{\pi(D_{N-2})\le U_N+O(1).}                                \tag{3}
\]
Prime inversion gives
\[
D_{N-2}=O(U_N\log U_N),
\]
but neither statement gives a coefficient below \(1\) in (3).

This is not merely a missing manipulation of logarithms. The frontier and ordered-clock inequalities themselves permit the scalar assignment
\[
U=X,\qquad V=p_{\lfloor\theta X\rfloor}-4,\qquad
Z=\lfloor\log\log X\rfloor,
\quad 0<\theta\le1.
\]
Here \(p_j\) is the \(j\)-th prime, and
\[
\pi(\max(U+2,V+4,Z+2))=\lfloor\theta X\rfloor
\]
eventually. The ordered-clock lower bounds are compatible with these quantities.

This is a counterexample to an inference from those inequalities, **not** a recurrence trajectory.

Therefore:

- \(D=U^{1+o(1)}\) does not imply \(\pi(D)=o(U)\).
- A bound \(I_N+S_{2,N}\le(1-c)U_N\) along a subsequence is sufficient **if** \(\pi(D_{N-2})=o(U_N)\) there.
- Without frontier control, that terminal bound alone is insufficient.
- More generally, bounds \(\pi(D)\le\theta U+o(U)\) and \(I+S_2\le(1-\theta-c)U\) would suffice.

With four emitters, replace \(D_H\) by
\[
D_H^E=\max_{e\in E}(C_H(e)+b_e)
\]
after stabilization. Saturation removes advance primes, but the fourth frontier must be retained. In the two exceptional cases \(e=13,14\), rank-three fresh predecessors must also remain in the terminal count.

### 3.2 A frontier-sensitive predecessor lemma — PROVED unconditionally

At source position \(t\), sort
\[
U_{t-1}+2,\quad V_{t-1}+4,\quad Z_{t-1}+2
\]
as
\[
L_1\ge L_2\ge L_3.
\]

Every proper divisor \(d\ge5\) of \(x=a(t)\) satisfying \(d\le L_k\) has at least \(k\) visits before \(t\). Each of the corresponding streams has delivered \(d\); because \(d\ne x\), its delivery cannot be the current position.

Hence
\[
\boxed{
k\,\#\{d\mid x:5\le d<x,\ d\le L_k\}\le D_t(x).
}                                                               \tag{4}
\]

This gives the following stronger consequences.

**Composite predecessor of \(4\).** If \(U_{t-1}\ge2\) and \(a(t+1)=4\), then
\[
\boxed{x>L_2^2.}                                                 \tag{5}
\]
The source is odd by (1), and \(3\nmid x\), since two previous \(3\)'s would already exceed its proper-divisor budget \(D_t(x)\le1\). Every prime factor is therefore at least \(5\). A factor at most \(L_2\) would contribute at least two visits, impossible. Since \(x\) is composite, (5) follows.

In particular,
\[
V_{t-1}\ge U_{t-1}=u
\quad\Longrightarrow\quad x>(u+2)^2.                             \tag{6}
\]

**Odd composite predecessor of \(5\).** If \(U_{t-1}\ge3\), then
\[
\boxed{x>L_3^2.}                                                 \tag{7}
\]
Now \(D_t(x)\le2\), so three deliveries of a prime divisor are impossible.

**Even predecessor of \(5\).** Apart from the fixed initial source \(4\), equation (1) forces a first visit with \(D_t(x)=0\). Once \(U,V\ge1\), write \(x=2z\), with \(z\) odd. Then either
\[
\boxed{x=2p,\quad p>L_1\text{ prime},}                            \tag{8}
\]
or
\[
\boxed{x>2L_1^2.}                                                \tag{9}
\]
Every prime factor of composite \(z\) must exceed \(L_1\).

The exception (8) cannot be discarded.

### 3.3 Consequences for fast frontier clocks

Suppose \(Z_{t-1}\ge U_{t-1}=u\). The unconditional second-clock inequality gives
\[
V_{t-1}\ge\pi(u)-2.
\]
Therefore
\[
L_3\ge\pi(u)-O(1)\gg u/\log u.
\]
By (7)–(9), every composite predecessor of such a \(5\), except \(2p\), has size
\[
x\gg u^2/\log^2u.                                                \tag{10}
\]

Let \(y=a(t-1)\) supply this predecessor. Then
\[
F_{t-1}(y)=x+1.
\]
For every fixed \(K\), the unconditional fixed-rank bound
\[
\sup_{\Omega(y)\le K}F_{t-1}(y)\ll_K u(\log u)^K
\]
contradicts (6) or (10) for sufficiently large \(u\).

Thus:

> **PROVED unconditionally:** For every fixed \(K\), all sufficiently late composite-\(4\) events with \(V\ge U\), and composite-\(5\) events with \(Z\ge U\) other than \(2p\), have suppliers of rank \(>K\).

Under \(F_7\), the stronger factorial majorant from ANS-055 gives
\[
F_N(y)\le U_N^{1+o(1)}(k+1)q^k k!,
\qquad k=\Omega(y),
\]
for fixed \(q>1\). Comparing with \(u^{2-o(1)}\) proves
\[
\boxed{\Omega(y)\ge(1-o(1))\frac{\log u}{\log\log u}.}             \tag{11}
\]

This applies in **both** emitter branches.

### 3.4 An exact way to locate the unresolved frontier traffic

Let:

- \(H_4(N)\) count sufficiently late composite predecessors of \(4\) with \(V\ge U\) immediately before the event;
- \(H_5(N)\) count sufficiently late composite predecessors of \(5\), other than \(2p\), with \(Z\ge U\);
- \(Q_5(N)\) count the corresponding \(2p\) predecessors.

Then
\[
\boxed{
V_N\le2U_N+H_4(N)+O(1),\qquad
Z_N\le2U_N+H_5(N)+Q_5(N)+O(1).
}                                                               \tag{12}
\]

**Proof.** If \(V_N\le U_N\), the first assertion is immediate. Otherwise start at the last crossing from \(V\le U\). Subsequent composite-\(4\) arrivals belong to \(H_4\). All prime-produced \(4\)'s together number at most \(U_N\), because each such prime previously produced a first-visit \(3\). The count at the crossing is at most \(U_N+O(1)\). This proves the first inequality. The same argument for \(Z\), partitioning composite predecessors into the two stated classes, proves the second. ∎

Consequently,
\[
H_4+H_5+Q_5=o(U\log U)
\quad\Longrightarrow\quad
\pi(D)=o(U).                                                     \tag{13}
\]

Equation (11) locates most of the problematic traffic at growing-rank suppliers. It does not bound its total amount. Equation (8) leaves an additional doubled-prime mechanism. No estimate sufficient for (13) was obtained.

## 4. A stronger four-emitter slow-clock theorem

Assume throughout this section
\[
F_7,\qquad E=\{3,4,5,e\}.
\]
All sufficiently large primes have exactly four visits.

Let
\[
B(n)=\#\{p\ge P:p\text{ prime and its lifetime finishes by }n\},
\]
with a sufficiently large fixed cutoff \(P\).

### 4.1 Completed-prime product histories

Fix sufficiently large primes \(p<q\), and suppose every visit to \(p\) precedes every visit to \(pq\). At the \(j\)-th product visit, write \(c_j=C(q)\). Its output is
\[
y_j=6+j+c_j,\qquad 0\le c_j\le4.                                \tag{14}
\]

There are four distinct compulsory product visits. The \(k\)-th selected compulsory visit must have \(c_j\ge k\). Extra product visits are permitted.

Only finitely many forbidden values are used below. Choose the time cutoff after their final occurrences, then choose \(p,q\) beyond the finite initial segment. This does not assume that the entire tail lies in \(S_E\).

### Lemma 1. The case \(e\ge17\) — PROVED

The first six product visits satisfy
\[
\boxed{
(c_1,\ldots,c_6)=(1,1,1,2,4,4),\qquad
(y_1,\ldots,y_6)=(8,9,10,12,15,16).
}                                                               \tag{15}
\]

In particular, \(8,9,10\) are produced before the second visit to \(q\).

**Proof.** The values \(7,11,13,14\) are forbidden for every admissible \(e\ge17\).

At the first visit, \(c_1=0,4\) gives forbidden \(7,11\). If \(c_1=3\), at most two visits can occur: the only continuation uses \(c_2=4\), output \(12\), after which output \(13\) is forced. If \(c_1=2\), the possible continuations likewise terminate before four compulsory visits: at visit \(3\), counts \(2,4\) give \(11,13\), while count \(3\) gives \(12\) but makes visit \(4\) forbidden. Therefore \(c_1=1\).

The same continuation check forces \(c_2=1\) and \(c_3=1\). At visit \(4\), only \(c_4=2\) avoids \(11,13,14\). A fifth visit is necessary because the third and fourth compulsory labels remain. At visit \(5\), counts \(2,3\) give forbidden \(13,14\), so \(c_5=4\). A sixth visit is necessary for the fourth compulsory label, and \(c_6=4\). ∎

This repairs the restriction \(e\ge19\) in the earlier argument: uniqueness of the **entire** history is unnecessary. The common prefix suffices.

### Lemma 2. The case \(e=11\) — PROVED

The complete product histories are exactly the following five projected profiles.

| \(c\)-profile | Output profile | Outputs before the third \(q\)-visit that will be used |
|---|---|---|
| \(1,1,1,1,1,3,3,4\) | \(8,9,10,11,12,15,16,18\) | \(8,9,10,11\) |
| \(1,1,1,2,4,4\) | \(8,9,10,12,15,16\) | \(8,9,10\) |
| \(1,1,2,2,4,4\) | \(8,9,11,12,15,16\) | \(8,9,11\) |
| \(1,2,2,2,4,4\) | \(8,10,11,12,15,16\) | \(8,10,11\) |
| \(2,2,2,2,4,4\) | \(9,10,11,12,15,16\) | \(9,10,11\) |

**Proof of exhaustiveness.** The five forbidden levels
\[
7,13,14,17,19
\]
cannot all be skipped using only four \(q\)-events. Therefore every own output is below \(19\).

The fourth compulsory visit has \(c=4\), hence output \(j+10\). Its possible ranks are \(5,6,8\). Rank \(5\) is impossible: a preceding third compulsory visit would require \(c\ge3\) by rank \(3\), after which rank \(4\) outputs forbidden \(13\) or \(14\).

If the fourth compulsory visit has rank \(6\), the third must be rank \(5\), with \(c_5=c_6=4\). The first four counts are at most \(2\), and the second compulsory label requires \(c_4=2\). The allowed nondecreasing prefixes are precisely
\[
1112,\quad1122,\quad1222,\quad2222.
\]
These give the last four rows. A seventh visit would output \(17\).

If the fourth compulsory visit has rank \(8\), rank \(7\) cannot have count \(4\), since its output would be \(17\). The allowed fifth output then forces \(c_5=1\), so \(c_1=\cdots=c_5=1\). Visits \(6,7,8\) consequently have counts \(3,3,4\). This gives the first row. A ninth visit would output \(19\). ∎

### 4.2 Charging to a clock other than the fastest ones

Saturation and prime crossing give
\[
C_N(8)\ll_E(V_N+1)\log(V_N+2),
\]
\[
C_N(9)\ll_E(U_N+1)\log(U_N+2),
\]
\[
C_N(10)\ll_E(Z_N+1)\log(Z_N+2).                                  \tag{16}
\]
The respective proper-divisor counts are \(5+V_N\), \(3+U_N\), and \(5+Z_N\). Nonemitters have only boundedly many prime outputs.

Associate the output values
\[
9,\ 8,\ 10,\ 11
\]
with emitter clocks
\[
3,\ 4,\ 5,\ 11,
\]
respectively.

For \(e=11\), every row in Lemma 2 supplies, before the third \(q\)-visit, values associated with at least three distinct emitters. Thus, whatever the two fastest emitters are at a later horizon, at least one supplied value has count bounded by
\[
O_E((c_3+1)\log(c_3+2)).
\]

For \(e\ge17\), Lemma 1 supplies \(8,9,10\) before the second \(q\)-visit. Whatever the fastest emitter is, at least one of these values has its associated clock at most \(c_2\).

### Theorem 3. Extended polylogarithmic bound — PROVED

For every admissible \(e\notin\{13,14\}\),
\[
\boxed{B(n)=O_E((\log M_n)^2),}                                  \tag{17}
\]
and
\[
\boxed{
\min_{d\in E}C_n(d)
=O_E((\log U_n)^2\log\log U_n).
}                                                               \tag{18}
\]

**Proof.** Put \(M=M_n\). Choose the first later horizon \(N\) at which
\[
c_k(N)=M^2,
\qquad
k=
\begin{cases}
3,&e=11,\\
2,&e\ge17.
\end{cases}
\]
Such a horizon exists because every emitter recurs, and this integer order statistic increases by at most one per step. For \(k\ge2\), \(c_k(n)\le M_n\): among two emitters, at least one has its latest source before position \(n\), so its output is already visible.

Every prime \(M<q\le M^2\) has at least \(k\) compulsory visits by \(N-1\). For every \(p\) counted by \(B(n)\), all \(p\)-visits precede all \(pq\)-visits, because \(pq>M_n\). Lemmas 1–2 therefore supply a charge by horizon \(N\).

Products belonging to different pairs \((p,q)\) are distinct, since \(p\le M<q\). Their charged successor positions are distinct. The preceding clock assignment and (16) yield
\[
B(n)\bigl(\pi(M^2)-\pi(M)\bigr)
\ll_E M^2\log M.
\]
Using
\[
\pi(M^2)-\pi(M)\gg M^2/\log M
\]
proves (17).

Let \(L_n=\min_{d\in E}C_n(d)\). Every sufficiently large prime up to \(L_n\) has received all four compulsory visits by \(n-1\). These are its entire lifetime, so
\[
\pi(L_n)-O_E(1)\le B(n).
\]
Prime inversion gives
\[
L_n=O_E((\log M_n)^2\log\log M_n).
\]
Finally, the **previously established** polynomial maximum bound gives \(\log M_n=O_E(\log U_n)\). This proves (18), without using the improved maximum theorem below. ∎

## 5. Removing a slow emitter from the density calculation

The preceding theorem is more useful than merely another slow-clock estimate.

### Theorem 4. Slow-emitter removal — PROVED

Assume the saturated four-emitter branch. Suppose, for some fixed \(A\),
\[
\min_{e\in E}C_N(e)\le(\log(U_N+2))^A
\]
eventually. Then, for every \(\varepsilon>0\),
\[
\boxed{M_N\le U_N^{1+\rho_0+\varepsilon}}
\quad\text{eventually},\qquad
\zeta(\rho_0)=5/3.                                               \tag{19}
\]

The slow emitter may depend on \(N\).

### 5.1 Uniform counters outside the other three emitter multiples

At a sufficiently large horizon \(N\), choose a slow emitter \(s=s_N\). It cannot be \(3\), because \(U_N\) eventually exceeds every fixed power of \(\log U_N\).

Put
\[
E'=E\setminus\{s\},\qquad D'=\mathbb N\setminus S_{E'},\qquad
w=C_{N+1}(s).
\]
The set \(D'\) is divisor-closed. The only emitter it contains is \(s\).

There is a fixed constant \(A_0\) bounding the lifetime proper-divisor counter of every emitter. Hence
\[
F_{N+1}(s)\le w+A_0.
\]
For every other \(x\in D'\), saturation gives
\[
\pi(F_{N+1}(x)-1)\le P_{N+1}(x)+c_0,                             \tag{20}
\]
with fixed \(c_0\).

Divisor induction and prime inversion now give
\[
\sup_{\substack{x\in D'\\\Omega(x)\le k}}F_{N+1}(x)
\le L_k(w),
\]
where
\[
\log L_k(w)
\le \log(w+A_0+2)
+O_E\!\left(k^2+k\log\log(w+A_0+3)\right).                       \tag{21}
\]

For clarity, one can define \(L_k\) recursively by taking the maximum of \(w+A_0+2\) and a prime-inversion bound with argument \(c_0+2^kL_{k-1}\). Taking logarithms adds
\[
O_E\!\left(k+\log(\log L_{k-1}+k+2)\right)
\]
at step \(k\), proving (21).

Since \(w\) is polylogarithmic in \(U_N\), at
\[
k=\lceil11\log\log N\rceil
\]
equation (21) gives
\[
L_k(w)\le \exp(O_E((\log\log N)^2)).                              \tag{22}
\]

Every occurrence through \(N+1\) of a rank-\(\le k\) value in \(D'\) has its successor bounded by (22), apart from a fixed initial exception. The unconditional occupancy envelope therefore bounds the number of these occurrences by
\[
(U_N+1)\exp(O_E((\log\log N)^3))
=(U_N+1)N^{o(1)}.                                               \tag{23}
\]

### 5.2 The available density is at least \(2/5\)

There are three possibilities.

- If \(s=e\), then \(E'=\{3,4,5\}\), whose complement has density \(2/5\).
- If \(s=4\), the complement of \(3\mathbb N\cup5\mathbb N\) has density \(8/15\). Removing multiples of \(e\) loses at most \(1/e\), so
  \[
  \operatorname{dens}(D')\ge8/15-1/11>2/5.
  \]
- If \(s=5\), similarly
  \[
  \operatorname{dens}(D')\ge1/2-1/11>2/5.
  \]

Thus, for every fixed \(\delta<2/5\), the rank tail and (23) give, uniformly in \(x\),
\[
\boxed{
C_N(x)\le\kappa P_N(x)+B_N,\qquad
\kappa=\frac{1-\delta}{\delta},\qquad
B_N\le(U_N+1)N^{o(1)}.
}                                                               \tag{24}
\]

The test set may change with \(N\). This causes no gap: the crossing argument is applied separately at each horizon, and there are only three possible omitted emitters. All constants can be chosen uniformly over those three choices.

### 5.3 Transfer to the maximum

Here is the analytic chain needed to finish, with the density threshold in (24).

Choose \(r>\rho_0\), and then \(\delta<2/5\) sufficiently close to \(2/5\) that
\[
\kappa(\zeta(r)-1)<1.
\]
Define
\[
W(1)=1,\qquad
W(n)=1+\kappa\sum_{\substack{d\mid n\\d<n}}W(d).
\]
Divisor induction yields
\[
C_N(n)\le B_NW(n),
\]
and the nonnegative divisor-chain expansion gives
\[
\sum_{n\ge1}\frac{W(n)}{n^r}
=\frac{\zeta(r)}{1-\kappa(\zeta(r)-1)}<\infty.                    \tag{25}
\]

The prime-word majorant gives
\[
W(n)\le(1+\kappa)^{\Omega(n)}
\frac{\Omega(n)!}{\prod_p v_p(n)!}.
\]
Consequently, successors of rank \(O(\log\log N)\) values are at most
\[
Q_N=(U_N+1)N^{o(1)}.                                            \tag{26}
\]

To transfer harmonic mass, count source events with rank \(O(\log\log N)\) successors. The rank tail can be made at most \(1/(4h_N)\). Crossing those levels, dividing by the source value, and summing gives
\[
H_N\le2\sum_x\frac{r_N(x)}x+O(\log N).
\]
The selected second successors are at most \(Q_N\), at distinct positions. Splitting sources at \(Q_N\) and using (25) yields
\[
H_N\le(U_N+1)^rN^{o(1)}.                                        \tag{27}
\]

For
\[
G_N=\left\{n:\Omega(n)\le
\left\lceil10\frac{\log N}{\log\log N}\right\rceil\right\},
\]
the same word bound and \(\sum_{p\le N}1/p=O(\log\log N)\) give
\[
H_{G_N}\le(U_N+1)N^{o(1)}.                                      \tag{28}
\]
The standard rank-tail and divisor bounds imply
\[
b_{G_N}(X)\le X/(4T_N),\qquad T_N=\max_{n\le N}\tau(n)=N^{o(1)}.
\]

The unconditional return argument then gives
\[
M_N\le16T_N^2H_{G_N}H_N.                                        \tag{29}
\]
Indeed, apply the return inequality to a source with maximal count \(J_N\), take \(Q=\lceil4T_NH_{G_N}\rceil\), and absorb its two exceptional-output terms, each at most \(J_N/4\). This gives \(J_N\le2A_N(Q)+6\); use \(M_N\le T_NJ_N\) and \(A_N(Q)\le QH_N\).

Equations (27)–(29) imply
\[
M_N\le(U_N+1)^{1+r}N^{o(1)}.
\]
Since \(N\le M_NH_N\),
\[
N\le(U_N+1)^{1+2r}N^{o(1)}.
\]
Therefore \(\log N=O(\log U_N)\), allowing every \(N^{o(1)}\) factor to be replaced by \(U_N^{o(1)}\). Taking \(r\) arbitrarily close to \(\rho_0\) proves (19). ∎

### Corollary 5. The first-line theorem — PROVED

The three-emitter case is covered by ANS-055. In the four-emitter cases \(e=11\) and \(e\ge17\), Theorem 3 supplies the hypothesis of Theorem 4. The only remaining admissible cases are \(e=13,14\).

Furthermore,
\[
\zeta(2)
<
\sum_{n=1}^{10}\frac1{n^2}+\frac1{10}
=\frac{2095337}{1270080}
<\frac53.
\]
Since \(\zeta\) decreases on \((1,\infty)\), \(\rho_0<2\). Thus the maximum bound is genuinely subcubic.

As a consequence, the rank bounds \(2,5,8,11\) for predecessors of \(3,4,5,6\), previously available in the three-emitter branch, now also hold in every four-emitter branch except \(13,14\).

## 6. Why the new four-emitter argument stops at \(13,14\)

The exact failed assertion would be:

> Before the third visit to \(q\), every completed-\(p\) product history outputs a value whose controlling emitter is outside any prescribed pair of fast emitters.

For \(e=13\), take
\[
c=(1,1,3,3,4),\qquad y=(8,9,12,13,15).
\]
Before the third \(q\)-visit, the product outputs only \(8,9\). Both are controlled by the fast pair \(\{4,3\}\).

For \(e=14\), take
\[
c=(1,1,3,4,4),\qquad y=(8,9,12,14,15).
\]
The same obstruction remains.

These are not artifacts of discarding all neighboring stream orders. I searched the joint model with four compulsory labels, imposing for each label
\[
q<2q<pq<q^2,
\]
the exact source-output formulas, and allowed outputs in \(S_E\). For each \(e\in\{13,14\}\) and each fast pair
\[
\{3,4\},\quad\{3,5\},\quad\{4,5\},
\]
a witness survived and was independently replayed.

For example, with fast pair \(\{3,4\}\), the surviving profiles are:

| \(e\) | \(2q\): \(C(q)\) at visits | \(pq\): \(C(q)\) at visits | \(q^2\): \(C(q)\) at visits |
|---|---|---|---|
| 13 | \(1,3,3,4,4\) | \(1,1,3,3,4\) | \(3,4,4,4\) |
| 14 | \(1,3,3,4\) | \(1,1,3,4,4\) | \(3,4,4,4\) |

Their outputs follow from baselines \(4,6,2\), respectively. The saved witnesses specify every compulsory label and extra arrival.

Thus adjoining \(2q\) and \(q^2\) does not repair this particular missing charge. The old bounds remain valid for these two cases; the polylogarithmic improvement is not proved.

## 7. Candidate facts and surviving relaxations

### 7.1 Candidates investigated

| Candidate | Test against relaxations and actual sequence | Verdict |
|---|---|---|
| \(V,Z=O(U)\), which would make core frontier primes negligible | Violated by the frontier scalar assignment in §3. Actual computation satisfies the stronger \(V,Z\le U+1\) through \(10^6\). | **CONJECTURAL.** No proof obtained. |
| Every fresh semiprime eventually supplies a \(4,5\), or \(6\) | Violated by \((3,8,9,12)\), and by \((3,8,9,12,15)\) with four emitters. | **WRONG in the local model.** |
| Small-output predecessors obey multiplicity restrictions from all available emitter frontiers | Gives (4)–(10); rules out assigning small composite predecessors to fast-clock events without the corresponding roughness. | **PROVED unconditionally.** Checked through \(10^6\), with separate nonvacuous counter tests. |
| Completed-\(p\) products always charge outside the fastest emitter before the second \(q\)-visit | Survives for \(e\ge17\); fails for \(11,13,14\). | **PROVED for \(e\ge17\).** |
| Moving to the third \(q\)-visit repairs the preceding charge | Repairs \(e=11\); joint witnesses defeat it for \(13,14\). | **PROVED for \(e=11\); false in the remaining local models.** |
| A polylogarithmically slow emitter need not reduce the crossing density | The counter induction can retain that emitter with a polylogarithmic finite-horizon counter allowance. | **PROVED**, yielding Theorem 4. |

The slow-emitter result excludes, for example, an \(e=11\) scalar projection with a polylogarithmic minimum clock and \(M=U^3\): the old exponent \(1+\rho_{11}>3\) permitted that projection, whereas Theorem 4 does not.

It does **not** exclude the surviving projection \(M=U^{2+o(1)}\).

### 7.2 Inventory of surviving model families

| Surviving family from the preceding answers | What it retains | What it does not provide |
|---|---|---|
| Projected \(q^2,2q,pq\), and completed-\(p\) histories, including all nine fourth-emitter table classes | Exact divisor-counter outputs and enough compulsory visits | Suppliers for extra arrivals; the single global recurrence trajectory |
| Joint labelled \(q,2q,pq,q^2\) histories without an early \(2q\) | Simultaneous emitter order | Global clock magnitudes and the traffic producing each listed event |
| Three compulsory prime visits followed by a delayed extra visit | The lifetime cap and compulsory labels | A same-horizon fourth successor; a real supplier for the delayed arrival |
| Fresh-product histories \((3,6,9,12)\), \((3,8,9,12)\), and their four-emitter extensions | Complete local counter histories | Early charges to \(4,5,6\), and the supplier of the fresh product |
| Joint \(q,pq,p^2q\) histories from ANS-053 | More adjoining-factor counters and stream orders | Global supplier closure and a contradiction from the additional family |
| Finite-horizon LP witnesses with fresh prefix \((3)\), or one advance-prime cohort | Arrival accounting and nonnegative small-output budgets | Finite-horizon delivery of future compulsory outputs |
| Exponent projection \(H=U^{1+o(1)}, M,J,N=U^{2+o(1)}\) | The analytic maximum, harmonic, time, and supplier-size bounds | An actual counter array and chronology |
| Unrestricted advance projection with prime values \(U^{2+o(1)}\), and clocks \(V=U^{1/2+o(1)}, Z=U^{1/4+o(1)}\) | The established cohort-exponent inequalities | Construction of the high-rank suppliers |
| Externally driven \(6\)-stream with \(Y=\Theta(U\log U)\) | The exact \(6\)-output formula and skipped-level behavior | Its external \(6\)-arrivals; compatibility with global completed-prime bounds |
| Prime-level-only own-event relaxation | Distinct own outputs, exact level crossing, and one free prime slot | Shared proper-divisor traffic and actual successor adjacency |
| Joint-return projection \(T=U,\ K\asymp W\asymp U^2,\ A(Q)=U^{2+o(1)}\) | The supplier-return inequality | A saving in the occupancy or counter-mass terms |
| The new \(e=13,14\) joint witnesses | The relevant four-label neighboring-source histories | A charge outside the fast pair before the third \(q\)-visit |

Some historical scalar assignments were only witnesses for a subset of inequalities; they were never full models of every established constraint. In particular, the externally driven \(6\)-model cannot be promoted to a global fixed-rank advance-dominated world.

The decisive gap common to the strongest surviving models remains the production and synchronization of their supplier traffic.

## 8. Numerical verification

### 8.1 Actual sequence through \(1{,}000{,}001\)

The new C++ implementation generates from the defining eligible-history count, using factorization only to accelerate divisor summation. It was compared with literal history counting at source positions \(2,\ldots,2000\).

| Executed check | Range or count |
|---|---:|
| Defining recurrence evaluations | Source positions \(2,\ldots,10^6\) |
| Literal-history comparisons | 1,999 |
| Strict increase of repeated-source outputs | 967,852 |
| Exact parity formula | 999,994 |
| Frontier multiplicity inequalities (4), for \(k=1,2,3\) | 2,999,982 |
| Candidate \(V_N,Z_N\le U_N+1\) | Every \(8\le N\le10^6\); no failure |
| Reflection bounds (12), with an explicit initial allowance | Every \(7\le N\le10^6\) |

All assertions passed.

| \(N\) | \(U_N\) | \(V_N\) | \(Z_N\) | \(C_N(6)\) | \(C_N(7)\) | \(M_N\) | \(\pi(D_N)\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 26 | 25 | 25 | 247 | 11 |
| 10,000 | 147 | 123 | 111 | 111 | 104 | 1,494 | 35 |
| 100,000 | 669 | 548 | 498 | 484 | 469 | 9,715 | 121 |
| 1,000,000 | 3,455 | 2,805 | 2,546 | 2,419 | 2,327 | 63,231 | 483 |

Also,
\[
a(1{,}000{,}001)=8192.
\]

There were no composite predecessors of \(4\), or odd composite predecessors of \(5\), in the tested range satisfying the stated thresholds. Thus the strongest roughness implications were vacuous on actual events. This limitation was addressed separately, not concealed.

### 8.2 Nonvacuous finite-counter checks

A separate literal generator produced the first \(2001\) terms. At horizons
\[
N=100,\ 1000,\ 2000,
\]
I evaluated \(F_N(x)\) for every \(6\le x\le100000\).

Here \(F_N(x)\) is the output **if \(x\) were appended next**. These are tests of the counter lemma on actual prefix counters, not assertions that these appendings are actual sequence continuations.

The checks included:

| Applicable class | Instances |
|---|---:|
| Composite output-\(4\) candidates | 1,203 |
| Odd composite output-\(5\) candidates | 2,787 |
| Even output-\(5\) candidates other than \(2p\) | 3,071 |
| \(2p\) output-\(5\) candidates | 15,304 |

All passed (5), (7), (8), or (9), as appropriate.

For example, at horizon \(1000\), \(x=8989\) is a composite output-\(4\) candidate, and the sorted frontiers are \(35,31,28\). The required inequality \(8989>31^2\) holds.

### 8.3 Finite histories and arithmetic

- Two independent enumeration procedures agreed on all **35 completed-\(p\) profiles across 10 tested fourth-emitter rows**.
- The rows \(e=11,13,14,17\) contained \(5,9,12,3\) profiles.
- Six joint histories for \(e=13,14\) and the three core fast pairs were found and independently replayed.
- Exact inclusion–exclusion checked **591** slow-emitter-removal density inequalities for all admissible \(11\le e\le500\).
- The rational comparison proving \(\zeta(2)<5/3\) was executed exactly.
- Numerical root evaluation gave
  \[
  \rho_0=1.977375433178288304169044338066255493263\ldots.
  \]

The general density inequality and the \(e\ge17\) prefix theorem have proofs above; their validity does not depend on the finite ranges.

The programs and results are:

- `check061.cpp`, `checks061.txt`
- `profiles061.py`, `profiles061.json`
- `verify061.py`, `verification061.json`
- `joint061.py`, `joint061.json`

## 9. Line-specific assessment and remaining requirements

| Passage | Verdict | Explanation |
|---|---|---|
| the request: a terminal bound \((1-c)U\) should suffice because frontier primes are negligible | **GAP** | Negligibility is not established. Equation (2) retains the frontier term; (3) has coefficient \(1\), not a proved smaller coefficient. |
| the request: whether \(V+4,Z+2\) are bounded by a constant times \(U\) | **UNRESOLVED** | The actual prefix supports \(V,Z\le U+1\), but no proof is obtained. Equations (11)–(13) identify additional traffic that must be controlled. |
| ANS-053, lines 133–170: classification of when \(1+\rho_e<3\) | **CORRECT for that density exponent** | It is no longer the sharp classification of available maximum bounds. Slow-emitter removal improves all four-emitter cases except \(13,14\). |
| ANS-053, lines 575–610: the unique completed-prime history for \(e\ge19\) | **CORRECT** | For the required charge, the common six-visit prefix already follows for every \(e\ge17\). |
| ANS-053, lines 624–706: polylogarithmic bound, excluding \(11,13,14,17\) | **CORRECT as originally scoped; strengthened** | The third-clock argument handles \(11\); the common-prefix argument handles \(17\). |
| ANS-055, lines 418–710: crossing and transfer chain | **CORRECT** | Theorem 4 supplies a stronger crossing density when a saturated emitter is polylogarithmically slow. |
| ANS-057, lines 302–327: fixed-rank advance obstruction | **CORRECT** | It remains a liminf statement and cannot be replaced by a pointwise \(o(U)\) assertion. |
| ANS-059, lines 609–645: terminal identity and return-budget obstruction | **CORRECT; still unresolved** | The new results do not make the terminal or occupancy terms sufficiently small. |
| Extending the third-clock charge to \(e=13,14\) | **WRONG in the tested local model** | Explicit profiles and joint labelled witnesses are given in §6. |

The remaining tasks are mathematically distinct:

1. **Three emitters:** obtain a strict combined deficit in
   \[
   \pi(D_{N-2})+I_N-R_N+S_{2,N}.
   \]
   Neither frontier negligibility nor a sufficient terminal-birth bound is proved.
2. **Four emitters, \(e\notin\{13,14\}\):** the maximum is now subcubic and the minimum clock polylogarithmic, but these bounds still permit fresh-semiprime terminal production. The full fourth frontier also remains.
3. **Four emitters, \(e=13,14\):** the preceding weaker analytic bounds remain; the new slow-clock charging argument is blocked by explicit local histories.
4. **All branches:** supplier rank growth is a necessary cost, not yet a quantitative bound on the number of supplier events.

## 10. Search record and execution limitations

Prior-work searches were performed on **2026-12-06**, within the observed interval **16:18:05–16:28:00 JST**. Both endpoints were read using the prescribed `TZ=Asia/Tokyo date` command.

The searches covered the exact identifier `A384336`, including searches directed at OEIS, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests. The indexed [OEIS entry](https://oeis.org/A384336) gives the defining recurrence and general recurrence conjecture. The opened [Left to Solve reduction PR #154358](https://github.com/lefttosolve2/open-math-agents/pull/154358) states a reduction through prime multiplicities. The [trureturing repository](https://github.com/the-omega-institute/trureturing) was also opened. The targeted searches did not identify an additional proof of recurrence of \(7\); this is a limited search, not a novelty certification.



**Final status:** the frontier-sensitive predecessor restrictions, the extended polylogarithmic slow-clock theorem, and the slow-emitter-removal theorem are proved above. They leave two exceptional analytic cases and an unresolved terminal/frontier counting problem. They do not prove that \(7\) occurs infinitely often.