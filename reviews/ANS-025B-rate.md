> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §1–§7 were checked by Claude (`ANS-028-claude-referee-of-ANS-025.md`): correct, several statements given earlier conditional (W_2) inputs that were not re-derived there. The window identity (10) is machine-checked in Lean (`lean/Landing/LOccupancy.lean`). **§8–§11 have not been refereed** (except the counts reproduced in ANS-028). Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-025B — Exact counter windows, forbidden states, and the remaining transfer obstruction**

**Status: partial positive results; no exponent improvement proved.**

I prove the exact window identity, classify every state that forces \(5\) within one or two steps, and obtain temporal and weighted bounds for serving pending windows. These bounds distinguish the recurrence from the relaxation word of ANS-023A.

Two qualifications in the request are essential:

- The eventual prime prohibition concerns primes **at least \(5\)**. The output \(3\) remains possible from nonemitters.
- “All prime factors unvisited” does **not** mean “all proper nontrivial divisors unvisited.” The latter condition gives the exact \(U,V\) budgets. For the former, I prove an \(O(U\log U)\) replacement.

For the \(3\)-branch, I prove \(H\le U^{1+o(1)}\) on the subclass having no proper-divisor visits other than \(3\) after a fixed cutoff. Extending this estimate to the entire branch remains unresolved.

The unconditional identities and inequalities were tested through **\(N=1{,}000{,}000\)**. No numerical experiment here assumes or verifies \(W_2\).

---

**1. Definitions and retained inputs**

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=F_t(a(t))-1,
\]
where
\[
C_t(x)=\#\{j\le t:a(j)=x\},\qquad
F_t(x)=\sum_{d\mid x}C_t(d).
\]
This is the eligible-history definition of [OEIS A384336](https://oeis.org/A384336).

After the initial terms \(1,2,1,1,2\), the counts of \(1,2\) remain \(3,2\). For \(x\ge3\), define
\[
b_x=2+2\mathbf1_{2\mid x},\qquad
P_t(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_t(d),\qquad
L_t(x)=b_x+C_t(x)+P_t(x).
\]
At a visit \(a(t)=x\),
\[
\boxed{a(t+1)=L_t(x).} \tag{1}
\]

Write
\[
U_N=C_N(3),\quad V_N=C_N(4),\quad
H_N=\sum_x\frac{C_N(x)}x,\quad
M_N=\max_{t\le N+1}a(t),
\]
and \(S=3\mathbb N\cup4\mathbb N\).

The conditional results below retain the established \(W_2\) inputs:

1. The emitters are \(3,4\); every sufficiently large prime has exactly their two deliveries.
2. Every recurring value belongs to \(S\).
3. \(V_N\sim\sqrt{U_N}\) and \(U_N\le(1+o(1))\sqrt N\).
4. With \(\zeta(\rho)=2\),
   \[
   \rho=1.728647238998\ldots,\qquad
   H_N\le U_N^{\rho+o(1)},\qquad
   M_N\le U_N^{2\rho+o(1)}.
   \]
5. The low-source estimate used in ANS-023A implies
   \[
   \theta<\frac1{1+\rho}
   \quad\Longrightarrow\quad D_{HH}=N-o(N)
   \]
   when \(U_N=N^{\theta+o(1)}\).

These are retained results, not independently reproved here. The new finite statements below have complete proofs.

---

**2. Complete one-step and two-step tests for forcing \(5\)**

**Proposition 1 — PROVED unconditionally.**

At a visit \(a(t)=x\ge3\), put
\[
j=C_t(x)\ge1,\qquad r=P_t(x).
\]
Then \(a(t+1)=5\) exactly in the following cases:

| Parity of \(x\) | Complete list of \((j,r)\) |
|---|---|
| Odd | \((1,2),(2,1),(3,0)\) |
| Even | \((1,0)\) |

**Proof.** Equation (1) gives \(j+r=3\) for odd \(x\), and \(j+r=1\) for even \(x\). Nonnegativity and \(j\ge1\) give exactly the table. ∎

For the two-step test, let
\[
z=a(t+1)=L_t(x),\qquad c=C_t(z),\qquad r=P_t(z).
\]
These counts are taken **before** the new occurrence of \(z\).

Appending \(z\) increases \(F_t(z)\) by one, so
\[
\boxed{a(t+2)=F_t(z)=b_z+1+c+r.} \tag{2}
\]

Consequently:

| Parity of the intermediate value \(z\) | Complete list of \((c,r)\) forcing \(a(t+2)=5\) |
|---|---|
| Odd | \((0,2),(1,1),(2,0)\) |
| Even | \((0,0)\) |

For \(r=1\), exactly one proper divisor at least \(3\) has count \(1\). For \(r=2\), either one has count \(2\), or two have count \(1\). All remaining such divisor counts vanish. This supplies the full divisor-count interpretation of the tables.

Under \(W_2\), choose a cutoff after the last \(5\). All these forcing states are then prohibited at actual visits.

A two-step test cannot generally be expressed using only
\((C_t(x),P_t(x))\): that pair determines \(z\), but the second step also needs the counts of divisors of \(z\).

**All other known finite forbidden values: an exhaustive schema.**

Let \(B\) be any **fixed finite** subset of
\[
\{m\ge3:3\nmid m,\ 4\nmid m\}.
\]
Under \(W_2\), take a cutoff after the last occurrence of every member of \(B\). The complete direct and two-step exclusions associated with \(B\) are
\[
\boxed{b_x+j+r\notin B,} \tag{3}
\]
and
\[
\boxed{b_z+1+C_t(z)+P_t(z)\notin B.} \tag{4}
\]

For each \(m\in B\), the direct forbidden profiles are therefore
\[
(j,r)=(j,m-b_x-j),\qquad 1\le j\le m-b_x,
\]
and the two-step forbidden profiles are
\[
(c,r)=(c,m-b_z-1-c),\qquad 0\le c\le m-b_z-1.
\]
Empty ranges contribute no profiles.

Equations (3)–(4) cover, for example, \(5,7,10,11,13,14,\ldots\), with one common cutoff for any specified finite list.

**The quantifier matters:** this does not give a single cutoff after which every value outside \(S\) is forbidden. Such a conclusion would incorrectly replace pointwise finite lifetime by uniform disappearance of an infinite set.

For any target \(m\), the corresponding budgeted version is exact:
\[
\sum_{t=T}^{N}\mathbf1_{\{L_t(a(t))=m\}}
=C_{N+1}(m)-C_T(m). \tag{5}
\]
The analogous two-step identity counts occurrences of \(m\) at positions \(T+2,\ldots,N+2\).

These formulas completely classify the specified one-step and two-step forcing mechanisms. They are not a complete characterization of all globally realizable \(W_2\) states.

---

**3. Prime prohibition, \(2p\), and the correction to the rough-composite budget**

**Proposition 2 — PROVED under the retained \(W_2\) inputs.**

After a fixed cutoff, a source other than \(3,4\) cannot output a prime \(p\ge5\).

**Proof.** Every sufficiently large prime already has its two emitter deliveries, exhausting its \(W_2\) budget. The remaining finitely many primes at least \(5\) lie outside \(S\), so each disappears after a finite time. ∎

The exception \(3\) is indispensable: late fresh composites produce \(3\), and the retained results give infinitely many such events.

Thus the fixed forbidden subset
\[
\mathcal P=\{p:p\text{ prime},\ p\ge5\}
\]
has counting function asymptotic to \(z/\log z\). This is the prime subset’s density, not a proved density statement for the entire collection of state-dependent prohibitions. The asymptotic follows from the [prime number theorem](https://dlmf.nist.gov/27.12).

**Proposition 3 — PROVED under \(W_2\).**

After a fixed cutoff, no output can be \(2p\) while \(p\) is unvisited.

**Proof.** Choose \(T_5\) after the last \(5\). Exclude the finitely many primes whose doubles appeared before \(T_5\), by moving the cutoff beyond those primes’ first visits.

Suppose \(2p\) now occurs while \(p\) is unvisited. Its first occurrence was after \(T_5\), also while \(p\) was unvisited. At that first occurrence,
\[
a(t+1)=4+C_t(2p)+C_t(p)=5,
\]
a contradiction. ∎

The first-visit qualification cannot simply be omitted from the local calculation: a repeated \(2p\) with \(C_t(p)=0\) would have successor \(4+C_t(2p)\). The proof excludes such repeated occurrences by considering the first one.

**Proposition 4 — PROVED unconditionally: the exact \(U,V\) budgets.**

At a source visit after initialization,
\[
a(t+1)=3
\quad\Longleftrightarrow\quad
x\text{ is odd},\quad C_t(x)=1,\quad P_t(x)=0. \tag{6}
\]
For odd \(x\) with \(P_t(x)=0\), its second visit outputs \(4\).

Therefore, among source visits through \(N\):

- first visits to composites with **all proper nontrivial divisors unvisited** number at most \(U_{N+1}\);
- second visits to composites still satisfying that condition number at most \(V_{N+1}\).

For deliveries \(a(t+1)=x\) with \(t\le N\), replace these endpoints by \(N+2\).

**Proof.** Equation (1), together with nonnegativity, gives (6), and gives output \(4\) when \(C_t(x)=2,P_t(x)=0\). Distinct events occupy distinct successor positions. ∎

**Why “all prime factors unvisited” is insufficient.**

For example, the formal count state
\[
x=p^3,\qquad C_t(p)=0,\qquad C_t(p^2)=1,\qquad C_t(p^3)=1
\]
has all prime factors of \(x\) unvisited, but its successor is \(4\), not \(3\).

This is a counterexample to the proposed inference from that count condition. It is **not** a claimed occurrence in the actual sequence or a constructed \(W_2\) trajectory.

There is nevertheless a useful replacement.

**Proposition 5 — PROVED under the retained \(W_2\) inputs.**

At every sufficiently late visit to a composite \(x\) whose prime factors are all unvisited,
\[
\Omega(x)\le3. \tag{7}
\]

For its first or second visit, the following table contains every possible output:

| Factorization type | First visit | Second visit |
|---|---|---|
| \(p^2\) or \(pq\) | \(3\) | \(4\) |
| \(p^3\) | \(3,4\) | \(4,6\) |
| \(p^2q\), \(p\ne q\) | \(3,4,6\) | \(4,6,8\) |
| \(pqr\), distinct primes | \(3,4,6,8,9\) | \(4,6,8,9\) |

The table gives necessary local possibilities; it does not assert realization of every entry.

**Proof.** At such a visit, the latest output of the \(3\)-emitter has already occurred. Every prime factor exceeds \(U_t-O(1)\). Since
\[
x\le M_t\le U_t^{2\rho+o(1)},\qquad 2\rho<4,
\]
four prime factors are impossible for sufficiently large \(t\).

A proper composite divisor is therefore a semiprime. While its prime factors remain unvisited, its third visit would output \(5\). Uniformly for the large primes now under consideration, all its visits lie after the fixed exceptional prefix; hence its count is at most \(2\).

The numbers of proper composite divisors for the four rows are respectively \(0,1,2,3\). Thus \(P_t(x)\) is respectively at most \(0,2,4,6\). Insert these bounds into \(2+C_t(x)+P_t(x)\), and exclude the late outputs \(5,7,10\). This gives the table. ∎

Let \(R_1(N),R_2(N)\) count these broader prime-unvisited composite events of ranks \(1,2\), with source times through \(N\). Then
\[
\begin{aligned}
R_1(N)&\le U_{N+1}+V_{N+1}
+C_{N+1}(6)+C_{N+1}(8)+C_{N+1}(9)+O(1),\\
R_2(N)&\le V_{N+1}
+C_{N+1}(6)+C_{N+1}(8)+C_{N+1}(9)+O(1).
\end{aligned} \tag{8}
\]
In particular,
\[
\boxed{R_1(N),R_2(N)=O(U_N\log U_N).} \tag{9}
\]

To justify the last step directly, the counter of \(6\) increases only at visits to \(6\) and \(3\). All sufficiently large prime levels must be crossed at the latter events. Hence
\[
\pi(4+U_N+C_N(6))\le U_N+O(1),
\]
giving \(C_N(6)=O(U_N\log U_N)\). The same argument applies to \(9\), and gives \(C_N(8)=O(V_N\log V_N)\).

Thus the request’s exact \(U,V\) interpretation is valid for unseen proper divisors, and for prime-unvisited semiprimes. It has not been established for arbitrary prime-unvisited composites.

---

**4. The exact window theorem**

**Theorem 6 — PROVED unconditionally.**

Let \(u<v\) be consecutive visit times of a fixed source \(y\ge3\), after initialization. Put
\[
\ell=a(u+1),\qquad \ell'=a(v+1).
\]
Then
\[
\boxed{
\ell'-\ell
=
1+\#\{s:u<s<v,\ 3\le a(s)<y,\ a(s)\mid y\}.
} \tag{10}
\]

**Proof.** The own count of \(y\) increases by exactly one between the two visits. Each proper-divisor count increases once for each corresponding visit in the open interval. Neither endpoint is a proper-divisor event for \(y\). Subtract (1) at \(u,v\). ∎

Consequently, if \(\ell+1\) is forbidden as an output of \(y\) at time \(v\), then the open interval \((u,v)\) contains a proper-divisor visit.

Conversely, if that interval has no such visit, its next output is exactly \(\ell+1\).

For visits
\[
t_1<\cdots<t_m,\qquad \ell_i=a(t_i+1),
\]
write
\[
B_y=P_{t_m}(y)-P_{t_1}(y).
\]
Summing (10) gives
\[
\boxed{
B_y=\ell_m-\ell_1-(m-1).
} \tag{11}
\]

For arbitrary nonnegative weights \(w_y\), reversal of the finite sum gives
\[
\boxed{
\sum_yw_yB_y
=
\sum_s
\sum_{\substack{y:\ t_1(y)<s<t_m(y)\\
3\le a(s)<y,\ a(s)\mid y}}
w_y.
} \tag{12}
\]
At a proper-divisor event, the event lies in exactly one consecutive-own-visit window of that source.

Equations (10)–(12) are chronological equality constraints missing from the upper-envelope relaxation.

**State-dependent prohibitions require an additional qualification.**

The conclusion is valid when the candidate level remains forbidden at the next visit. A prohibition that holds only when the window opens is insufficient.

For example, a candidate \(2p\) may cease to be prohibited when \(p\) is visited. If \(p\nmid y\), that visit does not increment \(P(y)\). Thus a window created using the “unvisited \(p\)” prohibition can lose that prohibition without a proper-divisor visit of its source.

For such windows the valid accounting is
\[
\text{closed pending windows}
\le
\text{served windows}
+\text{windows whose prohibition expired}
+\text{exceptional outputs}. \tag{13}
\]
For the fixed prime set \(\mathcal P\), there is no expiration term.

---

**5. Lower bounds for pending visits, and why shifted iteration does not close**

Fix a source \(y\notin\{3,4\}\), and put
\[
A=\{p-1:p\in\mathcal P\},\qquad
J_y=\#\{i:\ell_i\in A\}.
\]
Let \(J_y^\circ\) count only \(i<m\), so that the corresponding window is closed.

**Proposition 7 — PROVED unconditionally.**

For \(I_y=[\ell_1,\ell_m]\cap\mathbb Z\),
\[
\boxed{
J_y\ge \max\{0,\ |A\cap I_y|-B_y\},
\qquad
J_y^\circ\ge |A\cap I_y|-B_y-1.
} \tag{14}
\]

**Proof.** There are exactly \(B_y\) integers in \(I_y\) that are not own outputs, by (11). At most that many members of \(A\cap I_y\) can be omitted. The last own output contributes at most one pending visit without a closed window. ∎

For an unconditional upper bound, let \(E_y\) count own outputs in \(\mathcal P\). Every closed pending window either has a proper event or, by (10), ends in such a prime output. Since each served window uses at least one of the \(B_y\) proper events,
\[
\boxed{J_y^\circ\le B_y+E_y.} \tag{15}
\]
Under \(W_2\), after the cutoff, \(E_y=0\).

Combining (14)–(15) gives
\[
|A\cap I_y|\le2B_y+E_y+1. \tag{16}
\]
This does not improve the direct crossing inequality
\[
|\mathcal P\cap I_y|\le B_y+E_y, \tag{17}
\]
whose left side differs from \(|A\cap I_y|\) by at most one.

The exact failing inference is therefore
\[
\boxed{
|A\cap[1,z]|\asymp z/\log z
\ \not\Longrightarrow\
J_y\gg m/\log M.
} \tag{18}
\]
The outputs can omit members of \(A\), paying through \(B_y\). A useful lower bound requires independent control of that payment.

**Finite shifted iteration has the same obstruction — PROVED for local counter schedules.**

Fix \(r\), and choose distinct primes \(q_1,\ldots,q_r\ne3\). By the Chinese remainder theorem, choose \(A_0\) satisfying
\[
A_0\equiv0\pmod{3^k},\qquad
A_0\equiv-j\pmod{q_j}\quad(1\le j\le r).
\]
Set
\[
Q=3^k\prod_{j=1}^r q_j,\qquad \ell_i=A_0+iQ,
\]
starting beyond all the fixed prime divisors involved. Then every \(\ell_i+j\), \(0\le j\le r\), is composite, and
\[
\Omega(\ell_i)\ge k.
\]

These outputs avoid every shifted set
\(\{p-j:p\in\mathcal P\}\), \(0\le j\le r\). They satisfy the exact one-counter increment equation by assigning \(Q-1\) proper events between consecutive own visits.

For fixed \(r\) and \(k=O(\log\log N)\), \(Q=N^{o(1)}\).

This is **not a recurrence trajectory**. It proves the limited but relevant point that high complexity, increasing outputs, and the exact local increment equation do not by themselves force a positive proportion of pending outputs, even after any fixed number of shifts.

Iteration must use a global restriction on the supply or sharing of those proper events. Counting the same skipped level separately for several shifted sets does not supply such a restriction.

---

**6. How many windows can one event serve?**

Assign every served closed pending window to its **first** proper-divisor event. Let \(\lambda_s\) be the number assigned to time \(s\), and \(d=a(s)\). Let \(T\) be the first permitted creation time.

**Proposition 8 — PROVED.**
\[
\boxed{
\lambda_s\le
\min\left\{
\left\lfloor\frac Md\right\rfloor-1,\ s-T
\right\}.
} \tag{19}
\]

**Proof.** Every assigned source is a distinct proper multiple of \(d\), at most \(M\). Two windows of the same source cannot be active simultaneously. Their creation times are distinct and lie in \([T,s)\), because at most one pending window is created at a time step. ∎

Thus, writing \(J_{\rm serv}\) for the number of served windows,
\[
\boxed{
J_{\rm serv}=\sum_s\lambda_s
\le\sum_{d\ge3}C_N(d)
\left(\left\lfloor\frac Md\right\rfloor-1\right)
\le MH.
} \tag{20}
\]

There is also a genuine temporal bound. If \(u_w\) and \(s_w\) are a window’s creation and assigned-service times, then
\[
\boxed{
\sum_s\frac{\lambda_s(\lambda_s+1)}2
\le
\sum_w(s_w-u_w)
\le NR,
} \tag{21}
\]
where \(R\) is the number of distinct participating sources.

For the first inequality, the \(\lambda_s\) creation times assigned to one event are distinct, so their positive ages sum to at least \(1+\cdots+\lambda_s\). For the second, the creation-to-service intervals for a fixed source are disjoint and lie within the horizon.

The bound does not make \(\lambda_s\) subpower: many windows can be created over a long interval and served together. The condition “one creation per step” controls accumulation time, not instantaneous multiplicity by a constant.

**Weighted version — PROVED.**

For \(\alpha>1\),
\[
\begin{aligned}
\sum_{\text{served }w}y_w^{-\alpha}
&\le
\sum_{d\ge3}C_N(d)
\sum_{k=2}^{\lfloor M/d\rfloor}(dk)^{-\alpha}\\
&\le
\boxed{(\zeta(\alpha)-1)
\sum_{d\ge3}C_N(d)d^{-\alpha}.}
\end{aligned} \tag{22}
\]
At \(\alpha=1\), the exact finite capacity is
\[
\sum_{d\ge3}\frac{C_N(d)}d
\left(\mathfrak h_{\lfloor M/d\rfloor}-1\right). \tag{23}
\]

These follow by bounding the assigned sources at an event by all proper multiples of its divisor.

**Consequence for the high→high exponent LP.**

Even granting a lower bound of size \(N^{1-o(1)}\) for the relevant service demand, (20) yields only
\[
\mu+h\ge1
\]
when \(M=N^{\mu+o(1)}\), \(H=N^{h+o(1)}\). This is already present in ANS-023A.

At its boundary point
\[
h=\frac12,\qquad
\theta=\frac1{2\rho},\qquad
\mu=\frac1\rho,
\]
the capacity exponent is
\[
\mu+h=1.0784870258\ldots>1.
\]
Subpower factors in demand do not exhaust that capacity.

Equation (21) likewise gives no contradiction for service demand of order \(N\). Equation (22) retains exactly the multiplier \(\zeta(\alpha)-1\).

Thus the window equalities are additional chronological constraints, but I have not reduced them to a new scalar exponent inequality excluding the current LP optimum.

---

**7. The \(3\)-branch**

For \(3\mid y\), \(y>3\), equation (10) separates as
\[
\boxed{
\ell'-\ell-1
=
\#\{u<s<v:a(s)=3\}
+
\#\{u<s<v:a(s)\mid y,\ 3<a(s)<y\}.
} \tag{24}
\]
This proves the consecutive-output statement between visits of \(3\), provided the second term vanishes.

**A temporal batch bound — PROVED.**

Let \(\tau_k\) be successive visits to \(3\). For pending windows created after \(T\), the number first served at \(\tau_k\) is at most
\[
\boxed{
\lambda_{\tau_k}
\le
\min\left\{
\left\lfloor\frac M3\right\rfloor-1,\
\tau_k-\max(T-1,\tau_{k-1})-1
\right\}.
} \tag{25}
\]

Indeed, a window first served there must have been created after the preceding visit to \(3\); otherwise it would already have been served. There is at most one creation at each intervening position.

Hence
\[
\boxed{
J_3\le
\sum_k\min\left\{
\left\lfloor\frac M3\right\rfloor-1,\
\tau_k-\max(T-1,\tau_{k-1})-1
\right\}
\le
\min\left\{N,\ U_N\left(\left\lfloor\frac M3\right\rfloor-1\right)\right\}.
} \tag{26}
\]

Rarity of visits to \(3\) permits longer accumulation intervals. It does not imply a bounded number of windows served at each such visit.

**A restricted transfer with exponent \(1\) — PROVED under \(W_2\).**

Fix a cutoff \(T\) after the prime prohibition holds. Define \(\mathcal I_N(T)\) to consist of multiples \(y>3\) of \(3\) for which no proper divisor \(d\ge3\), \(d\ne3\), is visited during \((T,N]\).

Uniformly for \(y\in\mathcal I_N(T)\),
\[
\boxed{C_N(y)\ll_T (U_N+1)\log(U_N+2).} \tag{27}
\]
Consequently, for every fixed \(\alpha>1\),
\[
\boxed{
\sum_{y\in\mathcal I_N(T)}C_N(y)y^{-\alpha}
\ll_{\alpha,T} U_N\log U_N,
} \tag{28}
\]
and
\[
\boxed{
\sum_{y\in\mathcal I_N(T)}\frac{C_N(y)}y
\ll_T U_N\log U_N\log(M_N+2)
=U_N^{1+o(1)}.
} \tag{29}
\]

**Proof.** At time \(T\), every counter satisfies \(L_T(y)\le T-1\). Thereafter, for a source in this class, its counter increases only at own visits and visits to \(3\). Large prime levels cannot be crossed at own visits. Therefore
\[
\pi(L_N(y))\le U_N+O_T(1).
\]
Prime inversion gives \(L_N(y)\ll_T(U_N+1)\log(U_N+2)\), and \(C_N(y)\le L_N(y)\). Summing against \(y^{-\alpha}\) or \(1/y\) gives (28)–(29). ∎

The unconditional replacement retains the measured own-prime count \(E_N(y)\):
\[
\pi(L_N(y))\le U_N+E_N(y)+O_T(1). \tag{30}
\]

This restricted result does not control all of \(S\). In particular, sources such as \(27\) receive visits of \(9\), and sources such as \(12\) receive visits of \(4,6\).

**Why the unrestricted moment estimate remains open.**

Restricting the weighted service count to sources divisible by \(3\) still permits every proper multiple of a divisor already divisible by \(3\):
\[
\sum_{\substack{y>d\\d\mid y\\3\mid y}}y^{-\alpha}
=d^{-\alpha}(\zeta(\alpha)-1)
\qquad(3\mid d). \tag{31}
\]
Thus the internal \(3\)-multiple lattice retains the original kernel. The missing step is an improvement in the actual simultaneous occupancy or service of those multiples.

In particular, I do not prove
\[
\sum_x C_N(x)x^{-\alpha}\le U_NN^{o(1)}
\quad\text{for any fixed }1<\alpha<\rho,
\]
nor an unrestricted transfer exponent \(\sigma<\rho\).

**Consecutive-run formulation — PROVED, but insufficient.**

Let \(g(M)\) be the longest interval in \([3,M]\) containing no prime at least \(5\). Splitting a source’s own outputs at windows containing proper events, and then at its prime outputs, gives
\[
\boxed{
m_y\le g(M)(B_y+1)+(g(M)+1)E_y.
} \tag{32}
\]
Each segment has consecutive outputs; removing \(E_y\) prime outputs creates at most \(E_y\) additional prime-free pieces.

Under \(W_2\), \(E_y=0\) after the cutoff. However, the \(B_y\) term includes all the other proper divisors in (24). Replacing it by the number of visits to \(3\) is precisely the unjustified step for the full branch.

---

**8. Numerical audit and evaluation on the relaxation**

**NUMERICAL.** The independent program generated \(1{,}000{,}002\) terms and audited horizons
\[
N=10^4,\quad10^5,\quad10^6.
\]
Its first \(1{,}001\) terms agreed with literal eligible-history counting.

The audit checked:

- the one-step and two-step \(5\)-profile equivalences;
- every consecutive-own-visit window;
- weighted window sums for weights \(1,y^{-1},y^{-3/2}\);
- the shifted-prime lower bound and ordinary prime crossing bound;
- first-service assignments, per-event capacities, and age bounds;
- the \(3\)-branch decomposition and batch bound;
- the consecutive-run inequality with actual prime exceptions;
- the finite weighted service capacity at exponent \(3/2\);
- the unconditional isolated-\(3\)-source prime-crossing bound.

All asserted real-sequence checks passed.

| \(N\) | \(U_N\) | \(V_N\) | \(H_N\) | \(M_N\) |
|---:|---:|---:|---:|---:|
| 10,000 | 147 | 123 | 313.367774 | 1,494 |
| 100,000 | 669 | 548 | 1,481.308206 | 9,715 |
| 1,000,000 | 3,455 | 2,805 | 7,630.172292 | 63,231 |

For windows beginning at source positions at least \(6\):

| \(N\) | Closed windows | \(\sum(\ell'-\ell-1)\) | Proper-divisor incidences in those windows |
|---:|---:|---:|---:|
| 10,000 | 9,116 | 91,335 | 91,335 |
| 100,000 | 94,837 | 2,912,176 | 2,912,176 |
| 1,000,000 | 967,850 | 100,193,148 | 100,193,148 |

For prime-predecessor pending windows of nonemitters:

| \(N\) | Pending creations | Closed pending windows | Served | Unserved, ending in a prime | Terminal |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 2,098 | 1,938 | 1,131 | 807 | 160 |
| 100,000 | 17,225 | 16,404 | 10,442 | 5,962 | 821 |
| 1,000,000 | 142,841 | 138,370 | 96,069 | 42,301 | 4,471 |

Thus the unconditional exception term is substantial. At \(N=10^6\), there were \(142{,}577\) prime outputs at least \(5\) from nonemitters. Setting that error term to zero would be invalid.

The sourcewise positive-part lower bound in (14), summed over sources, was respectively
\[
667,\qquad 4{,}699,\qquad34{,}087.
\]

Further measurements:

| Quantity | \(N=10^6\) |
|---|---:|
| Maximum first-service load | 25 |
| Windows first served by \(3\) | 15,617 |
| Bound from the sum in (26) | 995,802 |
| Triangular load sum in (21) | 225,588 |
| Actual sum of service ages | 63,477,759 |
| Weighted served demand, exponent \(3/2\) | 73.003988 |
| Finite weighted capacity in (22) | 3,854.498029 |
| \(g(M)\) | 71 |
| Harmonic mass on all multiples of \(3\) | 3,059.777981 |
| Harmonic mass on the isolated class with cutoff \(5\) | 639.388889 |

The isolated class in this finite audit contained only the visited sources \(6,9\). The experiment does not establish an asymptotic statement about that class.

No prime-unvisited composite visit of rank \(1\) or \(2\) occurred in the audited prefix. Consequently, the rough-composite budget checks are vacuous on this prefix; they provide no experimental support for \(W_2\).

**The relaxation of ANS-023A, Proposition 2.**

The construction was independently implemented for
\[
q=11,\ 59,\ 239,\ 1019,
\qquad N=q^2-4q+11.
\]

For \(q=1019\), \(N=1{,}034{,}296\):

| Test | Result |
|---|---:|
| Sum of output gaps \(\sum(\ell'-\ell-1)\) | \(0\) |
| Actual proper-divisor incidences in windows | \(4{,}434{,}492\) |
| Individual violations of (10) | \(168{,}925\) |
| Closed pending windows | \(171{,}535\) |
| Served pending windows | \(35{,}187\) |
| Unserved pending windows | \(136{,}348\) |

A concrete failure, valid for every tested \(q\), is
\[
y=6,\qquad u=15,\qquad v=17.
\]
The relaxation has outputs \(3,4\), while position \(16\) contains the proper divisor \(3\). Hence
\[
4-3-1=0,\qquad
\#\{\text{proper events in }(15,17)\}=1.
\]
This violates the exact window identity.

For clarity, the various constraints behave differently:

| Constraint | Evaluation on the relaxation |
|---|---|
| Counter equality and window identities (1), (10)–(12), (24) | Violated |
| Eventual prime prohibition | Violated; the word is not a \(W_2\) trajectory |
| Zero-exception pending requirement \(J^\circ\le J_{\rm serv}\) | Violated |
| Shifted-set counting (14) | Holds; it only counts omitted output levels |
| Divisibility capacities and age bounds (19)–(23) | Hold |
| \(3\)-batch capacity (25)–(26) | Holds |
| Run bound with measured prime exceptions (32) | Holds |
| Isolated-source crossing bound with measured exceptions (30) | Holds |

Thus the equality constraints genuinely exclude this relaxation. The purely combinatorial capacities do not.

Excluding this one relaxation does not itself establish a stronger exponent: another feasible chronological configuration would still have to be excluded.

The CRT local-counter examples were also checked for \(r=1,2,4,8\), with \(1{,}000\) outputs for each and \(\Omega\ge6\). These computations verify only the stated local constructions.

---

**9. Exact failing lines of the attempted improvements**

| Attempted step | Status | Exact missing or invalid inference |
|---|---|---|
| Obtain \(J\gg N/\log N\) from prime density | **GAP** | Density among integer levels does not imply density among sampled own outputs; the omitted-level term \(B_y\) in (14) is uncontrolled. |
| Repeat with \(\{p-1\},\{p-2\},\ldots\) | **GAP** | Skipped levels and proper events are reused across shifted sets. Fixed-depth avoidance is possible in the CRT local schedules. |
| Every pending window must receive a proper-divisor visit | **CORRECT for persistent prohibitions** | For a state-dependent prohibition, the missing alternative is expiration of the prohibition, as in (13). |
| One creation per step gives few simultaneous pending sources | **GAP** | It gives the time and age bounds (19), (21), not a subpower instantaneous load. |
| \(U\) visits to \(3\) can serve only \(O(U)\) windows | **WRONG as a counting inference** | One visit can serve many proper multiples; the correct bound is (26). |
| Between visits of \(3\), all multiples of \(3\) have consecutive outputs | **GAP** | The second term in (24) must vanish. Visits of \(6,9,12,\ldots\) cannot be omitted. |
| Extend (29) from isolated sources to the entire \(3\)-branch | **UNRESOLVED** | This needs control of those other proper-divisor events uniformly over the growing source set. |
| Restrict the moment sum to multiples of \(3\) to reduce the kernel | **NO IMPROVEMENT from this bound** | Equation (31) retains \(\zeta(\alpha)-1\) exactly. |
| A new chronological equality automatically improves the exponent LP | **GAP** | The scalar consequence obtained here remains \(\mu+h\ge1\), already feasible at the old optimum. |

---

**10. Referee table for the request**

The first column refers to the request unless another file is named.

| Location and quoted statement | Verdict | Explanation or repair |
|---|---|---|
| The request: retained exponent bounds and high→high conclusion | **CORRECT as retained inputs** | Used with the same strict threshold as ANS-023A, lines 531–548. |
| The request: “a source other than 3, 4 never outputs a prime” | **WRONG literally; repairable** | \(3\) is a prime and remains an output of fresh composites. Replace “a prime” by “a prime at least \(5\).” |
| The request: exclusion of \(2p\) with \(p\) unvisited | **CORRECT after the cutoff argument** | A first such occurrence forces \(5\); repeated occurrences are excluded by considering the first one. |
| The request: list states forcing \(5\) in one or two steps | **CORRECT task; completed locally** | Proposition 1 gives exhaustive tables, including the pre-arrival count convention for the intermediate value. |
| The request: prime-unvisited composites “occur exactly at the predecessors of 3” | **GAP** | Unvisited prime factors do not imply unvisited composite divisors. Equation (6) is the exact characterization. |
| The request: first and second budgets \(U,V\) | **CORRECT for unseen proper divisors; not established as written** | For the broader prime-unvisited class, (8)–(9) give a proved replacement. |
| The request: consecutive outputs without a proper-divisor visit | **CORRECT** | Exact open-window formula (10). |
| The request: every forbidden successor must be jumped | **CORRECT with persistence qualification** | The successor must remain forbidden at the next own visit. |
| The request: high \(\Omega\) implies many divisors | **CORRECT** | \(\tau(y)\ge\Omega(y)+1\), but the existence of divisors alone does not bound their visits or service sharing. |
| The request: forbidden levels have density \(\asymp1/\log\) | **CORRECT for the fixed prime subset** | No corresponding full state-dependent density statement is proved. |
| The request: iterate predecessor sets | **VALID avenue, not a completed inference** | Equations (14)–(18) identify the skipped-level cost and repeated charging problem. |
| The request: an event serves only pending sources, created one per step | **CORRECT after defining first service** | Leads to (19), (21), and (25); it does not imply bounded load. |
| The request: consecutive outputs on the \(3\)-branch without other proper events | **CORRECT** | Equation (24). |
| The request: uniform moment or transfer exponent below \(\rho\) | **UNRESOLVED** | Obtained only for the isolated subclass, in (28)–(29). |
| The request: audit the real sequence and relaxation | **COMPLETED with stated limits** | Real horizon \(10^6\); relaxation through \(q=1019\). Conditional prohibitions were replaced by measured exceptions. |
| ANS-023A, lines 375–388: omitted proper-divisor contributions | **CORRECT** | The explicit window failure above isolates the same defect chronologically. |
| ANS-023B, equation (20): missing uniform moment estimate | **STILL MISSING for the full sequence** | Weighted window service retains the same internal divisor kernel. |

---

**11. Search, artifacts, and execution record**

Local references used included ANS-007, ANS-008, ANS-010, ANS-015, ANS-019A, ANS-023A, and ANS-023B, together with the request.

External searches covered:

- OEIS A384336;
- `"A384336"` restricted to arXiv;
- `"A384336"` with `the-omega-institute/trureturing`;
- `"A384336"` with Left to Solve/open-math-agents pull-request searches;
- the prime number theorem and prime inversion reference.

The [OEIS search result](https://oeis.org/A384336) supplied the definition; a subsequent direct opening failed. The targeted identifier searches did not surface relevant arXiv or repository results. These were limited searches, not an exhaustive prior-art review. No novelty or priority claim is made.

Observed timestamps, read using `TZ=Asia/Tokyo date`, were **2026-12-06 09:10:20 JST** during the search work and **2026-12-06 09:18:01 JST** at final verification.

Programs and scratch outputs (not included here):

- `audit.py`
- `audit_results.json`
- `audit_stdout.txt`
- `sequence_u32.bin`
- `supplement.py`
- `supplement_results.json`

The main audit and supplementary checks exited successfully. Saved main results matched the captured JSON output, and the saved sequence checksum was verified.

**Remaining mathematical requirement:** to improve the unrestricted exponent, one needs a bound on the actual temporal sharing of proper-divisor events—or an equivalent uniform control of the non-isolated \(3\)-multiple lattice—that improves on (22) and (31). The exact windows expose that requirement, but the bounds proved here do not yet supply it.
