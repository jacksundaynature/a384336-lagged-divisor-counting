> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). Its §§1–7.3 (the free-slot theorem M_N ≤ U^{1+ρ_E+ε} in every world F_m, and its F_7 consequences in the three-emitter case) were refereed by Claude (`ANS-048-claude-referee-of-ANS-055.md`): correct. **§7.4 and §§8–11 are not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

**PROVED: In every \(F_m\) world with full emitter set \(E\), regardless of the number \(f=m-3-|E|\ge0\) of free prime slots, for every \(\varepsilon>0\) one eventually has \(M_N\le U_N^{\,1+\rho_E+\varepsilon}\), where \(\zeta(\rho_E)=1/(1-\delta_E)\) and \(\delta_E=\operatorname{dens}(\mathbb N\setminus S_E)\).**

## Executive summary

- **PROVED:** The prime-output budget is valid before compulsory deliveries finish. At source horizon \(N\), large-prime outputs from all nonemitters number at most \(f(U_N+2)\).
- The useful strengthening is **localization by prime value**: for every finite set \(\mathcal P\) of sufficiently large primes, all nonemitters together output members of \(\mathcal P\) at most \(f|\mathcal P|\) times, over their entire lifetimes.
- **PROVED:** Once lower-rank counters are bounded, at most \(f\) sources at the next rank can exceed a suitable prime-inversion threshold.
- This gives a density-preserving construction: after absorbing finitely many initial ranks into a constant, remove those exceptional sources and their multiples. The density lost is at most \(f2^{-K_0}\).
- On the remaining divisor-closed set, the uniform bound \(\log\Lambda_k=O((k+1)^2)\) holds. Its low-rank occurrences have the required bound \((U_N+1)N^{o(1)}\).
- **PROVED:** The crossing, transfer, and return chain therefore works with any \(\delta<\delta_E\), giving the theorem in the first line.
- For \(F_7\), \(E=\{3,4,5\}\), this proves a subcubic maximum bound. Numerically, \(1+\rho_E=2.977375433178\ldots\).
- The original, unpruned \(G_K\) must be distinguished from the count used in this proof. For every fixed \(K\), \(G_K=U^{1+o(1)}\). At \(K=\lceil11\log\log N\rceil\), the bound established here is \(G_K\le U^{1+\rho_E+o(1)}\); its near-linear bound remains unproved.
- **PROVED:** Every sufficiently late composite predecessor of \(3\) in the three-emitter \(F_7\) case is a fresh semiprime.
- The terminal identity still needs the advance-prime term:
  \[
  U_N=\pi(d_{N-1})+A_{N-1}+S_{2,N}+O(1).
  \]
- **PROVED:** Only \(O(\sqrt{U_N\log U_N})\) fresh composite predecessors seen by \(N\) can have received even one compulsory emitter delivery by \(N\). Thus complete-lifetime output charges generally belong to later horizons.
- **PROVED:** Large distinct-prime semiprimes have at most \(15\) visits; their nonemitter arrivals have a global \(O(U\log^2 U)\) budget. This does not give \(o(U)\).
- **NUMERICAL:** All scalar fresh-semiprime histories were enumerated, with clock-label placements; independent enumeration agreed on all \(688\) pair/square profiles. The finite accounting LP is feasible, including both a fresh-semiprime-dominated case and an advance-prime-dominated case.
- **UNRESOLVED:** Recurrence of \(7\). The analytic obstruction is repaired; the terminal counting obstruction remains.

## 1. Setting and quantifiers

Use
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
U_N=C_N(3),\qquad
M_N=\max_{t\le N}a(t),\qquad
A_N(X)=\sum_{x\le X}C_N(x).
\]

The accepted inputs are the frozen counts of \(1,2\), recurrence of \(3,4,5,6\), and the recurrence/counter facts in note 13. In particular,
\[
C_N(1)=3,\quad C_N(2)=2\quad(N\ge5),
\qquad
a(t+1)=F_t(a(t))-1.
\tag{1}
\]

An emitter is a recurring value with no recurring proper divisor. Throughout, **\(E\) means the full emitter set**, not merely a known subset. Set
\[
D=\mathbb N\setminus S_E,
\qquad
S_E=\bigcup_{e\in E}e\mathbb N.
\]

Under \(F_m\), put
\[
r=m-3,\qquad h=|E|,\qquad f=r-h.
\]

The following structural facts justify the hypotheses used below.

1. Every emitter eventually outputs consecutive integers, and therefore delivers every sufficiently large integer exactly once.
2. The \((m-2)\)-nd visit to a sufficiently large prime outputs \(m\). Hence all sufficiently large primes have at most \(r\) visits.
3. Consequently \(E\) is finite and \(h\le r\).
4. Every recurring value has an emitter among its divisors. Thus every fixed \(x\in D\), and every divisor of such an \(x\), occurs finitely often.

The inclusion of all odd primes below \(m\) in \(E\) additionally uses recurrence below \(m\). For \(m=7\), that is among the accepted inputs. The analytic theorem itself only needs the structural facts above and recurrence of \(3\).

All conditional asymptotic assertions mean:

> For each fixed hypothetical world satisfying the hypotheses, and for each stated fixed parameter, there is a threshold after which the estimate holds at every horizon.

Constants may depend on that world and on fixed parameters. No uniformity in the world is asserted.

## 2. The prime budget, with exact horizons

Choose \(P_0\) sufficiently large that every prime \(p\ge P_0\):

- receives exactly one delivery from each emitter;
- has lifetime multiplicity at most \(r\);
- lies beyond all initial exceptions.

### Lemma 1. Localized lifetime budget — PROVED

For every finite set \(\mathcal P\) of primes at least \(P_0\),
\[
\boxed{
\#\{t\ge2:a(t)\notin E,\ a(t+1)\in\mathcal P\}
\le f|\mathcal P|.
}
\tag{2}
\]

**Proof.** Each \(p\in\mathcal P\) has at most \(r\) arrivals in total, of which \(h\) are its compulsory emitter deliveries. Therefore it has at most \(r-h=f\) nonemitter arrivals. Sum over \(p\). ∎

This argument does not require those compulsory deliveries to have happened at the horizon under consideration.

Define the source-horizon count
\[
B_N=\#\{2\le t\le N:a(t)\notin E,\ a(t+1)\ge P_0
\text{ is prime}\}.
\]

Every prime counted here has appeared by \(N+1\). The first visit of an odd prime is followed by a \(3\), so
\[
\#\{p\ge P_0:C_{N+1}(p)>0\}
\le U_{N+2}\le U_N+2.
\]
Consequently,
\[
\boxed{B_N\le f(U_N+2).}
\tag{3}
\]

Thus the request, is correct with explicit source/arrival endpoints. There is no pending-delivery correction in (3). Such a correction is needed when charging an extra arrival to an already-produced \(6\), which is a different assertion.

### Lemma 2. Prime crossing — PROVED

For every source \(x\), the pre-values of its divisor events through \(N\) are
\[
0,1,\ldots,F_N(x)-1.
\]
Every prime pre-value is either an own output or a proper-divisor pre-value. Own outputs are distinct. Hence
\[
\pi(F_N(x)-1)\le U_N+3+P_N(x).
\tag{4}
\]

If \(x\notin E\), let
\[
q_N(x)=\#\{2\le t\le N:a(t)=x,\ a(t+1)\ge P_0
\text{ is prime}\}.
\]
Then the more precise version is
\[
\boxed{
\pi(F_N(x)-1)\le c_0+q_N(x)+P_N(x),
\qquad c_0=\pi(P_0-1).
}
\tag{5}
\]

The \(c_0\) term is necessary when \(q_N(x)\) counts only large primes.

Elementary prime inversion gives the unconditional bound from note 13:
\[
F_N(x)\le R_N\bigl(U_N+3+P_N(x)\bigr),
\qquad
R_N=1+6\log(12N+18).
\tag{6}
\]

For later use, its unconditional occupancy consequence is
\[
\boxed{
A_N(X)\le4R_N(U_N+3)X^{z_N},
\qquad
z_N=2+\lceil\log_2(6R_N)\rceil.
}
\tag{7}
\]

For completeness, define
\[
w(1)=R_N,\qquad
w(n)=R_N\left(1+\sum_{\substack{d\mid n\\d<n}}w(d)\right).
\]
Induction gives \(C_N(n)\le(U_N+3)w(n)\). The nonnegative divisor-chain expansion gives
\[
\sum_{n\ge1}\frac{w(n)}{n^z}
=
\frac{R_N\zeta(z)}{1-R_N(\zeta(z)-1)}.
\]
At \(z=z_N\), the estimate
\[
\zeta(z)-1\le3\,2^{-z}
\]
bounds this series by \(4R_N\), proving (7).

## 3. At most \(f\) exceptional sources at each rank

This is the step that permits a quantitative reconstruction of the chain.

### Lemma 3. Scarce exceptions — PROVED

Let \(\mathcal X\subseteq\mathbb N\setminus E\) be a set of sources satisfying
\[
P_t(x)\le B
\qquad(x\in\mathcal X,\ t\ge1),
\]
where \(B\) is a nonnegative integer.

Put
\[
H=(f+1)B+1.
\]
Let \(\mathcal P\) be the first \(H\) primes at least \(P_0\), let \(p_*\) be the largest, and put \(L=p_*+1\).

Then
\[
\boxed{
\#\{x\in\mathcal X:\sup_t F_t(x)\ge L\}\le f.
}
\tag{8}
\]

**Proof.** A source reaching \(F_t(x)\ge L\) crosses all \(H\) prime levels in \(\mathcal P\). At most \(B\) can be proper-divisor pre-values. It therefore outputs at least \(H-B\) members of \(\mathcal P\).

If \(f+1\) distinct sources did so, their total outputs into \(\mathcal P\) would exceed its capacity, because
\[
(f+1)(H-B)-fH
=H-(f+1)B
=1.
\]
This contradicts (2). ∎

Notice that (8) uses the localized budget (2), not merely the scalar bound \(B_N=O(U_N)\).

### Lemma 4. Fixed-rank uniform finiteness — PROVED

For every fixed integer \(k\ge0\),
\[
\Gamma_k:=
\sup_{\substack{x\in D\\\Omega(x)\le k}}\sup_t F_t(x)
<\infty.
\tag{9}
\]

**Proof.** The base case is \(\Gamma_0=3\).

Suppose \(\Gamma_{k-1}<\infty\). Every rank-\(k\) source in \(D\) has
\[
P_t(x)\le(\tau(x)-1)\Gamma_{k-1}
\le2^k\Gamma_{k-1}.
\]
Apply Lemma 3 with \(B=2^k\Gamma_{k-1}\). All but at most \(f\) such sources have a uniform counter bound \(L\).

Each exceptional source is a fixed member of \(D\). All of its divisors occur finitely often, so its lifetime counter is finite. Taking the maximum over these finitely many exceptions proves (9). ∎

This establishes qualitative finiteness even with free slots. It does **not** establish a controlled growth rate for the unpruned \(\Gamma_k\): the finitely many exceptional lifetime counts can enter that recurrence.

For every fixed \(K\), however, (9) already gives
\[
\boxed{G_K(N)=U_N^{1+o(1)}.}
\tag{10}
\]

Indeed, successors of the relevant occurrences lie below \(\Gamma_K\), so
\[
G_K(N)\le1+A_{N+1}(\Gamma_K).
\]
For every fixed \(Q\), induction in (4), using prime inversion, gives
\[
A_N(Q)\le c_Q(U_N+1)
\bigl(\log(U_N+2)\bigr)^{\lfloor\log_2Q\rfloor}.
\tag{11}
\]
Here one can first prove
\[
C_N(n)\le c_n(U_N+1)
\bigl(\log(U_N+2)\bigr)^{\Omega(n)}
\]
for each fixed \(n\). Equations (10)–(11) follow.

The issue is uniformity when \(K\) grows with \(N\). The next construction resolves that issue for the crossing argument.

## 4. Density-preserving removal of exceptional divisors

### Theorem 5. A large divisor-closed set with quantitative counter bounds — PROVED

For every \(\eta>0\), there is a fixed divisor-closed set
\[
D_\eta\subseteq D
\]
such that:

1. For all real \(X\ge1\),
   \[
   \#(D_\eta\cap[1,X])
   \ge(\delta_E-\eta)X-O_E(1).
   \tag{12}
   \]

2. There is a constant \(c_\eta\) such that, for every \(k\ge0\),
   \[
   \boxed{
   \sup_{\substack{x\in D_\eta\\\Omega(x)\le k}}\sup_t F_t(x)
   \le \exp\bigl(c_\eta(k+1)^2\bigr).
   }
   \tag{13}
   \]

**Proof.**

Choose an integer \(K_0\) so large that
\[
f2^{-K_0}<\eta.
\tag{14}
\]
If \(f=0\), no removal is needed.

By Lemma 4, choose a finite integer \(\Lambda_{K_0}\ge\Gamma_{K_0}\). Starting above rank \(K_0\), construct sets \(\mathcal B_k\) and bounds \(\Lambda_k\) inductively.

At rank \(k>K_0\), consider those \(x\in D\) of rank \(k\) divisible by no previously removed value. Every proper divisor of such an \(x\) has survived the earlier stages and has rank below \(k\). Thus
\[
P_t(x)\le2^k\Lambda_{k-1}.
\]

Set
\[
B_k=2^k\Lambda_{k-1},\qquad
H_k=(f+1)B_k+1.
\]
Let \(p_k\) be the \(H_k\)-th prime at least \(P_0\), and set
\[
\Lambda_k=p_k+1.
\]
Let \(\mathcal B_k\) consist of the currently eligible rank-\(k\) sources whose lifetime counter reaches \(\Lambda_k\). Lemma 3 gives
\[
|\mathcal B_k|\le f.
\tag{15}
\]
Remove these sources and all their multiples from the test set.

Define
\[
D_\eta
=
D\setminus
\bigcup_{k>K_0}\ \bigcup_{b\in\mathcal B_k}b\mathbb N.
\tag{16}
\]
This set is divisor-closed. For a surviving rank-\(k\) value, later removals at larger ranks cannot affect the argument, and
\[
F_t(x)<\Lambda_k
\]
at every horizon.

Elementary prime inversion gives
\[
\Lambda_k
\le
1+6\bigl(\pi(P_0-1)+H_k\bigr)
\log\!\bigl(6(\pi(P_0-1)+H_k)\bigr).
\]
Writing \(\lambda_k=\log\Lambda_k\), this implies
\[
\lambda_k
\le
\lambda_{k-1}
+k\log2
+O\!\left(\log(\lambda_{k-1}+k+2)+1\right).
\tag{17}
\]
Induction, starting from the fixed finite \(\Lambda_{K_0}\), gives
\[
\lambda_k=O_\eta((k+1)^2).
\]
Enlarging the constant to cover ranks below \(K_0\) proves (13).

Finally, every \(b\in\mathcal B_k\) satisfies \(b\ge2^k\). Hence
\[
\sum_{k>K_0}\sum_{b\in\mathcal B_k}\frac1b
\le
f\sum_{k>K_0}2^{-k}
=
f2^{-K_0}<\eta.
\tag{18}
\]
The number of removed integers at most \(X\) is at most \(X\) times this sum.

The original set \(D\) is periodic, with density \(\delta_E\), so
\[
\#(D\cap[1,X])\ge\delta_EX-O_E(1).
\]
Subtracting the removal bound proves (12). ∎

Two points about this construction matter:

- It removes **test values**, not events from the sequence. All counters remain the actual counters.
- For each desired density loss, \(K_0\) is fixed before \(N\to\infty\). Its potentially enormous starting constant causes no asymptotic gap.

### Corollary 6. Near-linear low-rank count on the retained set — PROVED

Let
\[
K_N=\lceil11\log\log N\rceil
\]
for sufficiently large \(N\), and define
\[
G_N^\eta
=
\#\{j\le N+1:a(j)\in D_\eta,\ \Omega(a(j))\le K_N\}.
\]

Then
\[
\boxed{
G_N^\eta
\le
(U_N+1)\exp\!\bigl(O_\eta((\log\log N)^3)\bigr)
=
(U_N+1)N^{o(1)}.
}
\tag{19}
\]

**Proof.** Apart from the possible position \(1\), every counted occurrence has a distinct successor position at most \(N+2\), whose value is at most
\[
\Lambda_{K_N}\le\exp(O_\eta((\log\log N)^2)).
\]
Apply (7) at horizon \(N+2\), using \(U_{N+2}\le U_N+2\) and \(z_{N+2}=O(\log\log N)\). ∎

### Corollary 7. Crossing with the original density threshold — PROVED

For every fixed \(\delta<\delta_E\), put
\[
\kappa=\frac{1-\delta}{\delta}.
\]
There is a sequence \(B_N\) satisfying
\[
B_N\le(U_N+1)N^{o(1)}
\]
such that, for every sufficiently large \(N\) and every integer \(x\ge1\),
\[
\boxed{C_N(x)\le\kappa P_N(x)+B_N.}
\tag{20}
\]

**Proof.** Choose \(\eta<(\delta_E-\delta)/2\). The elementary rank tail used in note 13 gives
\[
\#\{n\le X:\Omega(n)>K_N\}\le\epsilon_NX,
\qquad
\epsilon_N\to0,
\quad X\le N.
\tag{21}
\]
For example,
\[
\epsilon_N\ll
(2/3)^{K_N}(1+\log N)^{3e/2}\to0.
\]

Combining (12) and (21), for all large \(N\),
\[
\#\{n\le X:n\in D_\eta,\ \Omega(n)\le K_N\}
\ge\delta X-L_E,
\tag{22}
\]
where \(L_E\) is fixed.

Take \(X=F_N(x)-1\). Own outputs outside this test set number at most \((1-\delta)X+L_E\). Own outputs inside it number at most \(G_N^\eta\), since they occur at distinct positions through \(N+1\). Allowing the exceptional own event at position \(1\),
\[
C_N(x)
\le
1+(1-\delta)(C_N(x)+P_N(x))+L_E+G_N^\eta.
\]
Rearrange and use (19). ∎

This proves the missing crossing estimate without asserting a near-linear bound for the original, unpruned \(G_{K_N}\).

## 5. Transfer, return, and the maximum exponent

Here are the remaining steps, including their dependence on a general error exponent.

### Theorem 8. General transfer rule — PROVED

Suppose that, for every fixed \(\delta<\delta_E\), a crossing estimate
\[
C_N(x)\le\kappa P_N(x)+B_N,\qquad
\kappa=\frac{1-\delta}{\delta},
\]
holds uniformly in \(x\), with
\[
B_N\le(U_N+1)^\gamma N^{o(1)}
\]
for a fixed \(\gamma>0\).

Then, for every \(\varepsilon>0\),
\[
\boxed{
M_N\le
U_N^{\,\gamma(1+\rho_E)+\varepsilon}
}
\tag{23}
\]
at every sufficiently large horizon.

In particular, an original-set estimate
\[
G_{K_N}(N+1)\le(U_N+1)^\gamma N^{o(1)}
\]
would imply (23). Corollary 7 establishes the needed crossing hypothesis with \(\gamma=1\).

**Proof.**

Fix \(s>\rho_E\). Choose \(\delta<\delta_E\) sufficiently close to \(\delta_E\) that
\[
\kappa(\zeta(s)-1)<1.
\tag{24}
\]

Define
\[
W(1)=1,\qquad
W(n)=1+\kappa\sum_{\substack{d\mid n\\d<n}}W(d).
\]
Divisor induction gives
\[
C_N(n)\le B_NW(n).
\tag{25}
\]
The nonnegative chain expansion gives
\[
\sum_{n\ge1}\frac{W(n)}{n^s}
=
\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}
=:Z_{s,\kappa}<\infty.
\tag{26}
\]

Put \(q=1+\kappa\). If \(m(n)\) denotes the number of prime words of \(n\), then
\[
W(n)\le q^{\Omega(n)}m(n).
\tag{27}
\]
Indeed, prime words of divisors of any fixed rank inject into prime words of \(n\), and induction sums the resulting geometric series. Therefore
\[
F_N(y)
\le
B_N(\Omega(y)+1)q^{\Omega(y)}\Omega(y)!.
\tag{28}
\]

Define
\[
H_N=\sum_x\frac{C_N(x)}x.
\]

Choose \(K''=\lceil13\log\log N\rceil\), so that the rank-tail proportion is at most \(1/(4h_N)\), where \(h_N=\sum_{n\le N}1/n\). Let \(r_N(x)\) count source events \(2\le t\le N\) with \(a(t)=x\) and \(\Omega(a(t+1))\le K''\).

Crossing the low-rank counter levels gives
\[
(1-\epsilon)C_N(x)\le\epsilon P_N(x)+r_N(x)+1.
\]
After division by \(x\) and summation, using
\[
\sum_{x\le N}\frac{P_N(x)}x\le h_NH_N,
\]
we obtain
\[
H_N\le2\sum_x\frac{r_N(x)}x+2h_N.
\tag{29}
\]

By (28), the second successor of every event counted by \(r_N\) is at most
\[
Q_N=(U_N+1)^\gamma N^{o(1)}.
\]
The corresponding second-successor positions are distinct, so
\[
\sum_xr_N(x)\le A_{N+2}(Q_N).
\]
Splitting the weighted sum at \(Q_N\),
\[
\begin{aligned}
\sum_x\frac{r_N(x)}x
&\le
\sum_{x\le Q_N}\frac{C_{N+2}(x)}x+
\frac{A_{N+2}(Q_N)}{Q_N}\\
&\le
2\sum_{x\le Q_N}\frac{C_{N+2}(x)}x\\
&\le
2Q_N^{s-1}B_{N+2}Z_{s,\kappa}.
\end{aligned}
\]
Thus
\[
\boxed{H_N\le(U_N+1)^{\gamma s}N^{o(1)}.}
\tag{30}
\]

Next let
\[
\mathcal G_N=
\left\{n:\Omega(n)\le
\left\lceil10\frac{\log N}{\log\log N}\right\rceil\right\}.
\]
By (25)–(27) and
\[
\sum_{\substack{n\le N\\\Omega(n)=j}}\frac{m(n)}n
\le
\left(\sum_{p\le N}\frac1p\right)^j,
\qquad
\sum_{p\le N}\frac1p=O(\log\log N),
\]
we have
\[
\boxed{
H_{\mathcal G_N}
:=\sum_{n\in\mathcal G_N}\frac{C_N(n)}n
\le(U_N+1)^\gamma N^{o(1)}.
}
\tag{31}
\]

Here is the unconditional return argument. Put
\[
T_N=\max_{n\le N}\tau(n),\qquad J_N=\max_n C_N(n).
\]
For a divisor-closed set \(\mathcal G\),
\[
\sum_{\substack{y\le X\\y\in\mathcal G}}F_N(y)
\le XH_{\mathcal G}.
\tag{32}
\]
For a visited source \(x\), its own events through \(N-2\) have distinct successors. Splitting those successors according to membership in \(\mathcal G\) and whether \(F_N(y)>Q\) gives
\[
C_N(x)
\le
3+b_{\mathcal G}(X_x)
+\frac{X_xH_{\mathcal G}}Q
+A_N(Q),
\qquad X_x=F_N(x)-1.
\tag{33}
\]

The elementary divisor estimate
\[
\log T_N\le(2\log2+o(1))\frac{\log N}{\log\log N}
\]
and the rank tail imply
\[
b_{\mathcal G_N}(X)\le\frac{X}{4T_N}
\qquad(1\le X\le N)
\]
eventually.

Apply (33) to a source attaining \(J_N\), and take
\[
Q=\lceil4T_NH_{\mathcal G_N}\rceil.
\]
Since \(X_x\le T_NJ_N\),
\[
J_N\le2A_N(Q)+6.
\]
Also \(M_N\le T_NJ_N\) and \(A_N(Q)\le QH_N\), giving
\[
M_N\le16T_N^2H_{\mathcal G_N}H_N.
\tag{34}
\]

Equations (30)–(34) imply
\[
M_N\le(U_N+1)^{\gamma(1+s)}N^{o(1)}.
\tag{35}
\]
Since
\[
N=\sum_xC_N(x)\le M_NH_N,
\]
we obtain
\[
N\le(U_N+1)^{\gamma(1+2s)}N^{o(1)}.
\]
Therefore \(\log N=O(\log U_N)\), and every \(N^{o(1)}\) factor above becomes \(U_N^{o(1)}\).

Finally choose \(s>\rho_E\) arbitrarily close to \(\rho_E\). This proves (23). ∎

### Application to free-slot worlds

Corollary 7 supplies \(\gamma=1\). Hence
\[
\boxed{
\forall\varepsilon>0\ \exists N_\varepsilon\
\forall N\ge N_\varepsilon:
\quad M_N\le U_N^{1+\rho_E+\varepsilon}.
}
\tag{36}
\]

The number of free slots affects the construction and its constants, but not this exponent.

For \(E=\{3,4,5\}\),
\[
\delta_E=
\left(1-\frac13\right)
\left(1-\frac14\right)
\left(1-\frac15\right)=\frac25,
\]
so
\[
\zeta(\rho_E)=\frac53.
\]

The strict inequality \(\rho_E<2\) follows without numerical root finding:
\[
\zeta(2)
<
\sum_{n=1}^{10}\frac1{n^2}+\frac1{10}
=
\frac{2095337}{1270080}
<
\frac53.
\]
Consequently (36) is subcubic.

**Numerical values:**
\[
\rho_E=1.977375433178288304\ldots,
\qquad
1+\rho_E=2.977375433178288304\ldots.
\tag{37}
\]

For comparison, if only an original-set exponent \(\gamma\) were available, the subcubic condition from Theorem 8 would be
\[
\gamma<\frac3{1+\rho_E}
=1.007598829012\ldots.
\]
The retained-set construction attains the needed crossing exponent \(\gamma=1\).

## 6. What is proved for the original \(G_K\)

The distinction between \(D\) and \(D_\eta\) should remain explicit.

From (5), divisor induction gives a finite-horizon bound of the form
\[
F_N(x)
\le
L_{K,N}
\left(c_0+1+\sum_{d\mid x}q_N(d)\right)
\quad
(x\in D,\ \Omega(x)\le K),
\tag{38}
\]
where one may take
\[
L_{K,N}
=
2^{(K+1)(K+2)/2}(\widehat R_N+1)^{K+1},
\qquad
\widehat R_N=1+6\log(6(N+c_0+1)).
\]
Thus for \(K=O(\log\log N)\),
\[
F_N(x)\le(U_N+1)N^{o(1)}.
\tag{39}
\]

A poor/rich split based only on \(q_N(x)\) does not control (38): a poor source can have a rich proper divisor. The bound on the number of rich sources does not bound the number of their visited multiples.

The results established here are:

- **Fixed \(K\):**
  \[
  G_K(N)=U_N^{1+o(1)}
  \]
  by (10).

- **Growing \(K_N=\lceil11\log\log N\rceil\), on \(D_\eta\):**
  \[
  G_N^\eta=(U_N+1)N^{o(1)}
  \]
  by (19).

- **The original growing-rank count:**
  \[
  \boxed{
  \forall\varepsilon>0,\qquad
  G_{K_N}(N)\le U_N^{1+\rho_E+\varepsilon}
  \quad\text{eventually}.
  }
  \tag{40}
  \]

To prove the last assertion, (28) bounds successors of all rank-\(\le K_N\) occurrences by \(Q=(U_N+1)N^{o(1)}\). Hence
\[
G_{K_N}(N)\le1+A_{N+1}(Q)
\le1+B_{N+1}Z_{s,\kappa}Q^s.
\]
Use the bootstrap from Theorem 8 and let \(s\downarrow\rho_E\).

I do not claim that (40) is optimal, or that the original growing-rank \(G_{K_N}\) has a near-linear bound. The crossing proof obtains its near-linear error from \(D_\eta\).

## 7. The \(F_7\) terminal count and the remaining obstruction

Assume throughout this section
\[
F_7,\qquad E=\{3,4,5\}.
\]

### 7.1 Freshness and rank two — PROVED

If a sufficiently late occurrence of \(3\) has predecessor \(x\), then
\[
F_t(x)=4.
\]
The three occurrences of \(1\) and the current visit to \(x\) already account for all four contributions. Therefore \(x\) is fresh and has no previously visited proper divisor greater than \(1\).

Let \(u\) be its \(3\)-clock. If \(x\) is composite, every prime factor exceeds \(u+2\), because the \(3\)-stream has already delivered every smaller odd prime. Thus
\[
x\ge(u+3)^{\Omega(x)}.
\tag{41}
\]

Apply the subcubic bound at this event horizon. Equation (41) rules out \(\Omega(x)\ge3\) for all sufficiently late events. Hence every sufficiently late composite predecessor of \(3\) is a fresh semiprime, including the possibility of a square.

### 7.2 The advance-prime term cannot be dropped

At arrival horizon \(H\), put
\[
d_H=
\max\bigl(C_{H-1}(3)+2,\ C_{H-1}(4)+4,\ C_{H-1}(5)+2\bigr)
\]
and
\[
A_H=
\#\{p\ge P_0:p>d_H,\ C_H(p)>0\}.
\]

Every prime in \([P_0,d_H]\) has received an emitter delivery. Therefore
\[
\#\{p\ge P_0:C_H(p)>0\}
=
\pi(d_H)-\pi(P_0-1)+A_H.
\tag{42}
\]

Let \(S_{2,N}\) count fresh semiprime predecessors of \(3\) through \(N\). The rank reduction above gives
\[
\boxed{
U_N=\pi(d_{N-1})+A_{N-1}+S_{2,N}+O(1).
}
\tag{43}
\]

The ordered-clock inequalities give, with \(c_1\ge c_2\ge c_3\) the sorted emitter counts,
\[
U_N\ge\pi(c_1(N))-2,\quad
C_N(4)\ge\pi(c_2(N))-2,\quad
C_N(5)\ge\pi(c_3(N))-2.
\tag{44}
\]
In particular,
\[
d_H=O(U_H\log(U_H+2)).
\tag{45}
\]
This only gives \(\pi(d_H)=O(U_H)\), not \(o(U_H)\).

Likewise, the free-slot budget permits \(A_H\) to be of order \(U_H\). An advance prime has no compulsory arrival yet, so in this one-slot world it has exactly one visit at that horizon.

For completeness, if \(X_H\) counts extra prime arrivals, \(Q_4(H)\) counts primes already visited four times, and \(D_H^{\rm pending}\) counts extra arrivals awaiting compulsory completion, then
\[
X_H=Q_4(H)+D_H^{\rm pending},
\qquad
Q_4(H)\le C_{H+1}(6).
\tag{46}
\]
The pending term cannot be omitted.

### 7.3 Most fresh composites cannot yet have compulsory deliveries — PROVED

Let \(\mathcal T_N\) be the fresh composite predecessors of \(3\) seen by \(N\) which have received at least one emitter delivery by \(N\).

If \(x\in\mathcal T_N\) first produced its \(3\) at clock \(u\), then
\[
(u+3)^2\le x\le d_N+O(1).
\]
The corresponding clocks are distinct. By (45),
\[
\boxed{
|\mathcal T_N|
=
O(\sqrt{U_N\log(U_N+2)}).
}
\tag{47}
\]

Thus, if fresh semiprimes supply a positive proportion of the \(3\)'s at horizon \(N\), all but \(o(U_N)\) of those semiprimes are still awaiting **every** compulsory product delivery.

This establishes the horizon obstruction quantitatively.

### 7.4 A semiprime extra-arrival budget exists — PROVED

Choose a cutoff after the last occurrences of the finitely many forbidden values
\[
7,11,13,14,17,19,22,23,26.
\]
Then choose the parameter primes sufficiently large that the relevant semiprimes have no visits before this cutoff.

For distinct primes \(p,q\), at the \(j\)-th visit to \(pq\),
\[
y_j=2+j+s_j,\qquad
s_j=C(p)+C(q)\le8.
\tag{48}
\]
At the last own visit, all three compulsory product deliveries have occurred, so \(s_j\ge6\).

Let \(b_i\) be the \(i\)-th forbidden level starting from \(7\). If the current number of prime-divisor events is \(s\), an own output cannot reach \(b_{s+1}\): all \(s+1\) forbidden levels would have to be skipped using only \(s\) such events.

For \(s=6,7,8\),
\[
b_7=22,\qquad b_8=23,\qquad b_9=26.
\]
Together with \(y_j=2+j+s\), this gives
\[
\boxed{\mu(pq)\le15.}
\tag{49}
\]

For a square,
\[
y_j=2+j+C(p),\qquad C(p)\le4.
\]
At its last visit \(C(p)\ge3\). The same argument, using \(b_4=14\) and \(b_5=17\), gives
\[
\boxed{\mu(p^2)\le10.}
\tag{50}
\]
For \(C(p)=3\), the nominal length \(8\) would itself output forbidden \(13\), so that case has length at most \(7\).

Each such semiprime has three compulsory deliveries. Consequently there are at most \(12\) nonemitter arrivals per distinct-prime product and at most \(7\) per square.

Moreover, the first visit of a distinct-prime product outputs one of
\[
T=\{3,4,5,6,8,9,10\}.
\]
Therefore the number of distinct sufficiently large products visited by \(N\) is at most
\[
\sum_{v\in T}C_{N+1}(v).
\tag{51}
\]

Unconditional prime inversion and (44) give
\[
C_N(4),C_N(5),C_N(6),C_N(9)=O(U_N\log(U_N+2)),
\]
\[
C_N(8),C_N(10)=O(U_N(\log(U_N+2))^2).
\]
Thus
\[
\boxed{
\text{nonemitter arrivals at these semiprimes through source horizon }N
=
O(U_N(\log(U_N+2))^2).
}
\tag{52}
\]

This is an analogue of the prime budget, but it supplies no power saving over the possible \(S_{2,N}\asymp U_N\).

## 8. Complete finite local-history specification and enumeration

The enumeration concerns **complete histories in the local counter/stream-order model**. Every sufficiently late actual fresh semiprime induces one of these histories. A history in the model is not asserted to extend to the full recurrence.

### 8.1 Exhaustive scalar description

For \(pq\), \(p<q\), let
\[
R=\mu(p)+\mu(q)\in\{6,7,8\}.
\]
A scalar history consists of
\[
s_1,\ldots,s_\ell,\qquad y_j=2+j+s_j,
\]
subject to:

1. \(s_1=0\), and \(0\le s_1\le\cdots\le s_\ell\le R\);
2. every \(y_j\) belongs to \(3\mathbb N\cup4\mathbb N\cup5\mathbb N\);
3. there are distinct compulsory indices
   \[
   2\le j_1<j_2<j_3\le\ell
   \]
   such that
   \[
   s_{j_k}\ge2k\qquad(k=1,2,3).
   \tag{53}
   \]

Remaining prime events may occur after the last product visit. Thus \(s_\ell=R\) is not imposed when \(R>6\).

For a square, replace \(R\) by \(3\) or \(4\), and replace the threshold \(2k\) in (53) by \(k\).

These conditions are necessary. They are also sufficient for the projected model: arrange the six compulsory prime events in the order
\[
p_A,q_A,p_B,q_B,p_C,q_C,
\]
place the compulsory product events at the selected indices, and place any extra prime events after these six. This realizes every allowed scalar sequence; leftover prime events can occur after the last own visit.

Outputs are strictly increasing, so the number of outputs equal to a small value \(v\) is exactly
\[
b_v(h)=\sum_{j=1}^{\ell}\mathbf1_{\{2+j+s_j=v\}}\in\{0,1\}.
\tag{54}
\]

The catalog records every scalar history, every admissible ordered triple of compulsory own indices, and all coefficients \(b_v\) for \(3\le v\le25\).

### 8.2 Complete clock-label description

To retain all stream orders, use states
\[
(P,Q,O,e_p,e_q,j),
\]
where \(P,Q,O\subseteq\{A,B,C\}\) record the compulsory \(p,q,pq\) deliveries, \(e_p,e_q\in\{0,1\}\) record the permitted extra prime arrivals, and \(j\) is the number of product visits.

The initial state is the fresh product visit:
\[
(\varnothing,\varnothing,\varnothing,0,0,1).
\]

Transitions are:

- deliver \(p\) from label \(i\notin P\);
- deliver \(q\) from label \(i\in P\setminus Q\);
- take an available extra prime arrival;
- take a product visit, with output
  \[
  2+(j+1)+|P|+|Q|+e_p+e_q,
  \]
  provided it is allowed;
- label that product visit either extra, or compulsory from a label in \(P\cap Q\setminus O\).

An accepting state has all compulsory labels used and all required prime visits completed. Further optional product visits are represented by continuing the path before accepting.

This finite directed graph gives all labelled histories in the specified model. Exhaustiveness follows by reading any history event by event; conversely every permitted transition respects the counter formula and each stream order \(p<q<pq\).

For an emitter \(e\), its compulsory product delivery occurs when its count reaches \(pq-b_e\), with
\[
b_3=2,\qquad b_4=4,\qquad b_5=2.
\]
Thus the compulsory labels give the precise clock-frontier events. The scalar \(s_j\) additionally records how many factor visits precede each output.

### 8.3 Enumeration results — NUMERICAL

| Source | Prime-event total \(R\) | Scalar profiles | Possible lifetime lengths | Compulsory-index placements |
|---|---:|---:|---|---:|
| \(pq\) | 6 | 50 | \(4,7,8,10,12,13\) | 219 |
| \(pq\) | 7 | 171 | \(4,6,7,8,9,10,11,12,13\) | 1,181 |
| \(pq\) | 8 | 420 | \(4,5,6,7,8,9,10,11,12,13,14,15\) | 4,318 |
| \(p^2\) | 3 | 14 | \(4,5,7\) | 37 |
| \(p^2\) | 4 | 33 | \(4,5,6,7,9,10\) | 112 |

Depth-first generation and a separate iterative enumeration agreed on all \(688\) scalar profiles.

Dynamic programming counted the labelled pair histories:

| \((\mu(p),\mu(q))\) | Labelled histories |
|---|---:|
| \((3,3)\) | 11,730 |
| \((3,4)\) | 341,364 |
| \((4,3)\) | 341,364 |
| \((4,4)\) | 8,888,280 |

Every fresh scalar profile has at least three outputs in
\[
\{4,5,6,8,9,10,12\}.
\]
These are lifetime counts, subject to the horizon restriction in (47).

In particular, the history
\[
s=(0,2,4,6),\qquad y=(3,6,9,12)
\tag{55}
\]
survives. Its three later visits can be exactly the three compulsory product deliveries. It therefore imposes no early \(4\)- or \(5\)-output charge.

## 9. Linear accounting: feasible relaxations, not a contradiction

### 9.1 Finite-horizon accounting

Let \(P_j(N)\) count sufficiently large primes having exactly \(j\) visits through source horizon \(N\), for \(1\le j\le4\).

For every complete fresh-semiprime history \(h\), and every current prefix length \(k\), let \(S_{h,k}(N)\) count sources of that type whose first \(k\) own visits have occurred. Set
\[
b_{v,h,k}=\sum_{j\le k}\mathbf1_{\{y_j(h)=v\}}.
\]

Partitioning source events gives
\[
\boxed{
C_{N+1}(v)
=
\sum_{j=1}^4\mathbf1_{\{3\le v\le j+2\}}P_j(N)
+\sum_{h,k}b_{v,h,k}S_{h,k}(N)
+O_v(N)+O(1),
}
\tag{56}
\]
where \(O_v(N)\ge0\) counts outputs from the remaining sources.

After the rank reduction, \(O_3(N)=O(1)\).

At leading order after normalization by \(U_N\), (47) forces cohorts with a compulsory product delivery already completed to have zero coefficient. The surviving prefixes with no compulsory product delivery reduce to \(173\) distinct output vectors, including the single-output prefix \((3)\).

The prime budget supplies, at the same leading order,
\[
A+P_4\le X\le1,\qquad A\le P_1,
\tag{57}
\]
where \(A\) is the normalized advance-prime count and \(X\) the normalized extra-prime count.

The ordered-clock inequalities do not impose positive leading coefficients when the clocks are \(O(U)\), because \(\pi(c)/U\to0\). A zero leading coefficient permits a count that diverges sublinearly.

### 9.2 Exact rational LP result — NUMERICAL, with exact certificates

The implemented finite LP contains:

- all \(173\) retained fresh-prefix vectors;
- the four prime cohorts;
- the “other source” terms for all allowed outputs \(3\le v\le25\);
- the small-value counts;
- the advance and extra prime counts;
- \(209\) variables, \(17\) equalities, and \(33\) inequalities.

It includes (56)–(57), the normalization \(C(3)=1\), \(O_3=0\), and strengthened small-source inequalities
\[
C(v)\le1+\sum_{\substack{d\mid v\\3\le d<v}}C(d),
\qquad C(v)\le1.
\]
These restrictions are stronger than the available \(O(U\log^aU)\) bounds; feasibility under them therefore also demonstrates feasibility under those weaker bounds.

An exact rational solver returned:

\[
\boxed{\max\text{ normalized fresh-semiprime count}=1,}
\tag{58}
\]
and, when fresh cohorts are set to zero,
\[
\boxed{\max\text{ normalized advance-prime count}=1.}
\tag{59}
\]

Simple exact witnesses explain both results:

- **Fresh case:** put weight \(1\) on the prefix \((3)\), set \(C(3)=1\), and set all other leading coefficients to zero.
- **Advance-prime case:** put \(P_1=A=X=C(3)=1\), and all other leading coefficients zero.

The normalized \(3\)-equation bounds each objective by \(1\), so these witnesses certify the optima independently of the solver.

### 9.3 Exponent accounting

Let the exponents of \(H,M,J,N\), and a necessary heavy supplier counter be \(h,\mu,j,n,t\). The established analytic bounds and supplier requirement give the projection
\[
\begin{gathered}
1\le h\le\rho_E,\qquad
\mu,j\le1+\rho_E,\\
\mu\le1+h,\qquad
\mu\le j,\qquad
n\le\mu+h,\qquad
j\le n,\\
2\le t\le j,\qquad t\le\mu.
\end{gathered}
\tag{60}
\]

It has the exact feasible point
\[
(h,\mu,j,n,t)=(1,2,2,2,2).
\tag{61}
\]
Thus the rank-two supplier cost is compatible with the analytic bounds. The rational LP using the upper threshold \(s=1.99\) returned minimum \(\mu=2\); the witness (61) also satisfies the displayed inequalities with the actual \(\rho_E>1\).

These are feasible **projections and accounting relaxations**. They do not construct an \(F_7\) trajectory. They also do not encode every source-specific chronological constraint of the full recurrence. I obtained no infeasibility certificate for that full system.

A sufficient terminal improvement would be
\[
d_{N-1}=o(U_N\log U_N),
\qquad
A_{N-1}+S_{2,N}=o(U_N),
\tag{62}
\]
or a different combined upper bound making the right side of (43) strictly smaller than \(U_N\). No such improvement is proved here.

## 10. Line-specific assessment

| Location | Verdict | Explanation or repair |
|---|---|---|
| the request: global prime budget | **CORRECT** | Equation (3) gives the explicit source-horizon bound. Future compulsory arrivals already reserve their slots. |
| the request: inversion using \(p_x\) | **GAP in notation** | If \(p_x\) counts only budgeted large primes, add \(c_0=\pi(P_0-1)\), as in (5). |
| the request: poor/rich split | **GAP** | A poor source can inherit a large proper-divisor counter. The number of rich sources does not bound their visited multiples. |
| Note 13, lines 128–145, applied unchanged with free slots | **GAP, repaired here** | Fixed-rank finiteness survives, but its unpruned growth rate is not supplied by the original proof. Theorem 5 provides the quantitative bound on a set of arbitrarily close density. |
| ANS-053, lines 304–317: three-emitter analytic obstruction | **CORRECT assessment of the old proof; now repaired** | Theorem 5 and Corollary 7 replace the saturated prime-avoidance entrance. |
| the request: density threshold and subsequent chain | **CORRECT** | Theorem 8 gives the general exponent \(\gamma(1+\rho_E)\); the new crossing proof has \(\gamma=1\). |
| the request: late composite predecessors are semiprimes | **CORRECT, now proved in this case** | Equations (36) and (41) give the rank reduction. |
| the request: prime-plus-semiprime count without advance primes | **GAP** | Add \(A_{N-1}\), as in (43). The free slot permits first arrivals beyond every emitter frontier. |
| the request: fourth prime visits supply \(6\)'s | **CORRECT with endpoints** | \(Q_4(H)\le C_{H+1}(6)\). It does not bound all extra arrivals without the pending term in (46). |
| the request: heavy supplier counter | **CORRECT, insufficient for contradiction** | The exponent projection (60) remains feasible at supplier exponent \(2\). |
| the request: semiprime extra-arrival budget | **CORRECT after quantification** | The lifetime caps are \(15\) and \(10\); the resulting aggregate budget is (52), not an \(o(U)\) estimate. |
| the request: complete histories and LP | **COMPLETED for the stated finite local model; full recurrence unresolved** | The catalog and labelled graph are exhaustive for that model. The finite accounting LP is feasible. |

## 11. Numerical checks, reproducibility, and scope

### Real-sequence checks — NUMERICAL

An independently written divisor-counter generator produced positions \(1\) through \(10{,}003\). Direct evaluation of the defining recurrence separately checked source positions \(2\) through \(2{,}000\).

| Check | Verified instances |
|---|---:|
| Direct defining recurrence | 1,999 |
| Strict increase of repeated-source outputs | 9,120 |
| Odd-prime successor formula | 2,279 |
| Odd-semiprime successor formula | 1,903 |
| Freshness and roughness of \(3\)-predecessors | 147 |
| Ordered-clock inequalities | 29,991 |
| Unconditional prime inversion | 11,000 |
| Distinct-prime endpoint bounds | 2 |

The inversion checks covered every \(1\le x\le N\) at \(N=1{,}000\) and \(N=10{,}000\).

| \(N\) | \(U\) | \(C(4)\) | \(C(5)\) | \(C(6)\) | \(M\) | Distinct primes | Advance primes above the three-stream frontier, \(p\ge7\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 26 | 25 | 247 | 34 | 23 |
| 10,000 | 147 | 123 | 111 | 111 | 1,494 | 148 | 113 |

No composite predecessor of \(3\) appeared in this tested prefix.

These computations check unconditional identities. They do **not** test the hypothetical \(F_7\) prime cap: the actual prefix contains primes with far more than four visits.

### Reproducibility

The following files were created only in the designated working folder:

- `audit.py`: sequence checks, scalar-history enumeration, and labelled-history dynamic programming.
- `supplement.py`: independent iterative enumeration and exact rational LP checks.
- `history_catalog.csv`: all \(688\) scalar profiles, compulsory-index placements, and small-output coefficients.
- `results.json`: numerical sequence and history results.
- `supplement_results.json`: retained prefixes and LP results.

Both verification scripts completed successfully in the final verification run. The recorded clock reading was **2026-12-06 15:22:10 JST**, obtained using `TZ=Asia/Tokyo date`.

### Prior-work search and execution limits

During the interval bounded by the recorded readings **15:05:52 JST** and **15:15:24 JST** on **2026-12-06**, I searched for A384336 in OEIS, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests. Exact targeted searches for the latter three returned no matching results. Broader searches returned repository index pages, not an additional proof of the crossing statement. The OEIS indexed result records the first-odd-prime successor property; direct opening of the entry failed. A secondary indexed sequence listing supplied the defining recurrence and matching initial terms. These searches are limited and establish no global novelty claim. [OEIS A384336](https://oeis.org/A384336), [indexed sequence listing](https://sequencedb.net/index.html?p=1466&s=%21monotonic).


**Remaining mathematical task:** control the combined advance-prime and fresh-semiprime contribution in (43), with its actual chronology. The free-slot crossing estimate and the subcubic bound in the three-emitter \(F_7\) case are established above; recurrence of \(7\) is not.