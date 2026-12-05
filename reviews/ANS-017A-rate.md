> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2 and §5 were checked by Claude (`ANS-020-claude-referee-of-ANS-017-018.md`): correct. **§1, §3, §4 and §6–§8 have not been refereed.** Line references to the request
> and to earlier reports refer to their first versions. References to the request are replaced by short
> descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-017A — Rate bootstrap, mass balance, and conditional power bounds

**Status: partial positive result.** I do not prove an unconditional fixed-power lower bound, exclude \(W_2\) for A384336, or prove recurrence of \(7\) for A124056.

I do obtain fixed-power lower bounds **inside saturated counter-worlds**:

| Setting | Proved lower bound |
|---|---|
| Parent sequence, saturated \(W_4\) with emitters \(\{3,4,5,e\}\) | \(U_N\ge N^{1/24-o(1)}\) |
| The saturated branch under nonrecurrence of \(7\), where \(e\ge11\) | \(U_N\ge N^{1/21-o(1)}\) |
| A384336 under \(W_2\) | \(U_N\ge N^{1/18-o(1)}\) |

These bounds hold for all sufficiently large \(N\), conditional on the indicated worlds. They **do not contradict** the available upper bounds.

The useful replacement for the proposed bootstrap is:

> In a saturated world, use a positive-density set of infrequently visited integers, rather than primes, in the crossing argument. This changes the divisor-recursion coefficient from \(O(\log N)\) to a constant.

Unconditionally, the crossing argument and Theorem F yield a direct proof of the already-known quasi-polynomial scale:
\[
\boxed{
\liminf_{N\to\infty}
\frac{\log(U_N+3)\log\log N}{\log N}
\ge \frac{\log 2}{6}.
}
\]
This uses an optimization of the stated finite E/F theorem. It does not require the lower-bound sieve used in the window formulation of H″. It is a paper proof, not a new Lean verification.

All logarithms below are natural unless a base is displayed. No priority claim is made.

## 1. Definitions and the relation between R1 and R2

For the parent sequence, use
\[
F(0)=1,\qquad
F(n+1)=\#\{0\le j\le n:F(j)\mid F(n)\}.
\]
Write
\[
D_N(x)=\#\{0\le t\le N:F(t)=x\},\qquad
A_N(x)=\sum_{d\mid x}D_N(d),
\]
\[
U_N=D_N(3),\qquad
m_N=\min\{x\ge1:D_N(x)=0\}.
\]

Thus \(F(t+1)=A_t(F(t))\), and \(F(n)\le n\) for \(n\ge1\). The initial terms imply that \(1\) occurs twice and \(2\) once. The \(j\)-th occurrence of \(3\) outputs \(j+2\).

### Proposition 1 — PROVED

For sufficiently large \(N\),
\[
\boxed{
U_N+2\le m_N\ll (U_N+2)\log(U_N+3).
}
\tag{1}
\]

**Proof.** By time \(N\), the visits to \(3\) through time \(N-1\) have supplied every integer through \(U_{N-1}+2\). Since \(U_{N-1}\ge U_N-1\),
\[
m_N\ge U_N+2.
\]

Every prime below \(m_N\) has appeared by time \(N\). Its first occurrence produces a \(3\) by time \(N+1\); these successor positions are distinct. This includes the unique occurrence of \(2\). Hence
\[
\pi(m_N-1)\le U_{N+1}\le U_N+1.
\]
The standard Chebyshev lower bound for \(\pi\) gives the upper bound in (1). ∎

Consequently, existence of a positive exponent in R1 is equivalent to existence of one in R2, allowing an arbitrarily small loss in the exponent.

There is also a necessary correction to the request: the intended full recurrence conjecture concerns **every integer at least \(3\)**. The integers \(1,2\) have finite multiplicity.

## 2. A sharper uniform crossing bound

### 2.1 Crossing from the definition

For every positive integer \(x\),
\[
\boxed{
\pi(A_N(x))
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)+U_{N+2}.
}
\tag{2}
\]

**Proof.** Start the counter of \(x\) at zero. Every occurrence of a divisor increases it by one. Each prime level through \(A_N(x)\) is crossed exactly once.

A crossing at a proper-divisor event is charged to that event. A crossing at an own event \(F(t)=x\) outputs that prime at time \(t+1\). The prime's first occurrence then supplies a \(3\) by time \(N+2\). Distinct prime levels give distinct first-prime successor positions. ∎

Choose
\[
R=C\log(N+3)\ge1,\qquad B=U_N+3,
\]
with an absolute \(C\) large enough that
\[
y\le R(\pi(y)+1)\qquad(1\le y\le N+1).
\]
Since \(U_{N+2}\le U_N+2\), (2) gives
\[
D_N(x)\le
R\left(B+\sum_{\substack{d\mid x\\d<x}}D_N(d)\right).
\tag{3}
\]

### 2.2 The divisor-recursion envelope

For \(\kappa>0\), define
\[
w_\kappa(1)=1,\qquad
w_\kappa(x)=1+\kappa\sum_{\substack{d\mid x\\d<x}}w_\kappa(d)
\quad(x>1).
\tag{4}
\]

The following elementary facts will be used repeatedly.

### Lemma 2 — PROVED

If
\[
h(x)\le B_0+\kappa\sum_{\substack{d\mid x\\d<x}}h(d)
\]
for every \(x\), then
\[
h(x)\le B_0w_\kappa(x).
\tag{5}
\]

Writing \(k=\Omega(x)\), one has
\[
\boxed{
w_\kappa(x)\le (1+\kappa)^k b(x)
\le (1+\kappa)^k k!,
}
\tag{6}
\]
where \(b(x)\) is the number of orderings of the prime multiset of \(x\).

If \(s>1\) and
\[
\kappa(\zeta(s)-1)<1,
\]
then
\[
\boxed{
\sum_{x\le X}w_\kappa(x)
\le
\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}X^s.
}
\tag{7}
\]

**Proof.** Equation (5) follows by induction on \(x\).

For each \(0\le j<k\),
\[
\sum_{\substack{d\mid x\\\Omega(d)=j}}b(d)\le b(x).
\]
Indeed, append the remaining prime factors in a fixed order to each word counted on the left. The resulting full words are distinct. Induction in (4) therefore gives
\[
\begin{aligned}
w_\kappa(x)
&\le 1+\kappa b(x)\sum_{j=0}^{k-1}(1+\kappa)^j\\
&=1+b(x)((1+\kappa)^k-1)\\
&\le b(x)(1+\kappa)^k.
\end{aligned}
\]

For (7), expanding the recursion into ordered proper-factor steps gives the nonnegative Dirichlet series
\[
\sum_{x\ge1}\frac{w_\kappa(x)}{x^s}
=
\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
\]
The condition ensures convergence, and multiplying each summand with \(x\le X\) by \(X^s\) proves the assertion. ∎

Applying this with \(\kappa=R\) and \(B_0=RB\), we obtain
\[
D_N(x)\le RBw_R(x).
\tag{8}
\]
Also, (4) gives
\[
\sum_{d\mid x}w_R(d)
=\left(1+\frac1R\right)w_R(x)-\frac1R.
\]
Hence
\[
\boxed{
\Omega(x)\le K
\quad\Longrightarrow\quad
A_N(x)\le Q_N(K):=2RB(R+1)^K K!.
}
\tag{9}
\]

In particular,
\[
A_N(x),D_N(x)
\le
(U_N+3)\exp\!\left(
O\!\left(\log\log N+K\log\log N+K\log(K+1)\right)
\right).
\tag{10}
\]

This improves the \(O(K^2)\) loss in ANS-016, Proposition 6. The multiplier is \(N^{o(1)}\) throughout the larger range
\[
K=o\!\left(\frac{\log N}{\log\log N}\right).
\]

## 3. The E/F exponent can approach \(1/6\)

The quoted \(1/10\) is a parameter choice, not the best exponent furnished by the finite theorem.

### Proposition 3 — PROVED from the established finite E/F theorem

There is \(K_N=O(\log\log N)\) such that, for every fixed \(\alpha<1/6\),
\[
\boxed{
\#\{t\le N:\Omega(F(t))\le K_N\}\ge N^\alpha
}
\tag{11}
\]
for all sufficiently large \(N\).

The same conclusion holds for A384336.

**Proof.** Use the density lemma and finite Theorem F in `factor-counting/notes/08_paper.md`, lines 272–286 and 326–344. Its density parameters have
\[
E=N^{1/100+o(1)},\qquad K_N=O(\log\log N).
\]

It suffices to consider \(1/100<\alpha<1/6\). Choose \(\varepsilon>0\) with
\[
\frac34+\frac32\alpha+4\varepsilon<1.
\]
Set, up to integer rounding,
\[
\begin{aligned}
D&=N^d,&d&=\frac34-\frac{\alpha}{2}+\varepsilon,\\
H&=N^h,&h&=\frac34+\frac{\alpha}{2}+2\varepsilon,\\
V&=N^v,&v&=h+2\varepsilon,\\
\tau_m&=N^\varepsilon.
\end{aligned}
\]
Take the initial window endpoint fixed.

Suppose its low-\(\Omega\) count \(X\) is less than \(N^\alpha\). The quantity denoted \(S\) in the finite F proof satisfies
\[
S=2(EH_s+2(X+1))=O(N^\alpha).
\]
The necessary inequalities now follow from
\[
h+d=\frac32+3\varepsilon,\qquad
d+\alpha<h,\qquad
h+\varepsilon<v,\qquad
v+\alpha<1.
\]
Specifically:

- The pair-count quantity in E0 is \(O(N^{1/2-3\varepsilon})\), so its square is \(o(N)\).
- The standard divisor bound gives \(\tau(F(t))\le\tau_m\) eventually, and \(\tau_mH<V\).
- H5 follows from \(DS=o(H)\).
- H4 follows from \(VS=o(N)\).

All hypotheses of finite Theorem F hold, contradicting \(X<N^\alpha\).

For lag one, the counter outputs are shifted by one and only finitely many seed pairs are exceptional. These change constants, not the strict exponent inequalities. The precise translation is recorded in `landing/notes/03_theorem.md`, lines 43–65. ∎

The existing ceiling remains valid. In exponent notation, the same architecture requires
\[
h+d\ge\frac32,\quad h\ge d+\alpha,\quad v\ge h,\quad v+\alpha\le1.
\]
These imply \(\alpha\le1/6\).

## 4. Unconditional closure: the quasi-polynomial scale

### Theorem 4 — PROVED

For every \(c<(\log2)/6\), eventually
\[
\boxed{
U_N\ge \exp\!\left(c\frac{\log N}{\log\log N}\right).
}
\tag{12}
\]

**Proof.** Set
\[
s=\max\{2,\log_2(6R)\}.
\]
For \(s\ge2\),
\[
\zeta(s)-1
\le2^{-s}+\int_2^\infty t^{-s}\,dt
\le3\cdot2^{-s}.
\]
Thus \(R(\zeta(s)-1)\le1/2\), and (7) gives
\[
\sum_{x\le X}D_N(x)\le3RBX^s.
\tag{13}
\]

Let \(L_N\) count the low-\(\Omega\) positions in (11). Each such position has successor at most \(Q_N(K_N)\). Successor positions are distinct, with at most one beyond time \(N\). Therefore
\[
L_N-1
\le
\sum_{x\le Q_N(K_N)}D_N(x)
\le3RB\,Q_N(K_N)^s.
\tag{14}
\]

Here
\[
s=\frac{\log\log N}{\log2}+O(1),
\]
and, by \(K_N=O(\log\log N)\),
\[
\log Q_N(K_N)
=
\log B+O((\log\log N)^2).
\]
Combining (11) and (14),
\[
\alpha\log N
\le
(s+1)\log B+O((\log\log N)^3).
\]
Hence
\[
\liminf_{N\to\infty}
\frac{\log B\log\log N}{\log N}
\ge\alpha\log2.
\]
Let \(\alpha\uparrow1/6\). ∎

This proves the growth consequence directly from the crossing inequality and E/F. It does **not** prove the stronger local-window formulation of H″.

### Why this closure does not give a fixed power

The envelope has the exact values
\[
\boxed{w_R(2^j)=(R+1)^j.}
\tag{15}
\]
Thus a bound
\[
\sum_{x\le X}w_R(x)\le C_R X^a
\]
cannot have a fixed exponent \(a\) uniformly in large \(R\): the powers of two alone require exponent at least \(\log_2(R+1)\).

Freezing the actual counts of \(1,2\) does not remove this obstruction from the relaxed recursion. One can start a geometric chain at \(4\):
\[
h(4)=B_*,\qquad
h(2^j)=RB_*(R+1)^{j-3}\quad(j\ge3).
\]
It satisfies
\[
h(2^j)=R\sum_{i=2}^{j-1}h(2^i).
\]

These are **relaxed count assignments**, not trajectories of A124056. They establish a limitation of the recursion-only envelope, not an impossibility theorem for every possible use of the dynamics.

The exact unsuccessful step is replacing the sum over the entire successor interval by a polynomial with exponent independent of \(N\). The present exponent is \(\Theta(\log\log N)\).

## 5. Positive-density crossings give conditional power bounds

This is the substantive replacement for the bootstrap in saturated worlds.

### 5.1 An elementary initial-segment tail bound

For an absolute constant \(C\),
\[
\boxed{
\#\{n\le Y:\Omega(n)>K\}
\le
CY(\log(Y+2))^{12}(3/2)^{-K}.
}
\tag{16}
\]

Indeed,
\[
\begin{aligned}
\#\{n\le Y:\Omega(n)>K\}
&\le
Y(3/2)^{-K}
\sum_{n\le Y}\frac{(3/2)^{\Omega(n)}}n\\
&\le
Y(3/2)^{-K}
\prod_{p\le Y}\left(1-\frac{3}{2p}\right)^{-1}.
\end{aligned}
\]
The elementary dyadic Chebyshev estimate bounds the product by
\(C(\log(Y+2))^{12}\); its explicit proof is in `08_paper.md`, lines 228–240.

Consequently, we can choose \(K_N=O(\log\log N)\), at least as large as the cutoff in Proposition 3, so that
\[
\#\{n\le Y:\Omega(n)>K_N\}=o(Y)
\tag{17}
\]
**uniformly for all \(1\le Y\le N+1\)**.

This uniformity concerns initial segments, not arbitrary short intervals.

### 5.2 A general transfer lemma

### Lemma 5 — PROVED

Suppose, in a specified world, there are sets \(\Phi_N\), constants \(\delta>0,C_0\), and \(K_N=O(\log\log N)\) such that:

1. For \(1\le y\le N+1\),
   \[
   |\Phi_N\cap[1,y]|\ge\delta y-C_0.
   \tag{18}
   \]
2. Their total occupancy through the needed successor horizon satisfies
   \[
   G_N:=\#\{t\le N+1:F(t)\in\Phi_N\}
   \le(U_N+1)N^{o(1)}.
   \tag{19}
   \]
3. Proposition 3 supplies the low-\(\Omega\) count for this \(K_N\).

Put
\[
\kappa=\frac{1-\delta}{\delta}.
\]
If \(s>1\) satisfies
\[
\kappa(\zeta(s)-1)<1,
\tag{20}
\]
then
\[
\boxed{
U_N\ge N^{\,1/(6(s+1))-o(1)}.
}
\tag{21}
\]

**Proof.** For each \(x\), let \(X_N(x)\) count own events whose output belongs to \(\Phi_N\). The unit-step crossing argument gives
\[
|\Phi_N\cap[1,A_N(x)]|
\le
P_N(x)+X_N(x),
\qquad
P_N(x)=\sum_{\substack{d\mid x\\d<x}}D_N(d).
\]
Since \(X_N(x)\le G_N\), (18) implies
\[
D_N(x)\le\kappa P_N(x)+B_0,
\qquad
B_0=\frac{C_0+G_N+1}{\delta}.
\tag{22}
\]
Thus
\[
B_0\le(U_N+1)N^{o(1)},\qquad
D_N(x)\le B_0w_\kappa(x).
\]

By Lemma 2 and (20),
\[
\sum_{x\le X}D_N(x)\le C_{\kappa,s}B_0X^s.
\tag{23}
\]
Moreover, every low-\(\Omega\) predecessor has successor at most
\[
Q\le C_\kappa B_0(1+\kappa)^{K_N}K_N!
\le(U_N+1)N^{o(1)}.
\tag{24}
\]

For every \(\alpha<1/6\), Proposition 3 and the injective successor-position map now give
\[
N^\alpha
\le 1+C_{\kappa,s}B_0Q^s
\le (U_N+1)^{s+1}N^{o(1)}.
\]
Let \(\alpha\uparrow1/6\). ∎

A fixed output shift, as in A384336, changes only the constant \(C_0\) and finitely many initial events. Thus the lemma applies there as well.

### 5.3 Parent sequence: establishing the rare-set hypothesis

Assume saturated \(W_4\), with emitters
\[
\mathcal E=\{3,4,5,e\},
\]
and set
\[
S=\bigcup_{a\in\mathcal E}a\mathbb N.
\]

Saturation means that every sufficiently large prime receives exactly its four emitter deliveries. Consequently, a nonemitter cannot output such a prime.

#### Uniform lifetime bound outside \(S\) — PROVED

There is a world-dependent constant \(D\) such that
\[
\boxed{
x\notin S,\quad \Omega(x)\le k
\quad\Longrightarrow\quad
\mu(x)\le \exp(D(k+1)^2).
}
\tag{25}
\]
Every occurrence of such an \(x\) has successor at most
\[
T_k=\exp(O((k+1)^2)).
\tag{26}
\]

**Proof.** Choose \(Q_0\) beyond the prime exceptions. For \(x\notin S\), all prime levels above \(Q_0\) are crossed at proper-divisor events. Therefore
\[
\pi(A_N(x))
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)+\pi(Q_0).
\]
Prime-count inversion yields, uniformly in \(x,N\),
\[
D_N(x)
\le
A(P_N(x)+1)\log(P_N(x)+2)
\tag{27}
\]
for a fixed constant \(A\).

Every divisor of \(x\notin S\) also lies outside \(S\). Starting with the frozen count of \(1\), induct on \(\Omega(x)\). Since \(\tau(x)\le2^k\), the recursive majorant can be chosen as
\[
M_k=
\left\lceil
A(2^kM_{k-1}+1)\log(2^kM_{k-1}+2)
\right\rceil.
\]
Its logarithmic increment is \(O(k+\log(k+1))\); hence
\[
\log M_k=O((k+1)^2).
\]
Finally,
\[
A_N(x)\le2^kM_k,
\]
proving (26). ∎

Define
\[
G_k(N)=\#\{t\le N:F(t)\notin S,\ \Omega(F(t))\le k\}.
\]
Each counted position has successor at most \(T_k\). Using the unconditional small-value bound (13),
\[
\begin{aligned}
G_k(N)
&\le1+\sum_{y\le T_k}D_N(y)\\
&\le
C(U_N+3)
\exp\!\left(C(k+1)^2\log\log(N+3)\right).
\end{aligned}
\tag{28}
\]
Changing the horizon by one changes only constants. Thus, for \(k=K_N=O(\log\log N)\),
\[
\boxed{G_{K_N}(N+1)\le(U_N+1)N^{o(1)}.}
\tag{29}
\]

This proves hypothesis (19); it does not assume uniform visits to integers.

### 5.4 Explicit parent exponents

The density of integers outside \(3\mathbb N\cup4\mathbb N\cup5\mathbb N\) is \(2/5\). Removing multiples of \(e\) leaves density at least
\[
\delta_S\ge\frac25-\frac1e.
\tag{30}
\]
The set is periodic, so its count through \(y\) is at least \(\delta_Sy-C_e\).

A fourth emitter has \(e\ge7\). Thus
\[
\delta_S\ge\frac9{35}>\frac14.
\]
By (17), the set
\[
\Phi_N=\{x\notin S:\Omega(x)\le K_N\}
\]
satisfies (18) with \(\delta=1/4\), eventually. Here \(\kappa=3\).

Take \(s=3\). The elementary bound
\[
\zeta(3)-1
\le\frac18+\int_2^\infty t^{-3}\,dt
=\frac14
\]
gives \(\kappa(\zeta(3)-1)\le3/4<1\). Lemma 5 proves
\[
\boxed{
W_4\text{ saturated}
\quad\Longrightarrow\quad
U_N\ge N^{1/24-o(1)}.
}
\tag{31}
\]

Under nonrecurrence of \(7\), the established saturated branch has \(e\ge11\): ANS-016, lines 80–85. Then
\[
\delta_S\ge\frac{17}{55}>\frac27.
\]
Choose \(\delta=2/7\), giving \(\kappa=5/2\), and take \(s=5/2\). We have
\[
\begin{aligned}
\zeta(5/2)-1
&\le 2^{-5/2}+3^{-5/2}+\int_3^\infty t^{-5/2}\,dt\\
&=\frac1{4\sqrt2}+\frac1{3\sqrt3}
<\frac25.
\end{aligned}
\]
Therefore (20) holds and
\[
\boxed{
\mu(7)<\infty,\quad |\mathcal E|=4
\quad\Longrightarrow\quad
U_N\ge N^{1/21-o(1)}.
}
\tag{32}
\]

By Proposition 1, the same exponents hold for the mex.

**Saturation is essential to this proof.** In the unsaturated branch \(\mathcal E=\{3,4,5\}\), a large prime may have one nonemitter delivery. The prohibition used in (27) is unavailable. I have not obtained (25)–(29) in that branch.

### 5.5 A384336 under \(W_2\)

Use the notation of ANS-015:
\[
U_N=C_N(3),\qquad S=3\mathbb N\cup4\mathbb N.
\]
The already-proved aggregate estimate, ANS-015, Theorem 4, lines 339–391, is
\[
G_k(N)
\le
C(U_N+1)\exp(C(k+1)^2\log\log(N+3)).
\tag{33}
\]
Hence \(G_{K_N}(N+1)\le(U_N+1)N^{o(1)}\).

The complement of \(S\) has density \(1/2\). By (17), choose \(\delta=4/9\) in (18), giving \(\kappa=5/4\). Taking \(s=2\),
\[
\kappa(\zeta(2)-1)
\le
\frac54\left(\frac14+\int_2^\infty t^{-2}\,dt\right)
=\frac{15}{16}<1.
\]
The shifted-counter version of Lemma 5 proves
\[
\boxed{
W_2\quad\Longrightarrow\quad U_N\ge N^{1/18-o(1)}.
}
\tag{34}
\]

This strengthens the conditional lower bound in ANS-015, §5. It remains compatible with
\[
U_N\le(1+o(1))\sqrt N.
\]

### What these conditional results do not establish

The explicit exponents are not optimal within Lemma 5. Its admissible \(s\) can approach the root of
\[
\kappa(\zeta(s)-1)=1.
\]
Nevertheless, this particular transfer, combined with E/F, has a ceiling below \(1/12\), because its exponent is
\[
\frac1{6(s+1)},\qquad s>1.
\]

Thus this improvement does not approach the \(1/2\) threshold needed by the proposed recurrence criteria. Nor does it provide a lower bound for the slow fourth emitter.

## 6. What pair injectivity and mass balance actually force

Return to the unconditional parent sequence. For this section let
\[
M=\max_{0\le t\le N+1}F(t),\qquad
H_K=\#\{0\le t\le N:\Omega(F(t))>K\}.
\]

### Proposition 6 — PROVED

If every low-\(\Omega\) predecessor through time \(N\) has successor at most \(Q\), then
\[
\boxed{N+1\le Q^2+2H_K.}
\tag{35}
\]

Also, writing
\[
B_K(M)=\#\{x\le M:\Omega(x)>K\},
\]
one has
\[
\boxed{H_K\le M B_K(M).}
\tag{36}
\]

**Proof.** Every term greater than \(Q\) has a high-\(\Omega\) predecessor. Thus there are at most \(H_K\) such terms among positions \(0,\ldots,N+1\), since \(F(0)=1\le Q\).

At most \(2H_K\) consecutive pairs have an endpoint greater than \(Q\). All remaining pairs lie in \([1,Q]^2\), which contains \(Q^2\) pairs. Pair injectivity proves (35).

For each fixed predecessor value, the outputs are strictly increasing integers at most \(M\). Its multiplicity through \(N\) is therefore at most \(M\). Summing over the \(B_K(M)\) high-\(\Omega\) values proves (36). ∎

Taking \(Q=Q_N(K)\) from (9), we obtain a precise form of the sketch's missing alternative:

\[
\boxed{
U_N\le N^\theta,\quad \theta<\tfrac12,\quad K=O(\log\log N)
\ \Longrightarrow\
H_K\ge(\tfrac12-o(1))N.
}
\tag{37}
\]

Conversely, an additional hypothesis
\[
H_K\le(\tfrac12-\varepsilon)N
\]
would give
\[
U_N\ge N^{1/2-o(1)}.
\]
It would not, by this argument, give an exponent strictly greater than \(1/2\).

### A stronger maximum tradeoff — PROVED

Suppose \(U_N\le N^\theta\), with fixed \(\theta<1/2\). Choose
\[
0<c<\frac{1/2-\theta}{2},
\qquad
K=\left\lfloor c\frac{\log N}{\log\log N}\right\rfloor.
\]
Equation (9) gives
\[
Q_N(K)\le N^{\theta+2c+o(1)}=o(\sqrt N).
\]
Thus \(H_K\ge(1/2-o(1))N\). Combining (16) and (36),
\[
N\ll M^2(\log N)^{12}(3/2)^{-K}.
\]
Therefore
\[
\boxed{
M\ge
\sqrt N\,
\exp\!\left[
\left(\frac{c\log(3/2)}2+o(1)\right)
\frac{\log N}{\log\log N}
\right].
}
\tag{38}
\]

A slow \(U_N\) therefore forces more than merely a square-root maximum. This still lies far below the available upper bound \(M\le N+1\), so it is not a contradiction.

### The quadratic mass inequality — PROVED, but insufficient

The \(j\)-th occurrence of a value has successor at least \(j\). Consequently,
\[
\boxed{
\sum_x\frac{D_N(x)(D_N(x)+1)}2
\le
\sum_{t=0}^N F(t+1)
\le(N+1)M.
}
\tag{39}
\]

For a set \(E\) of \(b\) values, Cauchy–Schwarz gives only
\[
\sum_{x\in E}D_N(x)
\le\sqrt{2b(N+1)M}.
\tag{40}
\]
For \(E=\{x\le M:\Omega(x)>K\}\), neither (40) nor (36) proves \(o(N)\) without additional control of \(M\) or the visit counts.

### Why the two proposed weights do not close the unconditional argument

For \(w(x)=1/x\), summing the proper-divisor term gives
\[
\sum_{x\le M}\frac1x\sum_{\substack{d\mid x\\d<x}}D_N(d)
=
\sum_{d\le M}\frac{D_N(d)}d
\sum_{2\le m\le M/d}\frac1m.
\tag{41}
\]
The kernel grows logarithmically. Multiplication by the crossing coefficient \(R\asymp\log N\) prevents absorption.

For \(w(x)=2^{-\Omega(x)}\), the corresponding kernel is
\[
\sum_{2\le m\le M/d}2^{-\Omega(m)}.
\tag{42}
\]
Its prime terms alone contribute \(\pi(M/d)/2\), so this is much larger.

For \(w(x)=x^{-s}\), absorption requires
\[
R(\zeta(s)-1)<1.
\]
Already the \(m=2\) term forces \(s>\log_2R\). This recovers the same depth loss as (15).

The conditional argument in §5 succeeds precisely because its coefficient \(\kappa\) is constant.

## 7. Referee verdicts on the requested sketch

| Location | Verdict | Exact outcome or missing step |
|---|---|---|
| the request: uniform low-\(\Omega\) multiplicity bound | **CORRECT.** | Equations (8)–(10) give a sharper bound using \(K!\). |
| Lines 49–50: low-\(\Omega\) predecessors have small successors | **CORRECT.** | Equation (9) makes the statement uniform and finite. |
| Lines 50–52: pair injectivity forces many large terms | **CORRECT after quantification.** | The precise statement is (35). A small \(U_N\) forces at least roughly half the positions into the high-\(\Omega\) class. |
| Lines 52–55: control high-\(\Omega\) terms through their divisors | **GAP; not closed unconditionally.** | Only already-visited divisors contribute. Moreover, \(\Omega(x)=k\) guarantees only \(\tau(x)\ge k+1\); equality holds for prime powers. The available aggregate bound is (36), which is too large. |
| Line 56: weights \(1/x\) or \(2^{-\Omega(x)}\) | **GAP.** | Their exact proper-divisor kernels are (41)–(42), and do not contract. |
| Line 57: increasing outputs imply a quadratic mass bound | **CORRECT with indexing clarified.** | The \(j\)-th output is at least \(j\); the precise bound is (39). It does not control the high-\(\Omega\) occupancy. |
| Line 58: count distinct pairs | **CORRECT, but insufficient alone.** | It gives (35)–(38), not an upper bound for \(H_K\). |
| Using the uniform estimate again on every value below the successor bound | **GAP.** | Small numerical size does not imply low \(\Omega\). Summing the valid envelope introduces exponent \(\Theta(\log\log N)\). |
| Replacing prime crossings by positive-density crossings in saturated worlds | **PROVED replacement.** | Equations (18)–(34) give conditional fixed-power bounds. |
| Applying the saturated argument to the three-emitter \(W_4\) branch | **GAP.** | A nonemitter prime delivery remains allowed; the uniform lifetime argument (27) no longer applies. |

An explicit sufficient target for an unconditional fixed power is now visible. If, in the relevant range \(X=(U_N+1)N^{o(1)}\), one could prove
\[
\sum_{x\le X}D_N(x)
\le (U_N+1)X^aN^{o(1)}
\tag{43}
\]
with an absolute \(a\), then the optimized E/F count would imply
\[
U_N\ge N^{1/(6(a+1))-o(1)}.
\]
The unconditional crossing envelope supplies \(a=\Theta(\log\log N)\), not a constant. The saturated positive-density argument supplies a constant \(a\).

### Connection to the recurrence criteria

None of the fixed-power bounds proved here feeds either criterion strongly enough:

- All the exponents are below \(1/2\).
- A lower bound for \(U_N\) concerns one emitter and does not by itself establish \(k\)-th prime visits for arbitrary \(k\).
- The A384336 criterion requires sufficiently many low-\(\Omega\) visits **outside** \(3\mathbb N\cup4\mathbb N\); a global low-\(\Omega\) count does not supply them.

For comparison, if \(k\) distinct emitters each had count at least \(N^\theta\) with \(\theta>1/2\), their consecutive output streams would supply \(k\) visits to every sufficiently large prime before time \(p^2\). ANS-016's criterion would then give recurrence of \(k+3\). No such multiple-emitter rate is proved here.

## 8. Numerical verification and measured slack

**Numerical only.** An independent program, `check_mass_balance.py`, generated the parent sequence through index \(1{,}000{,}002\). Its first 601 terms were compared against a separate literal history-counting implementation of the definition.

Results are saved in `check_mass_balance_results.json`.

The executed assertions checked:

- Pair injectivity at horizons \(10^4,10^5,10^6\).
- The crossing inequality for every \(1\le x\le M\) at those horizons: **74,425 value/horizon cases**.
- The envelope bounds for \(D_N(x)\) and \(A_N(x)\) over the same range.
- The mex inequalities, triangular mass inequality, and high-\(\Omega\) capacity inequalities.
- Four cutoffs \(K=2,4,6,8\) at each horizon.
- The exact prime-power envelope identity for \(R=1,2,10,100\), through exponent 20.

All assertions passed.

Here \(M\) includes the successor at index \(N+1\). The fixed-cutoff high-\(\Omega\) fractions are not asymptotic claims.

| \(N\) | \(U_N\) | mex | \(M\) | Fraction with \(\Omega>4\) |
|---:|---:|---:|---:|---:|
| 10,000 | 149 | 396 | 1,627 | 0.090891 |
| 100,000 | 688 | 2,824 | 9,543 | 0.130349 |
| 1,000,000 | 3,441 | 13,064 | 63,255 | 0.163645 |

At \(N=10^6\), the measurements were:

| Inequality or estimate | Measured slack |
|---|---:|
| Successor sum divided by \(\sum_x D_N(x)(D_N(x)+1)/2\) | \(32.18\) |
| \((N+1)M\) divided by the successor sum | \(14.44\) |
| Crossing RHS divided by \(\pi(A_N(x))\), occurrence-weighted median over \(x\ge3\) | \(11.97\) |
| Prime inversion \(R(\pi(A_N(x))+1)/A_N(x)\), same median | \(1.73\) |
| High-\(\Omega\) capacity \(M B_4(M)/H_4\) | \(5{,}375.20\) |
| Pair capacity \((Q^2+2H_4+1)/(N+1)\), using terminal low-\(\Omega\) counter maximum | \(575.70\) |
| Uniform bound (9) divided by that counter maximum, \(K=4\) | \(3.44\times10^6\) |
| The same ratio, \(K=8\) | \(7.75\times10^{13}\) |

For these last measurements, the finite certificate
\[
R=\left\lceil\max_{1\le y\le N+1}\frac{y}{\pi(y)+1}\right\rceil
\]
was used; at \(N=10^6\), it equals \(13\).

**The largest measured loss is the iterated uniform envelope**, especially as \(\Omega\) increases. The one-step prime inversion is comparatively inexpensive. Improving only its constant would not repair the bootstrap.

These computations do not test a counter-world, lifetime completion, or any asymptotic statement. The conditional theorems above are deductive results.

## 9. Prior-work scope, verification limits, and remaining claims

The bounded source check was completed by **2026-12-05 22:52:12 JST**, with the time read from the required system command.

I consulted the local crossing reports, the finite E/F proof, the existing \(1/6\) ceiling, and the documented prime-power obstruction. In particular:

- The recursion obstruction already appears in `factor-counting/notes/04_theory_independent.md`, lines 1751–1786.
- The E/F ceiling appears in `landing/notes/07_density.md`, lines 96–106.
- The lag-one aggregate bound used in §5.5 is ANS-015, Theorem 4.
- The saturated/unsaturated parent distinction is retained throughout.

External checks included:

- The defining recurrence and initial terms in [OEIS A124056](https://oeis.org/A124056).
- arXiv-indexed searches for `"A124056"` and `"factor-counting sequence"`; no relevant additional result was identified in the returned results.
- The existing positive-integer occurrence unit in [trureturing issue 31349](https://github.com/the-omega-institute/trureturing/issues/31349). This concerns occurrence and its established proof route, not a verified fixed-power visit-rate result.
- Searches for Left to Solve pull requests involving `376929`. The attempted direct retrieval of PR 192549 was unavailable, so no fresh claim about that PR's contents is made.

These searches are not an exhaustive literature review.


The unresolved mathematical targets are:

1. An **unconditional** positive exponent in R1/R2.
2. A power estimate for the parent’s **unsaturated** three-emitter branch.
3. A counter-world estimate strong enough to contradict the existing upper bounds.
4. The fast \(k\)-th prime-visit condition in R3.
5. A lower bound exceeding \(N^{1/2+\varepsilon}\) for the required outside-\(S\), low-\(\Omega\) occupancy in A384336.

The conditional fixed-power bounds (31), (32), and (34) are the positive outcome of this investigation; none of these five remaining claims is asserted.