> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2–§5 (Lemmas 1–2, Theorems 3–4: H ≤ U^{(ρ+γ)/2+o(1)} under W_2) were checked by Claude (`ANS-040-claude-referee-of-ANS-039.md`): correct. **§6–§9 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**UNRESOLVED: I do not obtain a contradiction to \(W_2\), but I obtain a stronger transfer bound and concentrate the remaining moment on \(\mathcal R_U\cap12\mathbb N\).**

## Executive summary

- **PROVED under \(W_2\):** let \(\zeta(\rho)=2\) and \(\zeta(\gamma)=3\). Then
  \[
  H_N\le U^{(\rho+\gamma)/2+o(1)},\qquad
  N,M_N\le U^{\rho+\gamma+o(1)}.
  \]
- **NUMERICAL:** \((\rho+\gamma)/2=1.573246587392770\ldots\). Consequently the exponent window improves to
  \[
  \boxed{0.317814132893569\ldots=\frac1{\rho+\gamma}\le\theta\le\frac13.}
  \]
- **PROVED under \(W_2\):** at \(s=1.45\), for some fixed \(\eta>0\),
  \[
  \sum_{3\nmid n}\frac{C_N(n)}{n^s}\le U^{-\eta}D_s.
  \]
  Every \(\eta<0.002032573330383\ldots\) is admissible; the decimal is numerical.
- Therefore
  \[
  \boxed{\sum_{n\in\mathcal R_U\cap12\mathbb N}\frac{C_N(n)}{n^{1.45}}
  =(1-o(1))D_{1.45}\ge U^{1.05-o(1)}.}
  \]
- The mechanism is **chronological extraction through low-rank values not divisible by \(3\)**. Their successors are at most \(VN^{o(1)}\), so the extracted events inject into visits below \(U^{1/2+o(1)}\).
- Only \(V\le C\sqrt U\) is used. The asymptotic \(V\sim\sqrt U\) is unnecessary.
- **PROVED:** the limiting chain abscissa on \(4\mathbb N\setminus3\mathbb N\) is \(1.545666647165940\ldots\), not \(1.2478\ldots\). The mixed \(3\)-driven lattice retains abscissa \(\rho\).
- ANS-037’s relaxation respects bounded lifetimes outside \(S\), but fails the stronger chronological extraction developed here.
- A modified relaxation below still defeats the desired moment bound while satisfying the **aggregate** extraction inequalities. It fails the pointwise extraction requirement, identifying a remaining loss in the argument.
- **NUMERICAL:** independently generated \(10{,}001\) terms and checked the stated unconditional identities and extraction analogues. These computations do not test \(W_2\).

## 1. Chosen line

1. I began with the two-type divisor recursion because its exact kernels determine whether bounded non-\(S\) lifetimes remove the previous obstruction.
2. The mixed lattice retains the full kernel, and the previous relaxation already has uniformly bounded non-\(S\) counters.
3. I therefore switched to chronological extraction, retaining the smaller successor scale of low-rank sources not divisible by \(3\).

All sequence asymptotics below assume \(W_2\). Statements about artificial arrays are explicitly separated.

## 2. Definitions, quantifiers, and input status

Write
\[
C_N(n)=\#\{t\le N:a(t)=n\},\qquad
F_N(n)=\sum_{d\mid n}C_N(d),
\]
\[
U=C_N(3),\quad V=C_N(4),\quad
H= \sum_n\frac{C_N(n)}n,\quad
D_s=\sum_n\frac{C_N(n)}{n^s},
\]
and
\[
A_N(X)=\sum_{n\le X}C_N(n),\qquad
S=3\mathbb N\cup4\mathbb N.
\]

The recurrence, for \(t\ge2\), is
\[
a(t+1)=F_t(a(t))-1.
\]

An assertion \(X_N\le U^{a+o(1)}\) means: for every \(\varepsilon>0\), the inequality \(X_N\le U^{a+\varepsilon}\) holds at every sufficiently large horizon. Constants and thresholds may depend on the hypothetical \(W_2\) trajectory and fixed parameters, but not on a growing value or rank.

The following inputs are inherited.

| Input | Status and location |
|---|---|
| Uniform crossing \(C_N(n)\le B_N+\kappa\sum_{d\mid n,d<n}C_N(d)\), \(B_N\le U^{1+o(1)}\), for fixed \(\kappa>1\) arbitrarily close to \(1\) | Refereed: ANS-036, lines 46–54 |
| Nonemitter inversion \(C_N(n)\ll(P_N(n)+1)\log(P_N(n)+2)\), uniformly for \(n\notin\{3,4\}\) | Refereed: ANS-036, lines 36–42; its prime inputs are in Lean |
| \(V\le C\sqrt U\) | Refereed input: ANS-029B (8), confirmed in ANS-036 §3 |
| \(D_t\le U^{1+o(1)}\) for every fixed \(t>\rho\) | Crossing consequence: ANS-023B, lines 97–118 |
| \(H\ll(D_s+1)U^{s-1+o(1)}\), for every fixed \(s>1\) | ANS-037, lines 105–125, from the refereed weighted extraction |
| \(N\le H^2U^{o(1)}\) | Harmonic capacity; the underlying inequality is in Lean |
| \(N\ge(2-o(1))U^3\), hence \(H\ge U^{3/2-o(1)}\) | Refereed cubic theorem: ANS-033A, lines 151–184; ANS-034 and ANS-036 |
| \(\sum_{n\notin\mathcal R_U}C_N(n)n^{-1.45}\le U^{1.025+o(1)}\) | ANS-037, lines 313–343; its weighting argument applies to arbitrary arrays satisfying crossing |

In particular,
\[
D_{1.45}\ge U^{1.05-o(1)}.                                      \tag{1}
\]

The proofs below use the inherited polynomial relation between \(N\) and \(U\) to convert \(N^{o(1)}\) into \(U^{o(1)}\). They do not assume the improved bounds before proving them.

## 3. Chronological extraction at the \(V\)-scale

### 3.1 Low-rank sources not divisible by \(3\)

**Lemma 1 — PROVED under \(W_2\).**  
For \(K=O(\log\log N)\), every source \(y\) with
\[
3\nmid y,\qquad \Omega(y)\le K
\]
has, through horizon \(N+1\), successor at most
\[
(V+1)N^{o(1)}\le U^{1/2+o(1)}.                              \tag{2}
\]
The bound is uniform in \(y\).

**Proof.** For nonemitters, nonemitter inversion and \(P_N(y)\le N\) give
\[
C_N(y)\le R_N\left(1+\sum_{\substack{d\mid y\\d<y}}C_N(d)\right),
\qquad R_N=O(\log(N+3)).
\]
The set \(\{y:3\nmid y\}\) is divisor-closed. Its only unfrozen emitter is \(4\), with count \(V\).

Divisor induction, enlarging a constant for \(1,2,4\), therefore gives
\[
C_N(y)\le O(V+1)(1+R_N)^{\Omega(y)}\Omega(y)!.
\]
For example, this follows by expanding the divisor recursion into ordered factor chains and bounding them by prime words with marked cuts.

Summing over divisors adds at most a factor \(2^{\Omega(y)}\). For \(\Omega(y)\le K=O(\log\log N)\), the logarithm of the resulting factor is
\[
O\!\left(K\log\log N+K\log(K+2)\right)
=O((\log\log N)^2)=o(\log N).
\]
Thus \(F_N(y)\le(V+1)N^{o(1)}\). Bounded horizon changes have the same bound. Finally use \(V\le C\sqrt U\). ∎

This establishes the required \(V\)-dependence in a uniform low-rank range. It does not assert a constant-coefficient \(V\)-envelope at unrestricted rank.

### 3.2 A set of output levels of density \(2/3-o(1)\)

Choose \(K_N=O(\log\log N)\) so that, uniformly for \(1\le z\le N+2\),
\[
\#\{m\le z:\Omega(m)>K_N\}\le\varepsilon_Nz,
\qquad \varepsilon_N\longrightarrow0.                       \tag{3}
\]
This is the uniform rank-tail estimate of ANS-019A, lines 120–150. Its elementary proof bounds
\[
\#\{m\le z:\Omega(m)>K\}
\le z(3/2)^{-K}\prod_{p\le N+2}(1-\tfrac{3}{2p})^{-1},
\]
and the product is a fixed power of \(\log(N+3)\).

Set
\[
G_N=\{m:3\nmid m,\ \Omega(m)\le K_N\}.
\]
Then
\[
\#(G_N\cap[1,z])\ge d_Nz-O(1),
\qquad d_N=\frac23-\varepsilon_N.                            \tag{4}
\]

Let \(r_N(x)\) count source positions \(t\), after the fixed initial segment and with \(t\le N-1\), for which
\[
a(t)=x,\qquad a(t+1)\in G_N.
\]
Write
\[
R=\sum_xr_N(x),\qquad R_s=\sum_x\frac{r_N(x)}{x^s}.
\]

These are completed events. Their second successors occur by \(N+1\).

### 3.3 Pointwise crossing and two-step capacity

**Lemma 2 — PROVED under \(W_2\).**  
Uniformly in the source \(x\),
\[
d_NC_N(x)
\le(1-d_N)P_N(x)+r_N(x)+O(1),                              \tag{5}
\]
where \(P_N(x)\) is the proper-divisor count; changing whether the frozen divisors are included changes only \(O(1)\).

Moreover, for some \(Q\le U^{1/2+o(1)}\),
\[
R\le A_{N+1}(Q).                                           \tag{6}
\]

**Proof.** The source counter traverses consecutive integer levels. At least a proportion \(d_N\), up to a bounded endpoint error, belong to \(G_N\). A crossing of such a level is either a proper-divisor event or an own event counted by \(r_N(x)\). Rearranging gives (5). Omitting the last source position changes the inequality by at most one.

For an event counted by \(r_N(x)\), its first successor belongs to \(G_N\). Lemma 1 bounds its second successor by \(Q\). The map \(t\mapsto t+2\) is injective, proving (6). ∎

For every fixed \(s>1\), (6) implies
\[
R\le Q^sD_s(N+1)
\le U^{s/2+o(1)}(D_s+1).                                  \tag{7}
\]

### 3.4 Summing the pointwise inequality

Multiply (5) by \(x^{-s}\) and sum. The proper-divisor contribution is at most
\[
(\zeta(s)-1)D_s.
\]
Hence
\[
\left[1-(1-d_N)\zeta(s)\right]D_s
\le R_s+O_s(1).                                            \tag{8}
\]

Define \(\gamma>1\) by
\[
\boxed{\zeta(\gamma)=3.}                                    \tag{9}
\]
For every fixed \(s>\gamma\), the coefficient in (8) is eventually bounded away from zero. Consequently
\[
\boxed{D_s\ll_s R_s+1.}                                    \tag{10}
\]

The change from the old crossing threshold is explicit: selecting \(3\)-free output levels gives density \(2/3\), while their next successors have the smaller \(V\)-scale.

## 4. Improved global transfer

**Theorem 3 — PROVED under \(W_2\).**  
For every fixed \(\gamma<s<\rho\),
\[
\boxed{D_s\le U^{\,1+(\rho-s)/2+o(1)}.}                     \tag{11}
\]
Consequently,
\[
\boxed{
H\le U^{(\rho+\gamma)/2+o(1)},\qquad
N,M_N\le U^{\rho+\gamma+o(1)}.
}                                                         \tag{12}
\]

**Proof.** Fix \(t>\rho\), so \(D_t\le U^{1+o(1)}\). Hölder, \(r_N(x)\le C_N(x)\), and (7) give
\[
R_s
\le D_t^{s/t}R^{1-s/t}
\le
U^{s/t+o(1)}
\left((D_s+1)U^{s/2+o(1)}\right)^{1-s/t}.
\]
Combining this with (10), and writing \(X=D_s+1\), gives
\[
X\ll_s
1+
U^{\,s/t+(s/2)(1-s/t)+o(1)}
X^{1-s/t}.
\]
It follows that
\[
X\le U^{\,1+(t-s)/2+o(1)}.
\]
Letting the fixed parameter \(t\downarrow\rho\) proves (11), in the quantified sense stated in §2.

Now apply the inherited general transfer:
\[
H\ll(D_s+1)U^{s-1+o(1)}
\le U^{(\rho+s)/2+o(1)}.
\]
Let \(s\downarrow\gamma\). Harmonic capacity gives the bound for \(N\); occupancy, or the inherited maximum capacity, gives the bound for \(M_N\). ∎

**Numerical values:**
\[
\begin{aligned}
\gamma&=1.41784593578735729296\ldots,\\
\frac{\rho+\gamma}{2}
&=1.57324658739277045555\ldots,\\
\rho+\gamma&=3.14649317478554091110\ldots.
\end{aligned}
\]

Thus
\[
\boxed{
U\ge N^{\,1/(\rho+\gamma)-o(1)},\qquad
\frac1{\rho+\gamma}=0.31781413289356908565\ldots.
}                                                         \tag{13}
\]

Together with the refereed cubic theorem, this gives the stated narrower window. It still leaves a genuine interval.

At \(s=1.45\), (11) gives
\[
D_{1.45}\le U^{1.1393236194990918\ldots+o(1)},               \tag{14}
\]
which is insufficient for the requested exponent \(1.025\).

## 5. The \(1.45\)-moment concentrates on \(\mathcal R_U\cap12\mathbb N\)

Put
\[
J(t)=\zeta(t)(1-3^{-t}),\qquad
J(\beta)=2.
\]
Numerically,
\[
\beta=1.54566664716594068954\ldots.                          \tag{15}
\]

Since the integers not divisible by \(3\) are divisor-closed, the original crossing estimate gives
\[
D_t^{(3\nmid)}
:=\sum_{3\nmid n}\frac{C_N(n)}{n^t}
\le U^{1+o(1)}
\qquad(t>\beta).                                          \tag{16}
\]

Restricting (5) to these sources replaces \(\zeta(s)\) in (8) by \(J(s)\). Therefore, whenever \(J(s)<3\),
\[
D_s^{(3\nmid)}
\ll_s R_s^{(3\nmid)}+1.
\]
Hölder and the same total extracted-event bound (7) give, for \(t>\beta\),
\[
D_s^{(3\nmid)}
\ll_s
1+
U^{s/t+o(1)}
\left((D_s+1)U^{s/2+o(1)}\right)^{1-s/t}.                  \tag{17}
\]

Take \(s=29/20\). Here \(J(s)<3\). Indeed,
\[
2^{-29/20}<\frac{367}{1000}
\]
gives the elementary bound
\[
\zeta(s)
\le1+2^{-s}+\int_2^\infty x^{-s}\,dx
<
1+\frac{367}{1000}+\frac{20}{9}\frac{734}{1000}
=\frac{26983}{9000}<3.                                    \tag{18}
\]

Using \(D_s\ge U^{5/2-s-o(1)}\) from (1), division of (17) by \(D_s\) gives
\[
\frac{D_s^{(3\nmid)}}{D_s}
\le
U^{\,\frac{s}{2t}(t+s-3)+o(1)}.                            \tag{19}
\]

The crucial strict inequality is
\[
\boxed{\beta<\frac{31}{20}=3-s.}                           \tag{20}
\]
Choose any fixed \(t\in(\beta,31/20)\). Then (19) has a negative exponent.

**Theorem 4 — PROVED under \(W_2\).**  
For every
\[
0<\eta<
\eta_*:=\frac{(29/20)(31/20-\beta)}{2\beta},
\]
at every sufficiently large horizon,
\[
\boxed{D_{1.45}^{(3\nmid)}\le U^{-\eta}D_{1.45}.}           \tag{21}
\]
Numerically,
\[
\eta_*=0.00203257333038364608\ldots.
\]

### An exact certificate for the strict gap

The proof does not rely on the displayed decimal for \(\beta\).

For \(t=31/20\), direct integer-power comparisons give rational upper bounds whose sum over \(n\le300,\ 3\nmid n\) is
\[
\sum_{\substack{n\le300\\3\nmid n}}n^{-t}
\le\frac{1938044}{10^6}.
\]
Also,
\[
300^{-31/20}\le\frac{145}{10^6},
\qquad
300^{-11/20}\le\frac{43410}{10^6}.
\]
For a cutoff divisible by \(3\),
\[
\sum_{\substack{n>L\\3\nmid n}}n^{-t}
\le2L^{-t}+\frac{2L^{1-t}}{3(t-1)}.
\]
Thus
\[
J(31/20)
\le
\frac{65701422}{33000000}
<2.
\]
Strict monotonicity proves (20). The accompanying program verifies these comparisons using integer arithmetic.

### Consequence for the requested region

Because
\[
\delta=\frac1{40\log1000}=\frac1{120\log10},
\]
every \(n\in\mathcal R_U\) satisfies
\[
n>U^{1/120},\qquad \Omega(n)>2\delta\log U.                  \tag{22}
\]
For \(U\ge10^{120}\), its \(2\)-adic valuation is at least \(2\), so \(\mathcal R_U\subset4\mathbb N\).

The complement estimate from ANS-037 and (21) now give
\[
\boxed{
\sum_{n\in\mathcal R_U\cap12\mathbb N}\frac{C_N(n)}{n^{1.45}}
=(1-o(1))D_{1.45}
\ge U^{1.05-o(1)}.
}                                                         \tag{23}
\]

Thus the \(4\)-only branch can be removed from the asymptotically dominant moment without proving an unrestricted \(V\)-times-chain envelope.

## 6. Exact two-type kernels

### 6.1 The triangular crossing system

Let \(D_0,D_1,D_4,D_3\) denote the \(s\)-moments over, respectively,
\[
(n,6)=1;\qquad v_2(n)=1,\ 3\nmid n;\qquad
4\mid n,\ 3\nmid n;\qquad 3\mid n.
\]
Put
\[
Z=\zeta(s)(1-2^{-s})(1-3^{-s}),\qquad
J=\zeta(s)(1-3^{-s}).
\]

Summing the crossing inequality over each type gives
\[
\begin{aligned}
D_0&\le BZ+\kappa(Z-1)D_0,\\
D_1&\le B2^{-s}Z+\kappa(Z-1)D_1+\kappa2^{-s}ZD_0,\\
D_4&\le B4^{-s}J+\kappa(J-1)D_4
       +\kappa J(4^{-s}D_0+2^{-s}D_1),\\
D_3&\le B3^{-s}\zeta(s)+\kappa(\zeta(s)-1)D_3
       +\kappa3^{-s}\zeta(s)(D_0+D_1+D_4).
\end{aligned}                                             \tag{24}
\]

These inequalities follow by writing each multiple as \(n=dq\). Extending the finite summed range only increases the right-hand sides.

They display the three different denominators:
\[
1-\kappa(Z-1),\qquad
1-\kappa(J-1),\qquad
1-\kappa(\zeta-1).                                        \tag{25}
\]

Replacing non-\(S\) counters by their lifetime bounds changes the forcing terms. It does not remove either of the last two denominators.

### 6.2 Summing the \(2\)- and \(3\)-directions exactly

Define the homogeneous chain coefficients
\[
q_\kappa(1)=1,\qquad
q_\kappa(n)=\kappa\sum_{\substack{d\mid n\\d<n}}q_\kappa(d).
\]
For formal variables \(X,Y\),
\[
\boxed{
\sum_{a,b\ge0}\sum_{(m,6)=1}
q_\kappa(2^a3^bm)\frac{X^aY^b}{m^s}
=
\frac{(1-X)(1-Y)}
{(1+\kappa)(1-X)(1-Y)-\kappa Z(s)}.
}                                                         \tag{26}
\]

**Proof.** An ordered factor contributes the Euler series
\[
\frac{Z(s)}{(1-X)(1-Y)}-1.
\]
Summing over the number of ordered factors gives a geometric series, which rearranges to (26). ∎

For the \(4\)-only branch set \(Y=0\), with the initial factor \(4\) accounted for separately. If
\[
A(s)=1+\kappa-\kappa Z(s),
\]
then
\[
[X^0]Q_\kappa=\frac1{A(s)},\qquad
[X^a]Q_\kappa=
\frac{\kappa Z(s)(1+\kappa)^{a-1}}{A(s)^{a+1}}
\quad(a\ge1).                                             \tag{27}
\]

A fixed \(2\)-adic layer has limiting threshold \(Z(s)=2\). Summing all layers at \(X=2^{-s}\) changes the threshold to \(J(s)=2\).

| Chain system, in the limit \(\kappa\downarrow1\) | Exact abscissa | Numerical value |
|---|---|---:|
| Cofactors coprime to \(6\), with fixed \(2,3\)-exponents | \(Z(\lambda)=2\) | \(1.247807208487795\ldots\) |
| Chains from \(4\) staying in \(4\mathbb N\setminus3\mathbb N\) | \(J(\beta)=2\) | \(1.545666647165941\ldots\) |
| Chains from \(3\) | \(\zeta(\rho)=2\) | \(1.728647238998184\ldots\) |
| Chains from \(3\) ending in \(12\mathbb N\) | Same \(\rho\) | Same |
| Chains restricted to primes \(2,3,5\) | \(\prod_{p=2,3,5}(1-p^{-\sigma})=1/2\) | \(1.566031252820120\ldots\) |

The root descriptions are exact. Each relevant Euler series is strictly decreasing from infinity to \(1\).

Requiring the endpoint to have any fixed minimum \(2\)-adic valuation and minimum number of factors at least \(5\) does not change these abscissae: append one fixed factor \(2^A5^K\) to each ordered factorization. This embeds the unrestricted coefficient series into the restricted tail, up to a fixed positive weight and shift.

For thresholds depending on \(U\), that observation alone is not an asymptotic counterexample. The array constructions below supply the necessary growing-scale obstruction.

### 6.3 Why bounded lifetimes do not justify summing a constant forcing series

The refined lifetime majorant is
\[
L(n)=C^{r+1}\frac{(r!)^2}{\prod a_i!},
\qquad r=\Omega(n).
\]
It is independent of the horizon, but not bounded uniformly in \(n\).

Already
\[
L(5^r)=C^{r+1}r!,
\]
so for every fixed \(s\),
\[
\sum_{r\ge0}\frac{L(5^r)}{5^{rs}}
\]
diverges: the ratio of consecutive terms tends to infinity.

This proves that **the supplied majorant has no finite Dirichlet abscissa**. It does not prove that the actual lifetime series diverges.

There is a second issue: the established crossing estimate has a forcing \(B_N=U^{1+o(1)}\) at every value. Removing non-\(S\) leaves does not automatically replace this forcing by \(V^{1+o(1)}\). The chronological argument in §§3–5 avoids that unsupported replacement.

## 7. Relaxations and the exact remaining loss

### 7.1 ANS-037 already respects non-\(S\) lifetime bounds

**CORRECT.** In ANS-037, lines 558–585, both large families are supported on values \(3d\). The padding is also supported on multiples of \(3\). Outside \(S\), the construction has only the bounded background counters:
\[
C(1)=3,\qquad C(n)\le2\quad(n\notin S,\ n>1).
\]

Thus the values \(5^c,2\cdot5^c\), and all other non-\(S\) values have uniformly bounded counts. The two-type lifetime restriction does not kill that construction.

However, the new chronological extraction does.

Let \(\sigma=\sigma_{235}\). For that construction, ANS-037 gives
\[
D_{1.45}=U^{1+\sigma-1.45+o(1)}.
\]
It also has \(D_t\le U^{1+o(1)}\) for every fixed \(t>\sigma\).

If it admitted the extraction constraints (7) and (10), the proof of Theorem 3, with \(t\downarrow\sigma\), would force
\[
D_{1.45}\le U^{1+(\sigma-1.45)/2+o(1)}.
\]
Since \(\sigma>1.45\), these exponents contradict one another.

Therefore its algebraic extraction at cutoff \(Q\asymp U\) does not extend to the new \(Q\le U^{1/2+o(1)}\) extraction.

### 7.2 A stronger aggregate relaxation still survives

The following construction shows why retaining only the **summed** extraction inequalities remains insufficient.

**PROVED about an artificial counter array.**  
There are arrays satisfying:

- crossing with coefficient \(1\) and forcing \(U\);
- uniformly bounded counters outside \(S\);
- the retained scalar capacity bounds and cubic stock;
- ordinary harmonic extraction at cutoff \(3U\);
- the aggregate \(V\)-scale weighted extraction bounds for every fixed \(s>\gamma\);

yet
\[
D_{1.45}=U^{1.088524963829401\ldots+o(1)}.
\]

They do not satisfy pointwise chronological extraction.

**Construction and proof.** Use the prime set
\[
\mathcal P=\{2,3,5,7\},
\]
and let \(f\) be its ordered-factorization function. Define \(\sigma\) by
\[
\prod_{p\in\mathcal P}(1-p^{-\sigma})=\frac12.
\]
Numerically,
\[
\sigma=1.627049927658803\ldots.
\]

There is a sequence \(m\to\infty\) of \(\mathcal P\)-smooth integers such that
\[
f(m^j)=m^{j\sigma+o(1)},\qquad j=1,2,3.                    \tag{28}
\]
To justify existence, the Dirichlet series has abscissa \(\sigma\). Since the prime support is finite, an eventual bound \(f(m)\le m^{\sigma-\varepsilon}\) would contradict that abscissa. Concatenating factorizations gives
\[
f(m^j)\ge\frac{f(m)^j}{(j\Omega(m))^{j-1}},
\]
while convergence to the right of \(\sigma\) supplies the matching upper exponent.

Set \(U=m^2\), and
\[
a=\left\lfloor\frac{U^{251/100}}{f(m^2)}\right\rfloor,
\qquad
b=\left\lfloor\frac{U^3}{f(m^3)}\right\rfloor.
\]
Take pointwise maxima of the three families
\[
\begin{array}{ll}
C(3d)\ge Uf(d),&d\mid m,\\
C(3d)\ge af(d),&d\mid m^2,\\
C(3d)\ge bf(d),&d\mid m^3.
\end{array}                                               \tag{29}
\]
Add the frozen/emitter values, the same bounded frontier background as ANS-037, and count \(12\) at every multiple of \(3\) through \(M=6U^3\).

Eventually \(1\ll a,b\ll U\). Each nonseed family entry is bounded by its proper-divisor family sum. Taking maxima preserves
\[
C(n)\le U+\sum_{\substack{d\mid n\\d<n}}C(d).               \tag{30}
\]
Outside \(S\), all counts except \(C(1)\) are at most \(2\).

The three family contributions have the following exponents:
\[
\begin{array}{c|c|c}
&\text{total count}&\text{harmonic count}\\ \hline
d\mid m&1+\sigma/2&(1+\sigma)/2\\
d\mid m^2&2.51&1.51\\
d\mid m^3&3&1.5.
\end{array}
\]
Hence
\[
N=\Theta(U^3),\qquad H=U^{1.51+o(1)}.                      \tag{31}
\]
The padding ensures \(M\le N/2\). Also \(nC(n)\le MH\): the largest relevant left-hand exponent is \(4.5\), whereas \(MH\) has exponent \(4.51\).

For \(s>\gamma\),
\[
\boxed{D_s=U^{\,1+\max(\sigma-s,0)/2+o(1)}.}               \tag{32}
\]
Indeed, for \(s<\sigma\), the three family exponents are
\[
1+\frac{\sigma-s}{2},\qquad 2.51-s,\qquad 3-\frac32s.
\]
The first is strictly largest throughout \(s>\gamma\).

The needed strict comparison follows without numerical roots: integer comparisons give \(\sigma>1.62\), and
\[
\zeta(1.4)>
1+\frac{378}{1000}+\frac{214}{1000}
+\frac52\frac{574}{1000}>3,
\]
so \(\gamma>1.4\). Thus \(\sigma+\gamma>3.02\).

Define two extraction arrays:
\[
r^{(U)}(n)=C(n)\mathbf1_{n\le3U},\qquad
r^{(V)}(n)=C(n)\mathbf1_{n\le3\sqrt U}.
\]
Their total counts equal \(A(3U)\) and \(A(3\sqrt U)\), respectively. Equations (31)–(32) show
\[
\sum_n\frac{r^{(U)}(n)}n=(1-o(1))H,
\]
and, for every fixed \(s>\gamma\),
\[
\sum_n\frac{r^{(V)}(n)}{n^s}=(1-o(1))D_s.
\]
Thus the aggregate extraction conditions survive.

At \(s=1.45\), (32) gives the claimed exponent \(1.0885249\ldots\). The general complement estimate from ANS-037 places the same leading exponent on \(\mathcal R_U\); since the large counters are on multiples of \(3\), it lies on \(\mathcal R_U\cap12\mathbb N\).

**Exact failure of the construction.** At \(n=3m^2\),
\[
C(n)=U^{2.51+o(1)},\qquad P(n)=(1+o(1))C(n).
\]
Pointwise extraction (5) would therefore require
\[
r_N(n)\ge\left(\frac13-o(1)\right)C(n).
\]
But its total \(V\)-scale capacity is only
\[
A(U^{1/2+o(1)})=U^{1+\sigma/2+o(1)}
=U^{1.8135249\ldots+o(1)}.
\]
This is impossible.

Accordingly, this is a counterexample only to arguments that retain the aggregate inequalities while discarding their source-by-source allocation. It is not a counterexample to the full chronological constraints or to A384336.

## 8. Assessment of the requested remarks

The first column refers to the request.

| Location and claim | Verdict | Explanation or repair |
|---|---|---|
| The request: large rank and size in \(\mathcal R_U\) | **CORRECT** | Equation (22); the size exponent simplifies to \(1/120\). Divisibility by \(4\) is eventual. |
| The request: finite prime counts constrain multiples | **CORRECT only as a divisor contribution** | A closed prime contributes at most \(2\) to a finite-horizon divisor sum. This does not bound visits to its multiples. Membership in \(S\) permits recurrence but does not itself prove recurrence. |
| The request: non-\(S\) chains have \(U\)-free lifetime bounds | **CORRECT pointwise; GAP if summed as bounded forcing** | The stated majorant has factorial growth and no finite Dirichlet abscissa. The separate crossing forcing \(B_N\) also remains. |
| The request: \(2^{\Omega(m)}-1\) proper \(S\)-divisors | **WRONG unless \(m\) is squarefree** | The number is \(\tau(m)-1\); the total proper-divisor count is \(3\tau(m)-1\). For \(m=25\), \(100\) has only two proper \(S\)-divisors, \(4,20\), rather than three. |
| The request: the \(4\)-only kernel is the coprime-to-\(6\) lattice | **CORRECT for a fixed \(2\)-adic layer; GAP after summing layers** | The exact summed threshold is \(J(\beta)=2\), with \(\beta>1.45\). |
| The request: exact \(2,3\)-summation might put the mixed threshold below \(1.45\) | **NO** | Formula (26) retains the full \(\zeta\)-denominator on the \(3\)-driven branch. |
| The request: bounded non-\(S\) lifetimes might kill ANS-037 | **NO** | Its non-\(S\) counters are already uniformly bounded. The new chronological extraction kills it instead. |
| The request: the \(4\)-only branch is driven by \(V\) | **CORRECT at fixed or suitably low rank; GAP for the proposed unrestricted envelope** | Lemma 1 proves the needed uniform low-rank statement. Theorem 4 then removes this branch from the dominant moment. |
| The request: heavy counters lie in \(\mathcal R_U\)-type values | **GAP as a statement about each supplier** | Moment concentration does not classify every designated heavy divisor. Equation (23) is an aggregate theorem. |
| The request: each tick has a supplier counter exceeding \(u^3\) | **CORRECT after two qualifications** | The cubic assertion concerns all but \(o(U)\) terminal ticks, and the large counter is \(F_t(y)=x+1\), not necessarily the own count \(C_t(y)\). |

The improved maximum bound also narrows cubic terminal targets:
\[
u^{3-o(1)}\le x\le u^{\rho+\gamma+o(1)}.
\]
If \(x=u^{3+\alpha}\), then
\[
0\le\alpha\le\rho+\gamma-3+o(1)
=0.14649317478554\ldots+o(1).                               \tag{33}
\]

Occupancy still bounds the absolute time of an event:
\[
t\ge2x-\tau(y)^2.
\]
It does not supply an additional cost \(2x\) after the preceding tick. Summing these absolute-time lower bounds as disjoint costs would be invalid.

## 9. Numerical verification and execution record

**NUMERICAL only.** The independent program `audit.py` generated the sequence from lagged eligible-history counts, omitting the current source when computing its successor.

The completed run checked:

- \(10{,}001\) generated terms;
- direct agreement with literal history counting for terms \(3,\ldots,2000\): \(1{,}998\) checks;
- the inclusive divisor-counter recurrence, strictly increasing outputs from each source, and occupancy at all \(9{,}999\) source positions \(2,\ldots,10{,}000\);
- the four triangular inequalities (24), using the measured finite crossing residual, at three horizons;
- pointwise restricted-extraction analogues and the two-step capacity injection at those horizons;
- \(729\) ordered-factorization coefficients, checking the exact generating-function identity on the exponent box \(0\le a,b,c\le8\);
- the integer certificates used for the strict root comparisons.

All assertions in the final run passed.

| \(N\) | \(U\) | \(V\) | \(D_{1.45}\) | Moment on \(\mathcal R_U\) | Moment on \(\mathcal R_U\cap12\mathbb N\) |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 29.057803 | 2.309961 | 0.025324 |
| 5,000 | 97 | 78 | 77.351528 | 7.486993 | 0.155621 |
| 10,000 | 147 | 123 | 117.733893 | 11.605458 | 0.265411 |

At these horizons, \(\delta\log U<1\), so \(\mathcal R_U\) still includes values with \(v_2(n)=1\). The eventual inclusion in \(4\mathbb N\) must not be imposed on these computations.

The roots were calculated at 60-digit working precision. Their displayed decimals are numerical; the decisive inequalities \(J(1.55)<2\) and \(\zeta(1.45)<3\) have the exact certificates above.

A first exploratory numerical root call failed to converge and was replaced by bracketing. An initial proposed finite Euler-product lower bound was also insufficient; the audit caught it, and it was replaced by a valid finite rational sum.

Programs and scratch output (not included here):

- `audit.py`
- `audit_results.json`

The external searches were recorded on **2026-12-06 at 11:55:20 JST**, read using the date command. Searches covered the exact identifier `A384336` on OEIS, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull-request URLs. The last three returned no results. The [OEIS entry](https://oeis.org/A384336) gives the defining recurrence and records infinite recurrence of values other than \(1,2\) as conjectural. These were limited searches; no priority claim is made.

The remaining task is now specifically to control
\[
\boxed{\sum_{n\in\mathcal R_U\cap12\mathbb N}
\frac{C_N(n)}{n^{1.45}}}
\]
while retaining the **pointwise** chronological extraction condition (5) and its common \(V\)-scale capacity. The desired \(U^{1.025+o(1)}\) upper bound, and hence the infinitude of occurrences of \(5\), remain unproved.
