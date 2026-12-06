> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human. It has **not** been refereed by Claude; its lines on the unreachable part of its padded array were checked by the next Codex report (ANS-043A). It is published as context for ANS-043A. Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

**UNRESOLVED: I do not obtain a contradiction to \(W_2\), and the exponent window remains \(1/(\rho+\gamma)\le\theta\le1/3\).**

**Executive summary**

- **PROVED, new:** the four-class density/extraction relaxation defined below has exact optimal transfer exponent
  \[
  \sigma_*=\frac{\rho+\gamma}{2},
  \qquad \zeta(\rho)=2,\quad \zeta(\gamma)=3.
  \]
- This optimality includes simultaneous, source-by-source crossing inequalities for **every union** of the four divisibility classes, together with their three successor-scale capacity bounds. It is stronger than the aggregate relaxation in ANS-039.
- **PROVED, new:** an explicit integer counter-array construction attains
  \[
  H=U^{\sigma_*+o(1)},\qquad
  D_{1.45}=U^{1+(\rho-1.45)/2+o(1)},
  \]
  while satisfying those inequalities, bounded non-\(S\) counters, and the scalar cubic and harmonic-capacity bounds.
- **Important limitation:** this construction is not a trajectory. It fails successor reachability. Thus it proves optimality of the specified relaxation, not impossibility of improving the full chronological argument.
- **PROVED, new:** splitting the source lattice completely gives an additional threshold
  \[
  \zeta(\alpha)(1-2^{-\alpha})=2,\qquad \alpha=1.3777851698\ldots
  \]
  for the \(3\)-divisible, non-\(4\)-divisible branch. The \(12\mathbb N\) branch retains the full \(\rho\)-kernel.
- **PROVED:** thin support and large factor rank alone do not give a power saving in the two-step pair capacity. A one-point counter array already has \((1-o(1))H^2\) admissible pairs.
- **PROVED within the relaxation:** iteration gives \(\rho\mapsto\sigma_*\mapsto\sigma_*\). The binding constraints are the full-lattice thresholds \(\zeta(\rho)=2\), \(\zeta(\gamma)=3\), and the \(U^{1/2}\) extraction scale.
- **NUMERICAL:** \(\sigma_*=1.573246587392770\ldots\); the remaining transfer gap is \(0.073246587392770\ldots\).
- **NUMERICAL:** an independently generated prefix of \(20{,}001\) terms passed the unconditional checks described below. The counter-array checks also passed.
- The missing ingredient remains a joint use of **actual supplier reachability and chronological allocation**, beyond the density and capacity inequalities optimized here.

**1. Chosen line**

1. I chose the four-way extraction split because its densities, successor scales, and divisor kernels can all be calculated exactly.
2. I retained source-by-source inequalities, since ANS-039 explicitly identified their loss as the defect in its relaxation.
3. After obtaining a sharp obstruction for this strengthened relaxation, I examined localized pair capacity and identified the additional reachability condition that the obstruction fails.

All assertions about A384336 below assume \(W_2\), unless explicitly called unconditional. Counter-array constructions and local target histories are separate relaxations.

**2. Definitions, quantifiers, and input status**

Use
\[
C_N(n)=\#\{t\le N:a(t)=n\},\qquad
P_N(n)=\sum_{\substack{d\mid n\\d<n}}C_N(d),\qquad
F_N(n)=P_N(n)+C_N(n),
\]
and
\[
U=C_N(3),\quad V=C_N(4),\quad
H=\sum_n\frac{C_N(n)}n,\quad
D_s=\sum_n\frac{C_N(n)}{n^s},\quad
A(X)=\sum_{n\le X}C_N(n).
\]

The recurrence is
\[
a(t+1)=F_t(a(t))-1.
\]

An upper bound \(X\le U^{b+o(1)}\) means that, for every fixed \(\eta>0\), \(X\le U^{b+\eta}\) at every sufficiently large horizon. The counter-array asymptotics below hold as the integer parameter \(U\) tends to infinity through squares.

| Input | Status |
|---|---|
| Recurrence, harmonic capacity, occupancy | Lean results reported in ANS-036, §6; no Lean process was run here |
| Uniform crossing \(C_N(n)\le B_N+\kappa P_N(n)\), \(B_N\le U^{1+o(1)}\), fixed \(\kappa>1\) arbitrarily close to \(1\) | Refereed: ANS-036, §1 |
| Nonemitter inversion and bounded-rank successor estimates | Refereed: ANS-036, §1 |
| \(V\ll\sqrt U\) | Refereed: ANS-036, §3 |
| \(D_t\le U^{1+o(1)}\) for fixed \(t>\rho\) | Consequence of the refereed crossing inequality |
| Cubic lower bound \(N\ge(2-o(1))U^3\) | Refereed: ANS-033A, lines 151–184; ANS-036, §§2,6 |
| Weighted complement estimate outside \(\mathcal R_U\) | Refereed: ANS-038, §1 |
| ANS-039’s \(V\)-scale extraction and transfer | Re-derived below; the steps used are **CORRECT** |
| Sharpness construction, six-class kernel, and pair-capacity obstruction below | **New proofs in this answer; not externally refereed or formalized** |

Here
\[
\delta=\frac1{40\log1000},\qquad
\mathcal R_U=
\left\{n:v_2(n)>\delta\log U,\ 
\sum_{p\ge5}v_p(n)>\delta\log U\right\}.
\]

**3. The simultaneous four-class extraction system**

Partition the positive integers into
\[
\begin{aligned}
E_0&=\{n:3\nmid n,\ 4\nmid n\},\\
E_4&=4\mathbb N\setminus3\mathbb N,\\
E_3&=3\mathbb N\setminus4\mathbb N,\\
E_{12}&=12\mathbb N.
\end{aligned}
\]

Their natural densities and low-rank successor scales are:

| Class | Density | Successor scale under \(W_2\) |
|---|---:|---:|
| \(E_0\) | \(1/2\) | \(U^{o(1)}\) |
| \(E_4\) | \(1/6\) | \(U^{1/2+o(1)}\) |
| \(E_3\) | \(1/4\) | \(U^{1+o(1)}\) |
| \(E_{12}\) | \(1/12\) | \(U^{1+o(1)}\) |

Choose \(K=O(\log\log N)\) so that the number of integers of rank exceeding \(K\) in every relevant initial interval is at most an \(\varepsilon\)-fraction, with
\[
\varepsilon=(\log U)^{-2}.
\]
The inherited polynomial relation between \(N\) and \(U\) permits this choice.

Let \(r_j(x)\) count completed events
\[
a(t)=x,\qquad a(t+1)\in E_j,\qquad \Omega(a(t+1))\le K.
\]
Boundary changes cost \(O(1)\) per source.

For a union \(B\) of classes, write
\[
d_B=\sum_{E_j\subset B}d_j,\qquad r_B(x)=\sum_{E_j\subset B}r_j(x).
\]
Counter crossing gives, simultaneously for all such unions,
\[
\boxed{
(d_B-\varepsilon)C_N(x)
\le (1-d_B+\varepsilon)P_N(x)+r_B(x)+O(1).
}
\tag{1}
\]

Indeed, at least \((d_B-\varepsilon)F_N(x)-O(1)\) crossed levels belong to the selected set. At most \(P_N(x)+O(1)\) of them can be crossed by proper-divisor events. The remainder are own events counted by \(r_B(x)\).

The two-step maps \(t\mapsto t+2\) give the joint capacities
\[
\begin{aligned}
\sum_xr_0(x)&\le A_{N+O(1)}(U^{o(1)}),\\
\sum_x(r_0+r_4)(x)&\le A_{N+O(1)}(U^{1/2+o(1)}),\\
\sum_x(r_0+r_4+r_3+r_{12})(x)
&\le A_{N+O(1)}(U^{1+o(1)}).
\end{aligned}
\tag{2}
\]

The first two classes together have density \(2/3\). This is exactly the extraction used in ANS-039, lines 158–199.

The scale \(U^{1/2+o(1)}\) is justified uniformly: the divisor-closed set \(3\nmid y\) has only the emitter \(4\); nonemitter inversion gives, for \(\Omega(y)\le K\),
\[
F_N(y)\ll(V+1)\exp\!\bigl(O(K\log\log N+K\log(K+2))\bigr)
\le U^{1/2+o(1)}.
\]
Thus ANS-039, lines 88–117, is **CORRECT** in the range used here.

**4. Exact source kernels**

A four-class partition conceals the distinction between \(v_2=0\) and \(v_2=1\). For an exact triangular system, use six classes indexed by
\[
i=\min(v_2(n),2)\in\{0,1,2\},\qquad
j=\mathbf1_{3\mid n}\in\{0,1\}.
\]

Put
\[
x=2^{-s},\quad y=3^{-s},\quad
Z(s)=\zeta(s)(1-x)(1-y).
\]
The full divisor-summation matrix, with rows denoting target classes and columns denoting divisor classes, is
\[
\boxed{
\mathcal K(s)=Z(s)\,T_2(s)\otimes T_3(s),
}
\tag{3}
\]
where
\[
T_2=
\begin{pmatrix}
1&0&0\\
x&1&0\\
x^2/(1-x)&x/(1-x)&1/(1-x)
\end{pmatrix},
\qquad
T_3=
\begin{pmatrix}
1&0\\
y/(1-y)&1/(1-y)
\end{pmatrix}.
\]
The proper-divisor matrix is \(\mathcal K(s)-I\).

**Proof.** Write a multiple as \(n=dq\). The part of \(q\) coprime to \(6\) contributes \(Z(s)\). The permitted powers of \(2\) and \(3\) contribute the displayed geometric sums. For example, moving from \(v_2(d)=1\) to \(v_2(n)\ge2\) contributes \(x/(1-x)\). Removing \(q=1\) subtracts \(I\). ∎

Consequently the diagonal kernels are:

| Source class | Diagonal kernel | Root at kernel value \(2\) |
|---|---|---:|
| \(v_2=0\) or \(1\), \(3\nmid n\) | \(Z(s)\) | \(\lambda=1.247807208487795\ldots\) |
| \(4\mid n,\ 3\nmid n\) | \(\zeta(s)(1-3^{-s})\) | \(\beta=1.545666647165941\ldots\) |
| \(v_2=0\) or \(1\), \(3\mid n\) | \(\zeta(s)(1-2^{-s})\) | \(\alpha=1.377785169837541\ldots\) |
| \(12\mid n\) | \(\zeta(s)\) | \(\rho=1.728647238998184\ldots\) |

The root descriptions are exact; the decimals are numerical.

This sharpens the proposed split: the \(3\)-divisible, non-\(4\)-divisible branch has the smaller threshold \(\alpha\). Nevertheless, the matrix is triangular, and its \(12\mathbb N\) diagonal retains the full \(\zeta\)-kernel. Splitting the other branches does not remove that diagonal obstruction.

**5. Upper bound and binding inequalities**

Set
\[
r_V=r_0+r_4,\qquad R_V=\sum_xr_V(x),\qquad
R_{V,s}=\sum_x\frac{r_V(x)}{x^s}.
\]
Summing (1) for \(B=E_0\cup E_4\) gives
\[
\left[1-\left(\frac13+\varepsilon\right)\zeta(s)\right]D_s
\le R_{V,s}+O_s(1).
\tag{4}
\]
Thus, for every fixed \(s>\gamma\),
\[
D_s\ll_s R_{V,s}+1.
\tag{5}
\]

For fixed \(\gamma<s<t\), \(t>\rho\), Hölder and (2) imply
\[
R_{V,s}
\le D_t^{s/t}R_V^{1-s/t}
\le U^{s/t+o(1)}
\left(U^{s/2+o(1)}(D_s+1)\right)^{1-s/t}.
\]
Absorption yields
\[
D_s\le U^{1+(t-s)/2+o(1)}.
\]
Letting the fixed parameter \(t\downarrow\rho\),
\[
\boxed{D_s\le U^{1+(\rho-s)/2+o(1)}\qquad(\gamma<s<\rho).}
\tag{6}
\]

For completeness, the all-class version of (1), weighted by \(1/x\), gives
\[
(1-\varepsilon)H
\le \varepsilon(\mathfrak h_M-1)H+
\sum_x\frac{r_{\rm all}(x)}x+O(\log M).
\]
Since \(M=U^{O(1)}\), we have \(\varepsilon\mathfrak h_M=o(1)\). Hence, using the last capacity in (2),
\[
H\ll D_sU^{s-1+o(1)}+O(\log U).
\tag{7}
\]
Combining (6) and (7), then taking \(s\downarrow\gamma\), proves
\[
\boxed{H\le U^{\sigma_*+o(1)},\qquad
\sigma_*=\frac{\rho+\gamma}{2}.}
\tag{8}
\]

This independently verifies the transfer calculation in ANS-039, lines 219–245.

The binding constraints are:

1. the initial full-lattice threshold \(\zeta(\rho)=2\);
2. the \(2/3\)-density extraction threshold \(\zeta(\gamma)=3\);
3. the successor cutoff \(U^{1/2+o(1)}\);
4. the final all-class cutoff \(U^{1+o(1)}\).

The following construction proves that these are genuine exponent obstructions for the specified relaxation, even when all the source-by-source inequalities (1) are retained.

**6. A sharp counter-array relaxation**

The construction in this section satisfies necessary inequalities, not the recurrence.

**6.1 An elementary coefficient-growth lemma**

For \(\kappa>0\), define
\[
f_\kappa(1)=1,\qquad
f_\kappa(n)=\kappa\sum_{\substack{d\mid n\\d<n}}f_\kappa(d).
\]
Equivalently, an ordered factorization of length \(\ell\) has weight \(\kappa^\ell\). Its Dirichlet series is
\[
\sum_{n\ge1}\frac{f_\kappa(n)}{n^s}
=
\frac1{1-\kappa(\zeta(s)-1)}.
\]
Let \(\alpha_\kappa>1\) solve
\[
\kappa(\zeta(\alpha_\kappa)-1)=1.
\]

**PROVED.** For every fixed \(\kappa>0\) and fixed \(s\ge0\),
\[
\boxed{
\sum_{n\le X}\frac{f_\kappa(n)}{n^s}
=X^{\max(\alpha_\kappa-s,0)+o(1)}.
}
\tag{9}
\]

**Proof.** Convergence of the Dirichlet series to the right of \(\alpha_\kappa\) gives the upper summatory exponent.

For the lower bound, restrict allowed factors to \(2,\ldots,B\), and choose \(\alpha_{\kappa,B}>0\) satisfying
\[
\kappa\sum_{m=2}^B m^{-\alpha_{\kappa,B}}=1.
\]
For sufficiently large \(B\), this root exists and increases to \(\alpha_\kappa\).

Give each factor \(m\) probability \(\kappa m^{-\alpha_{\kappa,B}}\). Stop a word when its product first exceeds \(X/B\). Every stopped product lies in \((X/B,X]\), and the total probability of stopped words is \(1\). Therefore their unnormalized total weight is at least
\[
(X/B)^{\alpha_{\kappa,B}}.
\]
These words are counted in \(\sum_{n\le X}f_\kappa(n)\). Letting fixed \(B\) increase proves the lower summatory exponent \(\alpha_\kappa\).

Partial summation gives the weighted upper bound. For \(s<\alpha_\kappa\), the lower bound follows from
\[
\sum_{n\le X}f_\kappa(n)n^{-s}\ge X^{-s}\sum_{n\le X}f_\kappa(n).
\]
For \(s\ge\alpha_\kappa\), the term \(n=1\) supplies the required lower exponent \(0\). ∎

In particular,
\[
\alpha_1=\rho,\qquad \alpha_{1/2}=\gamma.
\]

**6.2 Switching the recursion at \(\sqrt U\)**

Let \(U=L^2\) be an integer square. Define integer core counters \(c(q)\), \(1\le q\le U\), by
\[
c(1)=U,
\]
\[
c(q)=
\begin{cases}
\displaystyle\sum_{\substack{d\mid q\\d<q}}c(d),&2\le q\le L,\\[2mm]
\displaystyle\left\lfloor\frac12
\sum_{\substack{d\mid q\\d<q}}c(d)\right\rfloor,&L<q\le U.
\end{cases}
\tag{10}
\]
Place them at the values \(3q\):
\[
C(3q)=c(q).
\]

The first phase uses the \(\rho\)-kernel; the second uses the \(\gamma\)-kernel.

To calculate its moments, first omit rounding and replace the second-phase coefficient by a fixed \(0<\kappa\le1/2\). The normalized coefficients are
\[
g_\kappa=f_\kappa*b_{\kappa,L},
\]
where
\[
b_{\kappa,L}(1)=1,\qquad
b_{\kappa,L}(d)=(1-\kappa)f_1(d)\quad(2\le d\le L),
\]
and \(b_{\kappa,L}(d)=0\) for \(d>L\).

This identity follows directly by applying \(I-\kappa D\), where \(D\) is proper-divisor summation. Below \(L\), \(Df_1=f_1\) away from \(1\); above \(L\), the forcing vanishes.

Using (9) in
\[
\sum_{q\le U}\frac{g_\kappa(q)}{q^s}
=
\sum_{d\le L}\frac{b_{\kappa,L}(d)}{d^s}
\sum_{m\le U/d}\frac{f_\kappa(m)}{m^s}
\tag{11}
\]
gives, for \(s<\alpha_\kappa\),
\[
\sum_{q\le U}\frac{g_\kappa(q)}{q^s}
=
U^{\alpha_\kappa-s+o(1)}
L^{\rho-\alpha_\kappa+o(1)}.
\tag{12}
\]
For \(\alpha_\kappa<s<\rho\), the exponent is instead
\[
L^{\rho-s+o(1)}.
\tag{13}
\]

These estimates also handle integer rounding. The rounded core is bounded above by \(Ug_{1/2}\). For any fixed \(\kappa<1/2\), every proper-divisor core sum is at least \(U\); hence, eventually,
\[
\lfloor P/2\rfloor\ge\kappa P.
\]
Induction gives \(c(q)\ge Ug_\kappa(q)\). Taking \(\kappa\uparrow1/2\) proves matching exponents.

Consequently,
\[
\sum_{q\le U}c(q)=U^{1+\sigma_*+o(1)}
\tag{14}
\]
and the core has
\[
H_{\rm core}=U^{\sigma_*+o(1)}.
\tag{15}
\]

More generally its moment exponent, for fixed \(s\ge1\), is
\[
\boxed{
d_*(s)=
\begin{cases}
1+\sigma_*-s,&1\le s\le\gamma,\\
1+(\rho-s)/2,&\gamma\le s\le\rho,\\
1,&s\ge\rho.
\end{cases}}
\tag{16}
\]

**6.3 Padding that respects low-rank source budgets**

Constant padding at all large values would introduce too many low-rank sources. Instead, put the padding entirely on high-rank multiples.

Set
\[
k=\lfloor\delta\log U\rfloor+1,\qquad
D=12\cdot10^k=U^{1/120+o(1)},
\]
and let \(M\) be the least multiple of \(D\) not smaller than \(U^3\).

At every multiple of \(D\) through \(M\), place count \(4D\), except where a core counter already occurs. Eventually every core counter is at least \(U>4D\), so the core takes precedence.

At nonmultiples of \(3\), add the bounded background
\[
\mathbf1_{n\le U+2}+\mathbf1_{n\le V+4},
\qquad V=\sqrt U,
\]
and set
\[
C(1)=3,\qquad C(2)=2,\qquad C(4)=V.
\]
All remaining counters are zero.

Every padding value belongs to \(\mathcal R_U\cap12\mathbb N\). Moreover,
\[
\Omega(D)\asymp\log U,
\]
so no padding value has rank \(O(\log\log U)\) at sufficiently large \(U\).

The resulting array satisfies
\[
N:=\sum_nC(n)\sim4U^3,\qquad M\sim U^3,
\tag{17}
\]
because the core total in (14) is \(o(U^3)\). Padding and bounded background contribute only \(O(\log U)\) to \(H\), apart from the emitter contribution \(O(\sqrt U)\). Therefore (15)–(16) remain valid for the full array.

**6.4 Simultaneous pointwise extraction allocations**

The density vector, in the order \(E_0,E_4,E_3,E_{12}\), is
\[
\boldsymbol d=\left(\frac12,\frac16,\frac14,\frac1{12}\right).
\]

Assign the following extraction vectors at core sources:

| Source | Extraction vector divided by its counter |
|---|---|
| Seed \(3\), and emitter \(4\) | \((1/2,1/6,1/4,1/12)\) |
| \(3q\), \(2\le q\le L\) | \((0,1/3,1/2,1/6)\) |
| \(3q\), \(L<q\le U\) | \((0,0,3/4,1/4)\) |

Set every extraction allocation to zero at padding and bounded-background sources.

For a core source of count \(C\), these allocations sum to \(C\). In the first phase, \(P\ge C\); in the second, \(P\ge2C\). Inspection of the table therefore gives
\[
r_j\le d_j(P+C)
\]
for every class. For any union \(B\),
\[
r_B=C-r_{B^c}
\ge C-(1-d_B)(P+C)
=d_BC-(1-d_B)P.
\]
Thus all union inequalities (1) hold at core sources.

At a padding source, \(P\ge U\), while
\[
C=4D=o\!\left(\frac{U}{(\log U)^2}\right).
\]
Hence \(C\le\varepsilon P\) eventually, and every inequality (1) holds with \(r_B=0\). Bounded background counters require only an absolute endpoint allowance of \(3\).

The joint capacities hold with the explicit cutoffs
\[
Q_0=4,\qquad Q_V=3L,\qquad Q_U=3U.
\]
Indeed,
\[
R_0=\frac12(U+V)\le A(4),
\]
\[
R_V=
\frac23(U+V)+\frac13\sum_{q=2}^L c(q)
\le A(3L),
\]
and
\[
R_{\rm all}=\sum_{q\le U}c(q)+V\le A(3U).
\tag{18}
\]

Fractional allocations can be rounded to integers with bounded changes per source; the permitted \(O(1)\) endpoint terms absorb these changes.

The construction also respects the corresponding aggregate low-rank **source** budgets. Non-\(S\) sources have total count \(O(U)\); \(3\)-free sources have total count \(O(U)\); and every low-rank source lies below \(3U\), since all padding sources have rank \(\asymp\log U\).

**6.5 Other retained inequalities**

The full array satisfies
\[
C(n)\le U+P(n).
\tag{19}
\]
For nonseed core entries this follows from (10); padding has \(C=4D<U\); all other cases are immediate.

Counters outside \(S\), apart from the frozen initial values, are at most \(2\). Thus the construction satisfies the unrestricted crossing estimates, their six-class consequences, and bounded non-\(S\) lifetimes.

It also satisfies, eventually,
\[
N\ge2U^3,\qquad M\le N/2,\qquad
N\le H^2U^{o(1)},\qquad M\le T H^2,
\tag{20}
\]
and
\[
nC(n)\le MH.
\tag{21}
\]
For (20), use \(N\asymp U^3\), \(M\asymp U^3\), and \(2\sigma_*>3\). For (21), core values are at most \(3U\), their counts are at most the core total \(U^{1+\sigma_*+o(1)}\), and padding counts are only \(U^{1/120+o(1)}\).

The strict inequality \(2\sigma_*>3\) does not require trusting decimal roots. The elementary lower bounds \(\rho>8/5\), \(\gamma>7/5\) suffice; the accompanying program verifies rational-power certificates for both.

At \(s=1.45\),
\[
D_s=U^{1.139323619499091\ldots+o(1)}.
\]
Since (19) permits the refereed complement estimate
\[
D_s(\mathcal R_U^c)\le U^{1.025+o(1)},
\]
the same leading moment is carried by \(\mathcal R_U\cap12\mathbb N\).

**6.6 Exact scope of the optimality theorem**

Equations (8) and (15) prove:

> **PROVED.** Among arrays satisfying the crossing inequalities, all simultaneous four-class density inequalities (1), the three joint capacities (2), and the scalar bounds listed above, the optimal universal transfer exponent is exactly \(\sigma_*\).

This does **not** establish optimality after all recurrence constraints are imposed.

There is a concrete missing condition. Every visited value, apart from the initial values, must have an actual supplier. In particular,
\[
\boxed{M\le\max_yF_N(y)+O(1)}
\tag{22}
\]
is necessary.

Our array fails (22). Its total core count is \(U^{1+\sigma_*+o(1)}\). Any divisor sum receives at most that much from the core, and at most
\[
(4D+2)\tau(y)+O(V)
=U^{1/120+o(1)}+O(\sqrt U)
\]
from the rest. Consequently
\[
\max_yF(y)\le U^{1+\sigma_*+o(1)}
=U^{2.573246587\ldots+o(1)}
=o(M).
\tag{23}
\]

This is the exact failing line of the relaxation: its largest padding values cannot be produced by any supplier.

Thus the construction repairs ANS-039’s failure of source-by-source extraction, but it does not supply a chronology. A successful improvement may exploit (22), stronger supplier conditions, or their interaction with extraction. That interaction remains unresolved here.

**7. What iteration and localization do—and do not—give**

For the relaxation just defined, an incoming bound
\[
H\le U^{\sigma+o(1)},\qquad M\le U^{2\sigma+o(1)},
\qquad \sigma\in[\sigma_*,\rho],
\]
produces the sharp update
\[
\boxed{\mathcal B(\sigma)=\sigma_*.}
\tag{24}
\]
The upper bound follows from §5. Sharpness follows because the construction has \(H=U^{\sigma_*+o(1)}\) and \(M=U^{3+o(1)}\), so it satisfies every incoming maximum bound in this range.

Hence
\[
\rho\longmapsto\sigma_*\longmapsto\sigma_*.
\]
This is a bootstrap map for the specified inequalities, not a complete bootstrap map for the recurrence.

For the localization proposal, let \(\mathcal T\) be any set and define
\[
F_{\mathcal T}(x)=\sum_{\substack{d\mid x\\d\in\mathcal T}}C(d),
\qquad
H_{\mathcal T}=\sum_{d\in\mathcal T}\frac{C(d)}d.
\]
The exact identity is
\[
\boxed{
\sum_{x\le M}\frac{F_{\mathcal T}(x)}x
=
\sum_{\substack{d\le M\\d\in\mathcal T}}
\frac{C(d)}d\,\mathfrak h_{\lfloor M/d\rfloor}.
}
\tag{25}
\]
Large \(d\) shortens a harmonic factor; it does not automatically introduce a power saving.

A sharp elementary obstruction is obtained by taking
\[
C(d)=c=dB,\qquad C(n)=0\quad(n\ne d),\qquad M=c.
\]
Then
\[
H=B,\qquad F(x)=c\,\mathbf1_{d\mid x}.
\]
The pair-capacity set at ratio \(u=1\),
\[
\{(x,y):x\le M,\ y<F(x),\ F(y)>x\},
\]
contains exactly
\[
(B-1)^2=(1-o(1))H^2
\tag{26}
\]
pairs. The integer \(d\) may have arbitrarily large rank and may be divisible by \(12\), with arbitrarily many factors at least \(5\).

This is an obstruction to obtaining a power saving from thin support or rank alone. It is not a sequence trajectory or a counterexample to a bound using additional crossing and chronological information.

There is also a localization issue in the lower-bound proof: the logarithms in ANS-023A, lines 135–146, telescope over **all** source positions. Restricting those positions to a heavy set destroys that telescoping argument. Moreover, concentration of \(D_{1.45}\) does not by itself establish concentration of \(H\). Both steps require separate justification before replacing the global harmonic inequality by a localized one.

**8. The narrowed triple range still permits a delayed local profile**

This is a limited check of the upper-side suggestion, not a re-enumeration of all 19 profiles.

Write
\[
x=u^{3+a},\qquad 0\le a\le2\sigma_*-3+o(1).
\]
For ordered primes \(p\le q\le r\), the precise elementary bounds are
\[
p\le u^{1+a/3},\qquad
pq\le u^{2+2a/3},\qquad
qr\le u^{2+a}.
\tag{27}
\]
Thus the exponent \(2.1\) applies to the smallest pair throughout the stated window; it does not apply uniformly to all three pairs.

The all-closed local history from ANS-037 survives throughout this exponent range. For any fixed
\[
0\le a\le2\sigma_*-3,
\]
put \(b=1+a/3\) and take prime scales
\[
p\sim11u^b,\qquad q\sim12u^b,\qquad r\sim13u^b.
\]
Using the stronger clock model \(V\sim\sqrt U\), the quadratic order is
\[
121<132<143<144<156<169,
\]
corresponding to
\[
B(p)<A(pq)<A(pr)<B(q)<A(qr)<B(r).
\]

The word
\[
\boxed{3_E,\ 9_E,\ 12_E,\ 15_A,\ 18_E,\ 20_B}
\tag{28}
\]
has proper-divisor states
\[
0,\ 5,\ 7,\ 9,\ 11,\ 12,
\]
and every output equals \(2+j+D_j\). Its two early repeat arrivals can occur at clocks \(\asymp u^{2b}\). Its only \(4\mathbb N\setminus3\mathbb N\) output is \(20\), at \(B(x)\).

This proves that the narrowed exponent interval, together with these local ordering constraints, does not force an individual target to have either \(a=0\) or \(a\ge a_0>0\). It does not settle how frequently this profile can occur with actual suppliers.

**9. Line-specific assessment**

| Passage | Verdict | Reason |
|---|---|---|
| ANS-039, lines 88–117: low-rank \(3\)-free successor bound | **CORRECT** | The divisor-closed recursion gives the stated uniform \(V N^{o(1)}\) bound |
| ANS-039, lines 158–199: pointwise extraction and its \(\gamma\)-threshold | **CORRECT** | Re-derived in (1)–(5) |
| ANS-039, lines 219–245: improved transfer | **CORRECT** | Re-derived in (6)–(8), with fixed parameters taken to their limits afterward |
| the request: optimize the four-way split | **Resolved for the explicit relaxation** | The exact optimum is \(\sigma_*\); the \(12\mathbb N\) diagonal and the two extraction scales bind |
| the request: localized pair capacity | **GAP as a proposed power saving** | Restricted telescoping is unavailable; (26) shows thinness alone is insufficient |
| the request: tightened prime and pair scales | **CORRECT with qualification** | Use (27); the \(u^{2.1}\) bound concerns the smallest pair |
| the request: heavy-divisor rank lower bound | **CORRECT from the stated heavy-counter input** | \(C(d)\le u^{1+o(1)}(1+\kappa)^{\Omega(d)}\Omega(d)!\) and \(C(d)\ge u^{3-o(1)}\) imply \(\Omega(d)\ge(2-o(1))\log u/\log\log u\) |
| the request: bootstrap from the smaller maximum | **No further improvement proved** | The density/capacity bootstrap stops at (24); reachability and supplier chronology are not captured by that map |

**10. Numerical verification and execution record**

The independent program `audit.py` and its output `audit_results.json`.

The final run completed successfully and checked:

- \(20{,}001\) sequence terms generated from lagged eligible-history counts;
- \(1{,}998\) comparisons with literal history counting, through term \(2{,}000\);
- \(19{,}999\) inclusive-recurrence, strict source-output monotonicity, and occupancy checks;
- \(96{,}705\) exact finite crossing checks for unions of the four classes, using rank cutoffs \(2,3,5\), at horizons \(1{,}000,5{,}000,20{,}000\);
- \(54\) six-class divisor-matrix inequalities;
- three localized divisor-sum identities;
- \(967{,}680\) pointwise subset inequalities for finite hybrid arrays at \(U=1024,4096,16384\), together with their joint extraction capacities;
- nine direct enumerations of the pair-capacity example (26);
- rational-power certificates used to prove \(\rho>8/5\) and \(\gamma>7/5\).

Selected unconditional prefix measurements:

| \(N\) | \(U\) | \(V\) | \(M\) | \(H\) |
|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 247 | 68.135932 |
| 5,000 | 97 | 78 | 846 | 200.064290 |
| 20,000 | 233 | 187 | 2,703 | 495.004677 |

These computations do not simulate or test the asymptotic hypothesis \(W_2\).

One intermediate array test failed because its bounded endpoint allowance was \(2\), while the frozen value \(1\) has count \(3\). The diagnostic identified precisely that case. The allowance was corrected to \(3\), as used in the proof, and the full final run passed.

The roots were calculated at 55-digit working precision. Their decimal expansions are numerical; the asymptotic optimality theorem follows from the exact root equations and proofs above.

Prior-work searches were performed on **2026-12-06**, with execution records read using the prescribed JST date command at **12:00:34 JST** and **12:06:19 JST**. Searches covered `A384336` on OEIS, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull-request URLs. The latter three searches returned no results. The [OEIS entry](https://oeis.org/A384336) gives the defining recurrence and records infinite recurrence of values other than \(1,2\) as conjectural. These searches are limited; no global novelty claim is made.


The target statement—infinitely many occurrences of \(5\)—remains unproved. The precise remaining task is to combine actual supplier reachability, which fails in (23), with the pointwise extraction system strongly enough to beat \(\sigma_*\).