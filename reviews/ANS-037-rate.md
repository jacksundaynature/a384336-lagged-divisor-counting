> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2–§4 and §6 were checked by Claude (`ANS-038-claude-referee-of-ANS-037.md`): correct. **§5, §7 beyond the items checked, and §8 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# Executive summary

**UNRESOLVED: I do not obtain a contradiction to \(W_2\), and the exponent window remains \(1/(2\rho)\le\theta\le1/3\).**

- **PROVED under \(W_2\):** the entire family \(2^a3^b\), without a rank restriction, satisfies
  \[
  \sum_{a,b\ge0}\frac{C_N(2^a3^b)}{(2^a3^b)^{1.45}}\le U^{1+o(1)}.
  \]
- **PROVED, stronger:** write
  \[
  k(n)=\sum_{p\ge5}v_p(n).
  \]
  For every \(K=o(\log U)\), both the \(k(n)\le K\) part and the \(v_2(n)\le K\) part of this weighted moment are \(U^{1+o(1)}\).
- **PROVED:** with
  \[
  \delta=\frac1{40\log1000},\qquad
  \mathcal R_U=\{n:v_2(n)>\delta\log U,\ k(n)>\delta\log U\},
  \]
  the remaining weighted mass must satisfy
  \[
  \sum_{n\in\mathcal R_U}\frac{C_N(n)}{n^{1.45}}
  \ge U^{1.05-o(1)}.
  \]
  Eventually \(\mathcal R_U\subset4\mathbb N\subset S\).
- **PROVED:** fixed rows \(3^b2^a\) have a uniform crossing envelope with exponential base arbitrarily close to \(2\), multiplied by a polynomial in \(a\). A factor \(L(U)\) per rank is unnecessary for these rows.
- **PROVED:** sufficiently late cubic suppliers cannot be odd prime powers. Their designated heavy proper divisors cannot be odd prime powers either.
- **PROVED about a relaxation:** a two-scale counter array supported principally on multiples of \(2^a3^b5^c\) satisfies the crossing, scalar capacity, and retained extraction inequalities, while violating the desired global \(1.45\)-moment bound. Thus the small-family result does not complete the argument.
- **PROVED about the local target automaton:** the word
  \[
  3_E,9_E,12_E,15_A,18_E,20_B
  \]
  permits both required pre-\(A(x)\) repeat arrivals to wait until clock \(U\asymp u^2\), and spends no V-budgeted output before \(B(x)\).
- **GAP in the request:** these future repeat arrivals cannot be counted as \(3H(1-o(1))\) cubic events completed by tick \(H\). Their counters are cubic in the original clock, not necessarily in the clock at the repeat arrival.
- **NUMERICAL:** independently generated \(1{,}000{,}001\) terms; checked the original definition through term \(2{,}000\), and all \(999{,}999\) subsequent-transition, monotonicity, and occupancy checks through source position \(10^6\).
- **Exact remaining gap:** an upper bound
  \[
  \sum_{n\in\mathcal R_U}\frac{C_N(n)}{n^{1.45}}
  \le U^{1.025+o(1)}
  \]
  would finish. No such bound, or an adequate chronological substitute, is proved here.

## 1. Chosen line

1. I chose the high-rank small-family route because its divisor recursion admits an exact generating function and an unrestricted weighted summation.
2. This removes all \(2^a3^b\) rows and substantially enlarges the controlled set, but a \(2,3,5\)-supported relaxation prevents extending the conclusion from the retained inequalities alone.
3. I then switched to the repeat-arrival deadlines and found an explicit delayed history that defeats the proposed early-budget inference.

All asymptotic sequence assertions below assume \(W_2\). Statements about counter arrays or local automata are identified separately.

## 2. Definitions and retained inputs

Write
\[
C_N(n)=\#\{t\le N:a(t)=n\},\qquad
F_N(n)=\sum_{d\mid n}C_N(d),
\]
\[
U=C_N(3),\quad V=C_N(4),\quad
\mathcal H=\sum_n\frac{C_N(n)}n,\quad
D_s=\sum_n\frac{C_N(n)}{n^s},
\]
and
\[
M=\max_{t\le N+1}a(t),\qquad
T=\max_{2\le t\le N}\tau(a(t)).
\]

The exact recurrence is
\[
a(t+1)=F_t(a(t))-1.
\]
After the initial segment, \(C_t(1)=3\) and \(C_t(2)=2\). Let
\[
S=3\mathbb N_{>0}\cup4\mathbb N_{>0},\qquad \zeta(\rho)=2.
\]

The relevant inherited inputs are:

| Input | Location |
|---|---|
| Uniform crossing inequality, with any fixed coefficient sufficiently close to \(1\) | ANS-019A, lines 399–419; ANS-023B, lines 97–115 |
| Weighted extraction and \(Q\le U^{1+o(1)}\) | ANS-023B, lines 177–246 |
| \(N-3\le e\mathfrak h_M\mathcal H^2\) | ANS-023A, lines 91–172 |
| \(nC_N(n)\le M\mathcal H\) | ANS-023B, lines 610–621 |
| \(2a(t+1)\le t+\tau(a(t))^2\) | ANS-025A, lines 284–320 |
| \(\mathcal H\le U^{\rho+o(1)}\), \(N,M\le U^{2\rho+o(1)}\) | ANS-023B, equation (9), together with the preceding capacity bounds |
| Almost every tick has a fresh rank-three terminal target; the cubic bound | ANS-033A, lines 89–184 |
| A cubic supplier has a proper divisor with count \(u^{3-o(1)}\) | ANS-033A, lines 413–440 |
| \(V\sim\sqrt U\) | ANS-010, lines 84–199 |
| Triple divisor-state profiles and bounded target languages | ANS-035A, lines 62–171 and 250–311 |

In particular,
\[
N\ge(2-o(1))U^3,\qquad
\mathcal H\ge U^{3/2-o(1)}.                       \tag{1}
\]

For every fixed admissible \(\kappa>1\), the crossing inequality is
\[
C_N(n)\le B_N+\kappa\sum_{\substack{d\mid n\\d<n}}C_N(d),
\qquad B_N\le U^{1+o(1)},                         \tag{2}
\]
uniformly in \(n\). The forcing term can be enlarged to cover the initial values.

The extraction result also has the following useful consequence, valid for every fixed \(s>1\):
\[
\boxed{\mathcal H\ll (D_s+1)U^{s-1+o(1)}.}        \tag{3}
\]

Indeed, its counts \(r(n)\le C_N(n)\) satisfy
\[
\mathcal H\le\frac43\sum_n\frac{r(n)}n+O(1),\qquad
R:=\sum_n r(n)\le A_{N+2}(Q),\qquad Q\le U^{1+o(1)}.
\]
Since \(D_s(N+2)\le D_s(N)+2\),
\[
R\le Q^s(D_s+2).
\]
Hölder gives
\[
\sum_n\frac{r(n)}n
\le D_s^{1/s}R^{1-1/s}
\le (D_s+2)Q^{s-1},
\]
proving (3).

## 3. Unrestricted weighted bounds for the small families

### 3.1 A completely multiplicative weighting lemma

**PROVED.** Suppose a finite nonnegative counter array satisfies (2), with forcing \(B\). Let \(w\) be nonnegative and completely multiplicative, and suppose
\[
Z_w(s):=\sum_{n\ge1}\frac{w(n)}{n^s}<\infty,
\qquad \kappa\bigl(Z_w(s)-1\bigr)<1.
\]
Then
\[
\boxed{
\sum_n\frac{C(n)w(n)}{n^s}
\le
\frac{BZ_w(s)}{1-\kappa(Z_w(s)-1)}.
}                                                       \tag{4}
\]

**Proof.** Multiply the crossing inequality by \(w(n)n^{-s}\) and sum. Complete multiplicativity gives
\[
\begin{aligned}
\sum_n\frac{w(n)}{n^s}
 \sum_{\substack{d\mid n\\d<n}}C(d)
&=\sum_d\frac{C(d)w(d)}{d^s}
  \sum_{\substack{m\ge2\\dm\text{ in the summed range}}}
       \frac{w(m)}{m^s}\\
&\le (Z_w(s)-1)\sum_d\frac{C(d)w(d)}{d^s}.
\end{aligned}
\]
Moving this term to the left proves (4). ∎

This is an unconditional lemma about arrays. Only the estimate \(B_N\le U^{1+o(1)}\) invokes \(W_2\).

### 3.2 All ranks in the \(2,3\)-smooth family

Set
\[
s=\frac{29}{20}=1.45.
\]
The restricted Euler product is
\[
Z_{23}(s)=\frac1{(1-2^{-s})(1-3^{-s})}.
\]

The exact inequalities
\[
2^{-29/20}<\frac{367}{1000},\qquad
3^{-29/20}<\frac{204}{1000}
\]
give
\[
Z_{23}(s)<\frac{10^6}{503868}<2.
\]
For example, the first inequality is equivalent to the integer inequality
\[
2^{29}367^{20}>1000^{20}.
\]

Taking \(w\) to be the indicator of the \(2,3\)-smooth integers and choosing \(\kappa>1\) sufficiently close to \(1\), (4) proves
\[
\boxed{
\sum_{a,b\ge0}\frac{C_N(2^a3^b)}{(2^a3^b)^{1.45}}
\le U^{1+o(1)}.
}                                                       \tag{5}
\]

There is no restriction on \(a+b\).

The critical number for this Euler product,
\[
(1-2^{-\sigma_{23}})(1-3^{-\sigma_{23}})=\frac12,
\]
already appears in ANS-025A, lines 598–634. Its numerical value is
\[
\sigma_{23}=1.4352790836694176\ldots.
\]
The deduction here is the unrestricted counter-moment bound and its extensions below, not a claim that this critical number is new.

### 3.3 Allowing a growing number of other prime factors

Define
\[
k(n)=\sum_{p\ge5}v_p(n),\qquad z=\frac1{1000},
\qquad \kappa=\frac{1001}{1000}.
\]
Use the completely multiplicative weight
\[
w(n)=z^{k(n)}.
\]
Its Euler product is
\[
Z_w(s)=Z_{23}(s)\prod_{p\ge5}(1-zp^{-s})^{-1}.
\]

For \(0\le a\le z\),
\[
-\log(1-a)\le\frac a{1-z}.
\]
Consequently,
\[
\log\prod_{p\ge5}(1-zp^{-s})^{-1}
\le\frac{z}{1-z}\sum_{p\ge5}p^{-s}
<\frac1{999}\int_4^\infty t^{-29/20}\,dt
<\frac{20}{8991}.
\]
Using \(e^x\le(1-x)^{-1}\) for \(0\le x<1\),
\[
Z_w(s)
<
\frac{10^6}{503868}\frac{8991}{8971}
=\frac{749250000}{376683319}.
\]
In particular,
\[
\kappa(Z_w(s)-1)
<
\frac{372939247681}{376683319000}<1.
\]
These are rational inequalities, not reliance on a floating-point sign.

Equation (4) therefore proves
\[
\boxed{
\sum_n\frac{C_N(n)z^{k(n)}}{n^{1.45}}
\le U^{1+o(1)}.
}                                                       \tag{6}
\]

For every nonnegative integer cutoff \(K\),
\[
\boxed{
\sum_{k(n)\le K}\frac{C_N(n)}{n^{1.45}}
\le U^{1+o(1)}1000^K.
}                                                       \tag{7}
\]

The \(o(1)\) in this estimate comes from \(B_N\), independently of \(K\). Thus:

- if \(K=o(\log U)\), the right side is \(U^{1+o(1)}\);
- if \(K\le c\log U\), it is \(U^{1+c\log1000+o(1)}\).

This controls arbitrary cofactors with few prime factors counted with multiplicity, not merely a fixed list of cofactors.

### 3.4 A second weighting controls small \(2\)-adic valuation

Use instead
\[
w_2(n)=z^{v_2(n)}.
\]
Then
\[
Z_{w_2}(s)=
\frac{\zeta(s)(1-2^{-s})}{1-z2^{-s}}.
\]

Here a coarse explicit bound suffices. Since
\[
2^{-s}>\frac{366}{1000},\qquad
3^{-9/20}<\frac23,
\]
we have
\[
\zeta(s)
\le1+2^{-s}+3^{-s}+\int_3^\infty t^{-s}\,dt
<
1+\frac{367}{1000}+\frac{204}{1000}+\frac{40}{27}.
\]
Therefore
\[
Z_{w_2}(s)
<
\left(1+\frac{367}{1000}+\frac{204}{1000}+\frac{40}{27}\right)
\frac{634}{1000}\frac{1000}{999}
=
\frac{26126189}{13486500}.
\]
This also satisfies \(\kappa(Z_{w_2}(s)-1)<1\). Hence
\[
\boxed{
\sum_{v_2(n)\le K}\frac{C_N(n)}{n^{1.45}}
\le U^{1+o(1)}1000^K.
}                                                       \tag{8}
\]

In particular, the entire odd part of the \(1.45\)-moment is \(U^{1+o(1)}\).

### 3.5 The remaining mass requires two large multiplicities

Let
\[
\delta=\frac1{40\log1000},\qquad
\mathcal R_U=
\{n:v_2(n)>\delta\log U,\ k(n)>\delta\log U\}.
\]
Equations (7)–(8), with \(K=\lfloor\delta\log U\rfloor\), show that
\[
\boxed{
\sum_{n\notin\mathcal R_U}\frac{C_N(n)}{n^{1.45}}
\le U^{41/40+o(1)}.
}                                                       \tag{9}
\]

On the other hand, (1) and (3) give
\[
D_{1.45}\ge
\mathcal H\,U^{-9/20-o(1)}
\ge U^{21/20-o(1)}.
\]
Subtracting (9),
\[
\boxed{
\sum_{n\in\mathcal R_U}\frac{C_N(n)}{n^{1.45}}
\ge U^{21/20-o(1)}.
}                                                       \tag{10}
\]

Precisely: for every \(\varepsilon>0\), the last sum is at least \(U^{21/20-\varepsilon}\) at every sufficiently large horizon under \(W_2\).

Eventually \(v_2(n)>\delta\log U\) implies \(4\mid n\), so \(\mathcal R_U\subset S\). Also
\[
\Omega(n)>2\delta\log U,
\]
which exceeds every fixed multiple of \(\log U/\log\log U\) eventually.

Thus the unresolved set is substantially narrower than an unrestricted high-\(\Omega\) tail.

### 3.6 A sufficient missing estimate, with its complete implication

The following remains **UNPROVED**:
\[
\sum_{n\in\mathcal R_U}\frac{C_N(n)}{n^{1.45}}
\le U^{41/40+o(1)}.                                    \tag{11}
\]

If (11) held, (9) would give
\[
D_{1.45}\le U^{41/40+o(1)}.
\]
Then (3) would give
\[
\mathcal H
\le U^{41/40+9/20+o(1)}
=U^{59/40+o(1)}.
\]
This contradicts \(\mathcal H\ge U^{3/2-o(1)}\).

Equivalently,
\[
N\le \mathcal H^2U^{o(1)}
\le U^{59/20+o(1)}
=U^{2.95+o(1)},
\]
contradicting \(N\ge(2-o(1))U^3\).

## 4. Exact row envelopes and an exclusion for cubic suppliers

### 4.1 Fixed rows \(3^b2^a\)

**PROVED.** Put \(q=1+\kappa\). Define the crossing envelope on the \(2,3\)-smooth integers by
\[
w_{0,0}=1,\qquad
w_{a,b}=1+\kappa
\sum_{\substack{0\le i\le a,\ 0\le j\le b\\(i,j)\ne(a,b)}}w_{i,j}.
\]
Then
\[
C_N(2^a3^b)\le B_Nw_{a,b}.
\]

Its exact generating function is
\[
\boxed{
\sum_{a,b\ge0}w_{a,b}X^aY^b
=\frac1{1-qX-qY+qXY}.
}                                                       \tag{12}
\]

Indeed, summing the rectangular divisor recursion gives
\[
W=\frac1{(1-X)(1-Y)}
+\kappa\left(\frac1{(1-X)(1-Y)}-1\right)W,
\]
which rearranges to (12).

For fixed \(b\),
\[
\sum_{a\ge0}w_{a,b}X^a
=\frac{q^b(1-X)^b}{(1-qX)^{b+1}}.
\]
Moreover,
\[
\frac{1-X}{1-qX}
=1+\kappa\sum_{a\ge1}q^{a-1}X^a
\]
is coefficientwise bounded by \((1-qX)^{-1}\). Therefore
\[
\boxed{
w_{a,b}\le q^{a+b}\binom{a+b}{b}.
}                                                       \tag{13}
\]

For example,
\[
w_{a,1}=q^a(q+\kappa a),
\]
so
\[
C_N(3\cdot2^a)\le B_Nq^a(q+\kappa a).
\]

For every fixed \(b\) and every \(\varepsilon>0\), choosing \(\kappa\) sufficiently close to \(1\) gives
\[
C_N(3^b2^a)
\le U^{1+o(1)}\,O_{b,\varepsilon}\bigl((a+1)^b(2+\varepsilon)^a\bigr).
\]

This answers the row-growth question at the level of a uniform upper envelope. It does **not** assert a bound of \(2+\varepsilon\) on the ratio of two adjacent actual counters.

### 4.2 Odd prime powers cannot supply cubic terminal targets

**PROVED under \(W_2\).** At every sufficiently late cubic terminal event:

1. a designated heavy proper divisor cannot be an odd prime power;
2. consequently, the supplier itself cannot be an odd prime power.

**Proof.** The one-dimensional crossing envelope gives, uniformly over primes \(p\) and integers \(j\ge0\),
\[
C_t(p^j)\le B_tq^j,\qquad q=2.001,\qquad B_t=u^{1+o(1)}. \tag{14}
\]

Suppose a designated heavy divisor is \(d=p^j\), \(p\ge3\). Its count satisfies
\[
C_t(d)\ge u^{3-o(1)}.
\]
Equation (14) implies
\[
q^j\ge u^{2-o(1)},\qquad
d\ge u^{\,2\log3/\log q-o(1)}.
\]
Since \(q^3<9\),
\[
\frac{2\log3}{\log q}>3.
\]
Thus
\[
dC_t(d)\ge u^{6+\eta-o(1)}
\]
for some fixed \(\eta>0\).

But the pointwise capacity gives
\[
dC_t(d)\le M_t\mathcal H_t
\le u^{3\rho+o(1)},
\]
and \(\rho<2\). This is a contradiction.

If the supplier were an odd prime power, every nontrivial proper divisor would also be an odd prime power, contradicting the existence of its designated heavy divisor. ∎

This also limits the reuse of the pure-\(3\)-power construction in ANS-033A, lines 483–541. Its \(5^j\) growth was a witness for the narrower inequalities specified there. It does not satisfy the full, uniform crossing envelope at growing rank.

## 5. Why this still does not close the moment bound

The exact failed inference is:

> Once every \(2^a3^b\) row has bounded exponential growth, the unrestricted high-rank moment should also be \(U^{1+o(1)}\).

**GAP.** Introducing further prime directions changes the convergence threshold. Already the fixed prime set \(\{2,3,5\}\) has a threshold above \(3/2\).

The following construction makes that obstruction compatible with more than the crossing inequality alone.

### 5.1 An ordered-factorization family

Let \(\mathcal P=\{2,3,5\}\), and define
\[
f(1)=1,\qquad
f(n)=\sum_{\substack{d\mid n\\d<n}}f(d)
\]
for \(\mathcal P\)-smooth \(n\).

Let \(\sigma\) solve
\[
\prod_{p\in\mathcal P}(1-p^{-\sigma})=\frac12.
\]
Then
\[
\frac32<\sigma<\rho<2.                                  \tag{15}
\]
The first inequality follows by evaluating the finite Euler product at \(3/2\); the second follows because the full zeta Euler product is strictly larger than the restricted product.

**Numerical value:**
\[
\sigma=1.5660312528201197\ldots.
\]

The ordered-factorization expansion gives
\[
\sum_{n\in\langle2,3,5\rangle}\frac{f(n)}{n^s}
=
\sum_{\ell\ge0}
\left(\prod_{p\in\mathcal P}(1-p^{-s})^{-1}-1\right)^\ell.
\]
Its convergence threshold is \(\sigma\). Consequently there is a sequence \(m\to\infty\) of \(\mathcal P\)-smooth integers such that
\[
f(m)=m^{\sigma+o(1)}.                                   \tag{16}
\]

For completeness, an eventual bound \(f(m)\le m^{\sigma-\varepsilon}\) would make the series converge at \(\sigma-\varepsilon/2\), since the prime support is finite. That contradicts its convergence threshold.

For fixed \(j\), concatenating \(j\) ordered factorizations of \(m\) gives
\[
f(m^j)\ge
\frac{f(m)^j}{(j\Omega(m))^{j-1}}.
\]
The denominator bounds the possible choices of concatenation boundaries. Together with the general upper bound from the convergent series, this proves
\[
f(m^j)=m^{j\sigma+o(1)}\qquad(j=2,3).                   \tag{17}
\]

### 5.2 Two counter scales

**PROVED about a counter-array relaxation.**

Along the sequence in (16), put
\[
U=m^2,\qquad
b=\left\lfloor\frac{U^3}{f(m^3)}\right\rfloor.
\]
Then
\[
b=U^{3-\frac32\sigma+o(1)},\qquad 1\ll b\ll U.
\]

Construct a finite array by taking pointwise maxima of:

- a first family
  \[
  C(3d)\ge U f(d)\qquad(d\mid m^2);
  \]
- a second family
  \[
  C(3d)\ge b f(d)\qquad(d\mid m^3);
  \]
- the frozen/emitter values
  \[
  C(1)=3,\quad C(2)=2,\quad C(3)=U,\quad C(4)=\lfloor\sqrt U\rfloor;
  \]
- count \(12\) at every multiple of \(3\) through \(M=6U^3\);
- count at least one through \(U+2\), and at least two through \(\lfloor\sqrt U\rfloor+4\), with the specified frozen/emitter values retained.

All other counts are zero.

Each nonseed entry in either factorization family is bounded by the sum of its proper-divisor entries. Every remaining background entry is at most \(U\). Taking maxima therefore preserves
\[
\boxed{C(n)\le U+\sum_{\substack{d\mid n\\d<n}}C(d).}      \tag{18}
\]
Thus this array satisfies the crossing inequality even with coefficient \(1\).

Let \(N=\sum_n C(n)\). The second family has total mass asymptotic to \(2U^3\), because
\[
\sum_{d\mid m^3}f(d)=2f(m^3).
\]
The padding contributes order \(U^3\), while the first family contributes \(U^{1+\sigma+o(1)}=o(U^3)\). Hence
\[
\boxed{N=\Theta(U^3),\qquad M=6U^3.}                    \tag{19}
\]

The padding ensures \(M\le N/2\) for sufficiently large \(U\).

The first family's harmonic mass is
\[
U^{\sigma+o(1)}.
\]
Its lower bound comes from \(3m^2\); its upper bound follows from \(f(d)\ll_\varepsilon d^{\sigma+\varepsilon}\) and the subpower number of divisors of \(m^2\).

The second family's harmonic mass is at most
\[
b(m^3)^{\sigma-1+o(1)}=U^{3/2+o(1)}.
\]
Therefore
\[
\boxed{\mathcal H=U^{\sigma+o(1)}.}                     \tag{20}
\]

Because \(3/2<\sigma<\rho\), the array satisfies the retained scalar exponent conditions, including
\[
U^3\ll N,\quad U^3\ll M,\quad
N,M\le U^{2\rho+o(1)},\quad
N,M\le\mathcal H^2U^{o(1)}.
\]

It also has a counter
\[
C(3m^3)=(1-o(1))U^3
\]
at value \(3m^3=3U^{3/2}\). Thus a cubic-size stock remains available.

The pointwise capacity \(nC(n)\le M\mathcal H\) holds eventually as well: the second family has \(nC(n)\le U^{9/2+o(1)}\), whereas
\[
M\mathcal H=U^{3+\sigma+o(1)}
\]
and \(\sigma>3/2\). The first family and background entries satisfy a still smaller bound.

### 5.3 The retained extraction inequalities also survive

Define algebraic extraction counts
\[
r(n)=
\begin{cases}
C(n),&n\le3U,\\
0,&n>3U.
\end{cases}
\]
Then, with \(Q=3U\),
\[
\sum_n r(n)=A_N(Q)
\]
exactly.

All first-family entries lie below \(Q\). The harmonic mass above \(Q\) is at most \(U^{3/2+o(1)}\), whereas the total is \(U^{\sigma+o(1)}\). Therefore
\[
\frac{\sum_n r(n)/n}{\mathcal H}\longrightarrow1.
\]
In particular,
\[
\mathcal H\le\frac43\sum_n\frac{r(n)}n+O(1)
\]
eventually.

Thus this relaxation satisfies the retained algebraic extraction conditions, not just the scalar exponent region.

Finally, at \(s=1.45\),
\[
\boxed{
D_s=U^{1+\sigma-s+o(1)}
=U^{1.1160312528\ldots+o(1)}.
}                                                       \tag{21}
\]
The first family supplies this exponent. The second contributes only
\[
U^{3-\frac32s+o(1)}=U^{0.825+o(1)}.
\]

**Scope.** These are horizon-by-horizon counter arrays with algebraic extraction counts. They do not construct a chronological recurrence word, its suppliers, or its compulsory arrival histories. The construction establishes that the displayed crossing, scalar capacity, and extraction inequalities do not imply the missing moment bound. It is not a counterexample to the sequence conjecture.

## 6. Repeat arrivals: exact deadlines and a surviving history

### 6.1 The \(D(A(x))=9\) premise needs a qualification

For a sufficiently late fresh squarefree terminal target \(x=pqr\), let \(e\) be the number of exceptional pair divisors. ANS-035A, lines 250–254, gives
\[
\boxed{D(A(x))=9+4e,\qquad D(B(x))=12+4e.}               \tag{22}
\]

Therefore the request uses the all-closed case \(e=0\) without stating it. Sparsity of exceptional pairs does not automatically prove sparsity of triples containing them.

For example, the \(e=1\) profile admits the local target word
\[
3_E,6_E,18_A,20_E,21_E,24_B,
\]
with
\[
D=(0,2,13,14,14,16).
\]
This word has only one additional E-arrival before \(A(x)\). It is a counterexample in the stated local profile automaton to deriving two additional arrivals from the unrestricted squarefree profile.

### 6.2 The all-closed case has ten possible \((D_2,D_3)\) pairs

Now assume all pair divisors are closed. Then \(D(A(x))=9\), so \(A(x)\) cannot be visit two or three.

The first two additional E-arrivals satisfy
\[
4+D_2\in S,\qquad 5+D_3\in S,\qquad 0\le D_2\le D_3\le9.
\]
The exact possibilities are
\[
\boxed{
\begin{aligned}
(D_2,D_3)\in\{&
(0,1),(0,3),(0,4),(0,7),\\
&(2,3),(2,4),(2,7),\\
&(4,4),(4,7),(5,7)\}.
\end{aligned}
}                                                       \tag{23}
\]

In particular, \(D_2=8\), although allowed by the second-visit condition alone, is excluded by the required third visit.

There is a useful earlier deadline. At \(A(qr)\), closedness gives
\[
C(p)=C(q)=2,\qquad C(r)=1,
\]
and all three pair A-arrivals have occurred. Hence
\[
D(A(qr))=8.
\]
Since (23) gives \(D_3\le7\), both additional E-arrivals occur **before \(A(qr)\)**.

This improves the deadline from \(A(x)\), but it still permits clock \(U\asymp u^2\).

### 6.3 Both repeat arrivals can be delayed to quadratic clock

Choose fixed separated proportions
\[
p\sim11u,\qquad q\sim12u,\qquad r\sim13u.
\]
All pair ratios have a fixed separation from \(1\), so the inherited separated-semiprime closure theorem applies.

Since \(V\sim\sqrt U\), prime B-arrivals occur at
\[
U(B(p))\sim p^2,\quad U(B(q))\sim q^2,\quad U(B(r))\sim r^2.
\]
The following order is stable under these asymptotics:
\[
B(p)<A(pq)<A(pr)<B(q)<A(qr)<B(r).
\]
The corresponding leading clock constants are
\[
121<132<143<144<156<169.
\]

All three prime A-arrivals occur much earlier, at clock of order \(u\). Thus the target admits:

| Visit | Label | \(D\) | Output | Window |
|---:|:---:|---:|---:|---|
| 1 | E | 0 | 3 | Before every nontrivial proper-divisor visit |
| 2 | E | 5 | 9 | After \(A(pq)\), before \(A(pr)\) |
| 3 | E | 7 | 12 | After \(B(q)\), before \(A(qr)\) |
| 4 | A | 9 | 15 | At \(A(pqr)\) |
| 5 | E | 11 | 18 | After two pair B-arrivals, before the third |
| 6 | B | 12 | 20 | At \(B(pqr)\) |

Every entry satisfies
\[
v_j=2+j+D_j.
\]

**PROVED for the local automaton:**
\[
\boxed{3_E,9_E,12_E,15_A,18_E,20_B}                       \tag{24}
\]
is admissible under this proper-divisor order.

Its first two repeat arrivals both occur at clock \(\asymp u^2\). Its only output in \(4\mathbb N\setminus3\mathbb N\) is \(20\), at \(B(x)\).

Thus even sharpening the clock estimate to \(V\sim\sqrt U\) does not force an early V-budgeted output. This obstruction persists with fixed positive gaps between all the relevant quadratic clock constants.

### 6.4 The two errors in counting these as additional cubic events

First, the arrivals in (24) are future obligations. At a horizon with clock \(H\), a block of fresh targets born at clocks comparable to \(H\) can still be awaiting both repeat arrivals at clocks comparable to \(H^2\).

A local relaxation can assign the word (24) to all targets in such a block, with their prime factors in separated intervals above the block's clock. Their repeat obligations then contribute nothing before the block ends. Therefore a lifetime count does not establish a completed-event count \(3H(1-o(1))\) by clock \(H\).

Second, the clock has changed. At a repeat arrival in (24), writing its current clock as \(w\),
\[
F_t(y)=x+1\asymp u^3\asymp w^{3/2},
\]
not \(w^3\). Hence the cubic-supplier concentration theorem cannot be reapplied with \(w\) in place of the original \(u\).

The suppliers for repeated arrivals to a fixed target are indeed distinct: successive outputs of a fixed source strictly increase. That fact does not make their supporting divisor-counter stocks disjoint.

### 6.5 The parameter \(a\)

If the original fresh target satisfies
\[
x=u^{3+a},
\]
the occupancy bound gives
\[
N\ge2x-U^{o(1)}
\]
once that event is completed. The upper maximum estimate gives
\[
0\le a\le2\rho-3+o(1).
\]

If all but \(o(H)\) ticks through clock \(H\) satisfy \(a\ge a_0>0\), a qualifying tick with clock \((1-o(1))H\) exists, and
\[
N\ge U^{3+a_0-o(1)},\qquad
\theta\le\frac1{3+a_0}.
\]
This implication is correct.

However, no positive \(a_0\) is established here. The proportions in Section 6.3 give
\[
a=\frac{\log(1716+o(1))}{\log u}\longrightarrow0,
\]
while retaining the delayed, V-budget-free pre-\(B(x)\) history.

## 7. Line-specific assessment of the request

| Request passage | Verdict | Assessment |
|---|---|---|
| The request: “A fresh squarefree triple … has \(D(A(x))=9\)” | **GAP** | Requires all pair divisors to be closed. The general formula is \(9+4e\). |
| The request: two more E-arrivals before \(A(x)\) | **CORRECT with qualification** | Correct in the all-closed case; both actually precede \(A(qr)\). Not established for every exceptional profile. |
| The request: each repeat is another cubic supplier event, giving \(3H(1-o(1))\) by tick \(H\) | **GAP** | Confuses the original clock with the current clock and future obligations with completed events. Section 6.3 supplies the local relaxation showing both failures. |
| The request: \(F_t(y)=x+1\); the same supplier cannot repeat | **CORRECT** | This is the divisor sum \(F_t(y)\), not the own count \(C_t(y)\). |
| The request: possible second-arrival states | **CORRECT individually, incomplete jointly** | Requiring the third arrival removes \(D_2=8\); the ten joint pairs are (23). |
| The request: larger \(a\) improves the clock upper exponent | **CORRECT asymptotically** | The exact time inequality includes the subpower occupancy error. A suitable frequency assumption is needed for a global bound. |
| The request: sharpen the square-root clock and force an early V-budget | **GAP in the proposed conclusion** | \(V\sim\sqrt U\) is already available. The explicit word (24) still has no early V-budgeted output. |
| The request: control the high-rank \(2^a3^b\)-like families | **PARTLY RESOLVED** | Equations (5)–(10) control a larger set. The remaining set requires both large \(v_2\) and many factors at least \(5\). |
| The request: cubic maximum, harmonic lower bound, and supplier concentration | **CORRECT with subpower factors** | These remain compatible with the retained scalar and extraction relaxations. |

## 8. Numerical verification and reproducibility

### 8.1 Actual sequence

I generated the sequence independently using the inclusive divisor-count recurrence, then audited it by trial division.

| Check | Executed range | Result |
|---|---:|---|
| Original eligible-index definition | Terms \(3,\ldots,2000\) | All 1,998 agree |
| Independent divisor-sum recurrence | Source positions \(2,\ldots,10^6\) | All 999,999 agree |
| Strictly increasing outputs at each fixed source | Same positions | All pass |
| \(2a(t+1)\le t+\tau(a(t))^2\) | Same positions | All pass |
| \(1\le a(t+1)\le t-1\) | Same positions | All pass |

Selected numerical measurements:

| \(N\) | \(U_N\) | \(V_N\) | \(C_N(5)\) | Maximum through \(N\) | \(D_{1.45}\) | \(2,3\)-smooth part |
|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 147 | 123 | 111 | 1,494 | 117.733893 | 73.712523 |
| 100,000 | 669 | 548 | 498 | 9,715 | 527.961007 | 321.404808 |
| 1,000,000 | 3,455 | 2,805 | 2,546 | 63,231 | 2,686.631723 | 1,625.567434 |

The extra term is
\[
a(1{,}000{,}001)=8192.
\]

These are unconditional finite-prefix measurements. They do not test the eventual \(W_2\) conclusions.

For an unconditional analogue of the weighted lemma, I computed at each displayed horizon
\[
B^{\mathrm{emp}}_\kappa
=\max_n\left(C_N(n)-\kappa\sum_{\substack{d\mid n\\d<n}}C_N(d)\right)
\]
and checked the finite weighted inequality using the explicit Euler-product upper bound. All three floating-point checks passed; no asymptotic conclusion is inferred from them.

### 8.2 Exact finite checks

The supplementary audit checked:

- the rational certificates for both weighted Euler-product contractions;
- 153 exact rational identities for the two-dimensional row envelope, over \(0\le a\le16\), \(0\le b\le8\);
- 2,197 ordered-factorization table entries on \(2^a3^b5^c\), \(0\le a,b,c\le12\);
- 364 exact crossing inequalities for a finite sample of the two-scale construction;
- all ten pairs in (23);
- both displayed local target words.

The finite two-scale sample checks crossing only. Its extracted harmonic fraction was approximately \(0.14683\), so that sample is **not** offered as a finite witness to the extraction inequality. The eventual extraction property in Section 5.3 follows from the proved strict exponent gap \(\sigma>3/2\).

Files:

- `sequence_check.cpp` (not included here)
- `audit.py` (not included here)
- `prefix_metrics.csv` (not included here)
- `audit_results.json` (not included here)
- `sequence.bin` (not included here)

The sequence binary has SHA-256
```text
9f4471d29cfea10faad01a3ad5154decfb9c5dfa4dac9f04f1c0cc778ef2f95c
```

## 9. Search, restrictions, and final status

On **2026-12-06 JST**, I searched:

- `"A384336" infinitely 5`
- `site:arxiv.org "A384336"`
- `site:github.com/the-omega-institute/trureturing "A384336"`
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`

The retrieved [OEIS entry](https://oeis.org/A384336) and [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) describe the recurrence assertion as conjectural. Search results also surfaced a queued submission on a [contributor status page](https://lefttosolve.com/a/jacksundaynature); I did not inspect its proof. This was an indexed search, not an exhaustive submission audit, and no priority claim is made.

The final computational audit completed at **2026-12-06 11:41:49 JST**, read from `TZ=Asia/Tokyo date`.

**Final status:** the \(2^a3^b\) moment obstruction is removed, and the remaining weighted mass is confined to \(\mathcal R_U\). The required upper estimate on that set, or a chronological argument excluding the surviving counter and arrival configurations, remains unproved.
