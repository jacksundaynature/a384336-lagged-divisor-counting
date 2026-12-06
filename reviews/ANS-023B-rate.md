> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §1–§6 were checked by Claude (`ANS-026-claude-referee-of-ANS-023.md`): correct, several statements given earlier conditional (W_2) inputs that were not re-derived in that review; §5.5 is conditional on W_2 although it does not say so. **§7–§10 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-023B — Mixed transfer bounds, coefficient Dirichlet series, and maximum-generating sources

**Status: partial positive results.** The proposed coefficient series has an abscissa smaller than \(\rho\), but it does **not** establish a smaller transfer exponent: it omits the logarithmic powers in the fixed-value estimates and their lack of uniformity.

I prove:

1. The mixed bound
   \[
   H_N\le N^{o(1)}
   \min\left\{
   U_N^\rho,\,
   U_N^{1/\rho}N^{1-1/\rho}
   \right\}.
   \]
   It does not improve the current lower exponent \(1/(2\rho)\).

2. A stronger transfer for the harmonic contribution **outside**
   \(S=3\mathbb N\cup4\mathbb N\). Define
   \[
   Z(s)=\zeta(s)(1-2^{-s})(1-3^{-s}),
   \qquad Z(\lambda)=2,
   \]
   and
   \[
   \beta=\rho+1-\frac{\rho}{\lambda}.
   \]
   Then, under \(W_2\),
   \[
   \boxed{
   H_N^{\mathrm{out}}
   :=\sum_{x\notin S}\frac{C_N(x)}x
   \le N^{o(1)}
   \min\left\{
   U_N^\beta,\,
   U_N^{1/\lambda}N^{1-1/\lambda}
   \right\}.
   }
   \]
   Numerically,
   \[
   \lambda=1.247807208487795\ldots,\qquad
   \beta=1.343299224305182\ldots.
   \]

3. Localization and growing-complexity requirements for a divisor carrying a large part of a maximum-generating counter.

4. If a source generating the global maximum lies outside \(S\), then
   \[
   \boxed{
   M_N\le U_N^{\rho+\beta+o(1)}
   =U_N^{3.071946463303365\ldots+o(1)}.
   }
   \]
   This improves \(2\rho=3.457294477996367\ldots\) for that source class.

The unrestricted conclusions remain
\[
\boxed{
U_N\ge N^{1/(2\rho)-o(1)},\qquad
(1-o(1))U_N^2\le M_N\le
\min\{N-1,U_N^{2\rho+o(1)}\}.
}
\]
I do **not** prove \(H_N\le U_N^{\sigma+o(1)}\) with \(\sigma<\rho\), or \(M_N\le U_N^{2+o(1)}\).

All decimal evaluations and finite-sequence measurements below are **numerical**. Statements explicitly identified as hypotheses or heuristics are not proved.

## 1. Definitions and retained inputs

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_N(x)=\#\{t\le N:a(t)=x\}.
\]
Write
\[
U=C_N(3),\quad V=C_N(4),\quad
H=\sum_x\frac{C_N(x)}x,\quad
M=\max_{t\le N+1}a(t),
\]
and
\[
F(x)=\sum_{d\mid x}C_N(d),\qquad
T=\max_{t\le N}\tau(a(t)).
\]

In particular,
\[
\sum_x C_N(x)=N,\qquad T=N^{o(1)}.
\]
The exact transition relation is \(a(t+1)=F_t(a(t))-1\), rather than equality with the terminal counter \(F_N\).

The established \(W_2\) crossing estimate, from ANS-019A, lines 399–419, is
\[
C_N(x)\le B_N+
\kappa\sum_{\substack{d\mid x\\d<x}}C_N(d),
\qquad
B_N\le (U+1)N^{o(1)},
\tag{1}
\]
for fixed \(\kappa>1\) sufficiently close to \(1\). Enlarging \(B_N\) covers \(x=1,2\).

For fixed \(s>\rho\), choose \(\kappa\) so that
\(\kappa(\zeta(s)-1)<1\). Summing (1) against \(x^{-s}\) gives
\[
D_s:=\sum_x\frac{C_N(x)}{x^s}
\le B_N\zeta(s)+\kappa(\zeta(s)-1)D_s,
\]
hence
\[
\boxed{D_s\le (U+1)N^{o(1)}.}
\tag{2}
\]

I also use the established low-complexity successor estimate: for a suitable
\(K=O(\log\log N)\), every source with \(\Omega\le K\), through the required horizon, has successor at most
\[
Q\le(U+1)N^{o(1)}.
\tag{3}
\]

Bounded changes of horizon are absorbed into the displayed subpower factors. Since the retained lower bound gives \(U\ge N^{1/(2\rho)-o(1)}\), these factors can also be written \(U^{o(1)}\).

## 2. The mixed optimization with the exact total mass

### 2.1 The proposed head–tail calculation is correct

For any \(X\ge1\), (2) gives
\[
\sum_{x\le X}\frac{C_N(x)}x
\le X^{s-1}D_s.
\]
The exact total mass gives
\[
\sum_{x>X}\frac{C_N(x)}x\le\frac NX.
\]
Thus
\[
H\le D_sX^{s-1}+\frac NX.
\tag{4}
\]
Optimizing yields, up to a constant depending on \(s\),
\[
H\ll_s D_s^{1/s}N^{1-1/s}
\le U^{1/s}N^{1-1/s+o(1)}.
\tag{5}
\]

In fact Hölder gives the first inequality without the optimization constant:
\[
\begin{aligned}
H
&=\sum_x
\left(\frac{C_N(x)}{x^s}\right)^{1/s}
C_N(x)^{1-1/s}\\
&\le D_s^{1/s}N^{1-1/s}.
\end{aligned}
\tag{6}
\]

Consequently,
\[
H\ge N^{1/2-o(1)}
\quad\Longrightarrow\quad
U\ge N^{1-s/2-o(1)}.
\]
Letting \(s\downarrow\rho\) gives
\[
1-\frac\rho2=0.135676380500908\ldots.
\]
The request’s computation is correct.

### 2.2 Incorporating the weighted extraction

For completeness, let
\[
r(x)=\#\{6\le t\le N:a(t)=x,\ \Omega(a(t+1))\le K\},
\qquad
W=\sum_x\frac{r(x)}x.
\]

Choose \(K=O(\log\log N)\) so that the proportion of integers with \(\Omega>K\), in every relevant initial segment, is at most
\[
\varepsilon=\frac1{4\mathfrak h_N},
\qquad
\mathfrak h_N=\sum_{j\le N}\frac1j.
\]
This is the uniform cutoff used in ANS-019A, Lemma 1.

Writing
\[
P_N(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d),
\qquad b_x=2+2\mathbf1_{2\mid x},
\]
counter crossing gives
\[
(1-\varepsilon)C_N(x)
\le\varepsilon P_N(x)+r(x)+\varepsilon b_x.
\]
Moreover,
\[
\sum_{x\ge3}\frac{P_N(x)}x
\le(\mathfrak h_N-1)(H-4).
\]
Weighted summation therefore yields
\[
\boxed{H\le\frac43W+\frac{16}3.}
\tag{7}
\]

Let \(R=\sum_xr(x)\). There are two simultaneous bounds:
\[
R\le N,
\qquad
R\le A_{N+2}(Q).
\tag{8}
\]
The second follows because every counted event has its second successor at most \(Q\), and the map \(t\mapsto t+2\) is injective.

Using (2),
\[
A_{N+2}(Q)\le Q^sD_s.
\]
Hölder applied to \(r\) now gives
\[
W\le D_s^{1/s}R^{1-1/s}
\le
\min\left\{
D_s^{1/s}N^{1-1/s},\,
D_sQ^{s-1}
\right\}.
\]
Substitution into (7) proves
\[
\boxed{
H\le N^{o(1)}
\min\left\{
U^s,\,
U^{1/s}N^{1-1/s}
\right\}.
}
\tag{9}
\]

Thus retaining the harmonic weight, the extraction constraint, and the exact mass \(N\) produces the minimum of the two bounds.

This optimization is sharp for the corresponding **two-moment relaxation**: Hölder is attained when the selected mass is concentrated at one value. That observation is not a construction satisfying the recurrence or every pointwise divisor constraint.

### 2.3 Why the mixed bound does not improve the lower exponent

Put \(U=N^{\theta+o(1)}\). Letting \(s\downarrow\rho\), the upper exponent for \(H\) is
\[
g(\theta)=
\min\left\{
\rho\theta,\,
\frac{\theta+\rho-1}{\rho}
\right\}.
\tag{10}
\]
The crossover is
\[
\theta=\frac1{\rho+1}=0.366481964289069\ldots.
\]

| \(\theta\) | \(\rho\theta\) | \((\theta+\rho-1)/\rho\) | Mixed upper exponent |
|---:|---:|---:|---:|
| \(1/(2\rho)=0.289244\) | 0.500000 | 0.588837 | 0.500000 |
| 0.350000 | 0.605027 | 0.623983 | 0.605027 |
| 0.366482 | 0.633518 | 0.633518 | 0.633518 |
| 0.400000 | 0.691459 | 0.652908 | 0.652908 |
| 0.500000 | 0.864324 | 0.710756 | 0.710756 |

The mass constraint improves the upper estimate when \(\theta>0.3664819\ldots\), but at the current lower threshold the original transfer is stronger. Consequently,
\[
g(\theta)\ge\frac12
\]
still yields only
\[
\theta\ge\frac1{2\rho}.
\]

The support bound does not improve this moment optimization by itself. For an actual nonnegative measure supported below \(M\),
\[
D_s\ge\frac{N}{M^s},
\]
so the concentration scale \((N/D_s)^{1/s}\) already lies below \(M\).

## 3. The leading-coefficient series: exact computation and its limitation

### 3.1 What ANS-019A actually proves

ANS-019A, lines 585–608, states, **for each fixed \(x\)**,
\[
C_N(x)\le
(\mathfrak m(x/3)+o(1))U(\log U)^{\Omega(x)-1},
\qquad 3\mid x,
\tag{11}
\]
and
\[
C_N(x)\le
(\mathfrak m(x/4)+o(1))V(\log V)^{\Omega(x)-2},
\qquad 4\mid x,\ 3\nmid x,
\tag{12}
\]
where
\[
\mathfrak m(n)=\frac{\Omega(n)!}{\prod_pv_p(n)!}.
\]

These are upper bounds, not asymptotic identities for the actual counts. Their coefficients also do not identify which members of \(S\) actually recur.

### 3.2 Exact Dirichlet series of the bare coefficients — PROVED

Let
\[
P(s)=\sum_p p^{-s}
\]
be the prime zeta function. Its standard definition and Möbius-inversion formula are recorded in [MathWorld’s prime zeta entry](https://mathworld.wolfram.com/PrimeZetaFunction.html).

The number \(\mathfrak m(n)\) counts ordered words of primes whose product is \(n\). Therefore, by summing nonnegative terms,
\[
\sum_{n\ge1}\frac{\mathfrak m(n)}{n^s}
=\sum_{k\ge0}P(s)^k
=\frac1{1-P(s)}
\tag{13}
\]
whenever \(P(s)<1\).

Assign the overlap \(12\mathbb N\) to the \(3\)-branch, as in (11). The requested bare-coefficient series is
\[
\begin{aligned}
\mathcal B(s)
&=
\sum_{3\mid x}\frac{\mathfrak m(x/3)}{x^s}
+
\sum_{\substack{4\mid x\\3\nmid x}}
\frac{\mathfrak m(x/4)}{x^s}\\
&=
\boxed{
\frac{3^{-s}}{1-P(s)}
+
\frac{4^{-s}}{1-P(s)+3^{-s}}.
}
\end{aligned}
\tag{14}
\]

Its abscissa of absolute convergence is the unique root
\[
\boxed{P(\sigma_0)=1.}
\tag{15}
\]
For the \(4\)-only branch it is the unique root
\[
\boxed{P(\sigma_4)-3^{-\sigma_4}=1.}
\tag{16}
\]

Numerically,
\[
\sigma_0=1.399433328726330\ldots,
\qquad
\sigma_4=1.284995673793783\ldots.
\]

These root characterizations are exact. Existence and uniqueness follow from strict decrease, divergence at \(1^+\), and convergence to zero at infinity. Also,
\[
P(\rho)<\sum_{n\ge2}n^{-\rho}=1,
\]
so \(\sigma_0<\rho\) is proved without numerical approximation.

If \(b(x)\) denotes the coefficient in (14), then for every \(s>\sigma_0\),
\[
\sum_{x\le X}\frac{b(x)}x
\le X^{s-1}\mathcal B(s).
\tag{17}
\]
If one instead writes the weighted Dirichlet series
\(\sum_x(b(x)/x)x^{-z}\), its abscissa is \(\sigma_0-1\).

### 3.3 Why this is not the transfer exponent

There are two separate obstructions.

**First: the logarithmic powers were omitted.** For fixed \(\ell>0\),
\[
\sum_{n\ge1}
\frac{\mathfrak m(n)\ell^{\Omega(n)}}{n^s}
=
\frac1{1-\ell P(s)}
\tag{18}
\]
in its convergence region. Its abscissa solves
\[
\ell P(s)=1.
\tag{19}
\]

| \(\ell\) | Abscissa of (18) |
|---:|---:|
| 1 | 1.399433329 |
| 2 | 1.909726742 |
| 4 | 2.597385127 |
| 10 | 3.671543935 |
| 100 | 6.737959609 |

In (11), \(\ell=\log U\), which grows. Since \(P(s)\ge2^{-s}\), convergence requires
\[
s>\log_2\ell.
\]
Thus the logarithm-weighted formal series has no fixed limiting abscissa.

Already on \(x=3\cdot2^k\), the omitted multiplier is \((\log U)^k\). If \(k\) is proportional to \(\log U\), this is not \(U^{o(1)}\).

**Second: the fixed-\(x\) estimates are not uniform on \(x\le U^c\).** The error and lower-degree terms cannot be summed over that growing range using (11)–(12). ANS-019A, lines 650–684, explicitly distinguishes the available uniform low-\(\Omega\) bounds from full occupancy.

Therefore the implication
\[
\text{bare coefficient abscissa } \sigma_0
\quad\Longrightarrow\quad
H\le U^{\sigma_0+o(1)}
\]
is not justified.

If the missing uniform moment estimate
\[
\sum_x C_N(x)x^{-s}\le UN^{o(1)}
\qquad(s>\sigma_0)
\tag{20}
\]
were proved, then the extraction argument in §2 would prove that transfer. Its resulting lower exponent would be
\[
\frac1{2\sigma_0}=0.357287474677387\ldots.
\]
Equation (20) is **not established here**.

### 3.4 The logarithmic leading bounds do not eliminate the old envelope — PROVED

Define
\[
q_\kappa(1)=1,\qquad
q_\kappa(n)=
\kappa\sum_{\substack{d\mid n\\d<n}}q_\kappa(d).
\]
Then
\[
\sum_{n\ge1}\frac{q_\kappa(n)}{n^s}
=
\frac1{1-\kappa(\zeta(s)-1)}.
\tag{21}
\]

Every chain \(3d\mid3n\) stays inside \(S\). Thus restricting the coarse envelope to the \(3\)-branch retains the same denominator. At \(\kappa=1\), its abscissa is still \(\rho\).

There is also a direct comparison with the leading coefficients. If \(k=\Omega(n)\ge1\), then
\[
\boxed{
q_\kappa(n)\le
\mathfrak m(n)\,\kappa(1+\kappa)^{k-1}.
}
\tag{22}
\]

**Proof.** Expand each ordered factorization into a prime word by sorting the primes inside each factor, and mark the cuts between factors. This is an injection into prime words with marked cuts. There are \(\mathfrak m(n)\) possible words. The total cut weight, assigning weight \(\kappa^r\) to \(r\) factors, is
\[
\sum_{r=1}^k\binom{k-1}{r-1}\kappa^r
=\kappa(1+\kappa)^{k-1}.
\]
This proves (22). ∎

For \(\ell\ge1+\kappa\),
\[
q_\kappa(n)\le\mathfrak m(n)\ell^{\Omega(n)}.
\tag{23}
\]
Consequently, even treating the leading expression as a uniform upper bound would not eliminate the old \(q_\kappa\) envelope once \(\log U\) is large.

This concerns an envelope, not actual occupancy and not a \(W_2\) trajectory.

## 4. A stronger transfer outside \(S\)

The claim “bounded lifetime, hence harmonic contribution \(O(\log X)\)” needs a uniform lifetime bound. Finiteness for each fixed integer does not supply one.

Nevertheless, the divisor structure outside \(S\) gives a useful improvement.

### 4.1 Restricted moment estimate — PROVED under \(W_2\)

Every integer outside \(S\) has the form
\[
m\quad\text{or}\quad2m,\qquad (m,6)=1.
\]
Put
\[
Z(s)=\sum_{(m,6)=1}m^{-s}
=\zeta(s)(1-2^{-s})(1-3^{-s}).
\]
Define
\[
D_0(s)=\sum_{(m,6)=1}\frac{C_N(m)}{m^s},
\qquad
D_1(s)=\sum_{(m,6)=1}\frac{C_N(2m)}{(2m)^s}.
\]

The complement of \(S\) is divisor-closed. Applying (1) separately to the odd and even layers gives
\[
D_0\le B_NZ+\kappa(Z-1)D_0,
\tag{24}
\]
and
\[
D_1\le
B_N2^{-s}Z+
\kappa(Z-1)D_1+
\kappa2^{-s}ZD_0.
\tag{25}
\]

For (25), proper even divisors stay in the even layer; every odd divisor contributes through a quotient \(2m\) with \((m,6)=1\).

Let \(\lambda>1\) solve \(Z(\lambda)=2\). For any fixed \(s>\lambda\), choose \(\kappa>1\) sufficiently close to \(1\) that
\[
\kappa(Z(s)-1)<1.
\]
Solving the triangular inequalities proves
\[
\boxed{
D_s^{\mathrm{out}}
:=D_0(s)+D_1(s)
\le UN^{o(1)}
\qquad(s>\lambda).
}
\tag{26}
\]

### 4.2 Restricted harmonic transfer — PROVED under \(W_2\)

Restrict the extraction count to sources outside \(S\):
\[
r_{\mathrm{out}}(x)=r(x)\mathbf1_{x\notin S},
\qquad
W_{\mathrm{out}}=\sum_x\frac{r_{\mathrm{out}}(x)}x.
\]
Because the complement is divisor-closed, the weighted crossing proof of (7) works on this restricted set:
\[
H^{\mathrm{out}}\le\frac43W_{\mathrm{out}}+\frac{16}3.
\tag{27}
\]

For any fixed \(t>\rho\),
\[
R_{\mathrm{out}}:=\sum_xr_{\mathrm{out}}(x)
\le\min\{N,A_{N+2}(Q)\}
\le N^{o(1)}\min\{N,U^{t+1}\}.
\tag{28}
\]
Hölder and (26) give, for \(s>\lambda\),
\[
W_{\mathrm{out}}
\le
(D_s^{\mathrm{out}})^{1/s}
R_{\mathrm{out}}^{1-1/s}.
\]
Letting \(s\downarrow\lambda\) and \(t\downarrow\rho\) proves
\[
\boxed{
H^{\mathrm{out}}
\le N^{o(1)}
\min\left\{
U^{\rho+1-\rho/\lambda},\,
U^{1/\lambda}N^{1-1/\lambda}
\right\}.
}
\tag{29}
\]

This establishes the result stated at the beginning.

Two consequences locate the remaining difficulty:

- At the hypothetical extremal scale
  \(U=N^{1/(2\rho)+o(1)}\),
  \[
  H^{\mathrm{out}}
  \le N^{0.388540586535074\ldots+o(1)}.
  \]
  Since \(H\ge N^{1/2-o(1)}\), the harmonic mass must then be concentrated in \(S\).

- If instead
  \[
  H^{\mathrm{out}}\ge N^{1/2-o(1)},
  \]
  the mass branch in (29) implies
  \[
  \boxed{
  U\ge N^{1-\lambda/2-o(1)}
  =N^{0.376096395756102\ldots-o(1)}.
  }
  \tag{30}
  \]

Neither statement controls the unrestricted \(3\)-branch.

## 5. Maximum-generating sources

### 5.1 A heavy divisor must lie in a specific interval — PROVED

The distinct-predecessor argument gives
\[
\boxed{xC_N(x)\le MH.}
\tag{31}
\]
Indeed, occurrences of \(x\ge3\) have distinct predecessor values, each with terminal counter greater than \(x\), and
\[
\sum_{y\le M}F(y)\le MH.
\]
The frozen cases \(x=1,2\) satisfy (31) directly.

Suppose \(x_*\) generates \(M\). Then
\[
M<F(x_*)=\sum_{d\mid x_*}C_N(d).
\]
Some divisor \(d\mid x_*\) therefore satisfies
\[
C_N(d)>\frac{M}{\tau(x_*)}\ge\frac MT.
\]
Using \(C_N(d)/d\le H\) and (31),
\[
\boxed{
\frac{M}{TH}<d<TH.
}
\tag{32}
\]

If \(M\ge U^{2+\varepsilon}\), the transfer \(H\le U^{\rho+o(1)}\) gives
\[
\boxed{
C_N(d)\ge U^{2+\varepsilon-o(1)},\qquad
U^{2+\varepsilon-\rho-o(1)}
\le d\le U^{\rho+o(1)}.
}
\tag{33}
\]

At the current extreme \(M=U^{2\rho+o(1)}\), this forces
\[
d=U^{\rho+o(1)}.
\]
Thus a maximum near the existing upper bound requires a heavily visited divisor at an intermediate value scale.

### 5.2 Its complexity must grow — PROVED under \(W_2\)

Expanding (1) into divisor chains gives
\[
C_N(d)\le
UN^{o(1)}(1+\kappa)^k k!,
\qquad k=\Omega(d).
\tag{34}
\]
Combining (33) and (34),
\[
(1+\varepsilon)\log U
\le k\log k+O(k)+o(\log N).
\]
Since \(d\le N\), one has \(k=O(\log N)\). Hence
\[
\boxed{
\Omega(d)\ge
(1+\varepsilon-o(1))
\frac{\log U}{\log\log N}.
}
\tag{35}
\]
The same lower bound holds for \(\Omega(x_*)\).

Therefore a source producing a value at least \(U^{2+\varepsilon}\) must have a high-complexity divisor carrying almost that multiplicity. The available \(O(\log\log N)\)-complexity estimates do not cover it.

### 5.3 What the divisor head–tail split gives

For \(X\ge1\), write
\[
h(X)=\sum_{d\le X}\frac{C_N(d)}d.
\]
Then
\[
\begin{aligned}
F(x_*)
&\le
\sum_{\substack{d\mid x_*\\d\le X}}C_N(d)
+
\sum_{\substack{d\mid x_*\\d>X}}C_N(d)\\
&\le Xh(X)+\frac{TMH}{X}.
\end{aligned}
\tag{36}
\]
The tail uses (31).

Replacing \(h(X)\) by \(H\) and optimizing reproduces \(M\ll TH^2\). Retaining the envelope gives
\[
Xh(X)\le X^sD_s\le UX^sN^{o(1)}.
\]
Optimization then yields
\[
M\le UH^sN^{o(1)}.
\tag{37}
\]
At \(s\downarrow\rho\), this is weaker than \(M\le TH^2\).

The ordinary tail inequality \(N/X\) bounds a **harmonic** sum. It cannot be inserted unchanged into the unweighted divisor counter \(F(x_*)\).

### 5.4 A better maximum bound for sources outside \(S\) — PROVED

If \(x_*\notin S\), every divisor of \(x_*\) lies outside \(S\). Cauchy–Schwarz and (31) give
\[
\begin{aligned}
M^2
&<F(x_*)^2\\
&\le
\left(\sum_{d\mid x_*}\frac{C_N(d)}d\right)
\left(\sum_{d\mid x_*}dC_N(d)\right)\\
&\le H^{\mathrm{out}}\,T\,MH.
\end{aligned}
\]
Thus
\[
\boxed{M\le THH^{\mathrm{out}}.}
\tag{38}
\]
Using (29),
\[
\boxed{
x_*\notin S
\quad\Longrightarrow\quad
M\le U^{\rho+\beta+o(1)}
=U^{3.071946463303365\ldots+o(1)}.
}
\tag{39}
\]

This is a restricted maximum improvement. It leaves maximum-generating sources in \(S\) unresolved.

### 5.5 Sharpened complexity bounds for predecessors of \(3\) and \(4\)

The current exponent also strengthens the earlier bounded-complexity classifications.

For a sufficiently late composite predecessor \(x=a(t)\) of \(3\), the counter equation gives
\[
C_t(x)=1,\qquad P_t(x)=0.
\]
Every prime factor of \(x\) exceeds \(U_t-O(1)\). Since
\[
x\le M_t\le U_t^{2\rho+o(1)},\qquad 2\rho<4,
\]
one obtains
\[
\boxed{2\le\Omega(x)\le3.}
\tag{40}
\]

For a composite predecessor of \(4\), the proper nontrivial divisor-count sum is at most \(1\). Every prime below \(V_t-O(1)\) has already received both emitter deliveries. Thus every prime factor exceeds \(V_t-O(1)=U_t^{1/2-o(1)}\). Since \(2\rho<7/2\),
\[
\boxed{\Omega(x)\le6.}
\tag{41}
\]
Prime predecessors have \(\Omega=1\).

If the additional hypothesis \(M_t\le U_t^{2+o(1)}\) were proved, the same reasoning would force composite predecessors of \(3\) to be semiprimes and predecessors of \(4\) to have \(\Omega\le4\).

These statements concern sources of the small outputs \(3,4\). They do not bound the complexity of a source whose output is the global maximum; (35) shows why that distinction matters.

## 6. Does confinement to \(M\le U^{2+o(1)}\) improve dyadic capacity?

### 6.1 Retaining the bin-size caps

In the notation of ANS-022A, let a transition triple have first and second values in dyadic bins \(i,j\), and let its two-step logarithmic increase be at least \(r\ge0\).

The first source set has size at most
\[
\min\{2^i,\,2^{i+1-j}H\},
\]
and the second has size at most
\[
\min\{2^j,\,2^{j+1-i-r}H\}.
\]
Pair injectivity therefore gives the refined capacity
\[
\boxed{
\min\left\{
2^{i+j},\,
2^{j+1-r}H,\,
2^{i+1}H,\,
4H^2\,2^{-r}
\right\}.
}
\tag{42}
\]
This includes the absolute bin sizes as well as the superlevel bounds.

However, for \(r=0\) and \(2^i,2^j\asymp H\), every term in (42) is of order \(H^2\). At the existing boundary,
\[
H=N^{1/2+o(1)},\qquad
U=N^{1/(2\rho)+o(1)},
\]
the hypothesized support cap is
\[
U^2=N^{0.5784870258\ldots+o(1)}.
\]
It still allows bins at scale \(H\).

Thus confinement does not eliminate the bin scale already allowing order \(H^2\) capacity. This calculation does not rule out a stronger dynamical argument; it shows that the requested refinement of this capacity estimate supplies no fixed-power saving.

### 6.2 Fewer scales change logarithmic factors

Under \(M\le U^{2+o(1)}\),
\[
L\le(2+o(1))\log_2U+O(1).
\]
Substitution into
\[
N-3\le8L^2H^2
\]
still gives \(H\ge N^{1/2-o(1)}\).

Even eliminating the entire \(L^2\) loss would yield a square-root harmonic bound, not an exponent strictly greater than \(1/2\).

For comparison, the available consequences of the hypothetical quadratic maximum bound are:

| Input combined with \(M\le U^{2+o(1)}\) | Necessary lower exponent for \(U\) |
|---|---:|
| Pair injectivity: \(M^2\ge N-1\) | \(1/4=0.250000\) |
| \(N\le MH\), \(H\le U^{\rho+o(1)}\) | \(1/(2+\rho)=0.268193781\) |
| \((N-3)^2\le8MH^3\) | \(2/(2+3\rho)=0.278321211\) |
| Square-root harmonic theorem and transfer | \(1/(2\rho)=0.289243513\) |

The last remains strongest.

## 7. Numerical audit and measured slack

**NUMERICAL only.** The independent program `audit.py` generated **300,001 terms**, providing **300,000 source positions**.

It checked:

- agreement with literal eligible-history counting for the first **1,001 terms**;
- strictly increasing outputs for each source over **299,999 transitions**;
- \(\sum_xC_N(x)=N\);
- the counter-sum bound for every integer cutoff through \(M\);
- \(xC_N(x)\le MH\);
- the harmonic tail bound;
- \(M\le TH^2\), maximum-multiplicity bounds, and heavy-divisor localization;
- the finite dyadic harmonic inequality.

The horizon-dependent checks were performed at \(N=10^4,10^5,3\cdot10^5\). All assertions passed.

| \(N\) | \(U\) | \(H\) | \(M\) | \(H/U\) |
|---:|---:|---:|---:|---:|
| 10,000 | 147 | 313.367774 | 1,494 | 2.131754 |
| 100,000 | 669 | 1,481.308206 | 9,715 | 2.214213 |
| 300,000 | 1,448 | 3,205.261386 | 23,827 | 2.213578 |

The harmonic split at \(X=U\) gives:

| \(N\) | Head \(\sum_{x\le U}C_N(x)/x\) | Actual tail | \((N/U)/\text{actual tail}\) |
|---:|---:|---:|---:|
| 10,000 | 298.075848 | 15.291925 | 4.448571 |
| 100,000 | 1,449.140261 | 32.167945 | 4.646764 |
| 300,000 | 3,161.257636 | 44.003750 | 4.708288 |

At \(N=300{,}000\), approximately \(98.63\%\) of the observed harmonic mass lies below \(U\). The numerical ratio \(U^\rho/H\) is \(90.7800\); this is a scale comparison, not a claim that the asymptotic transfer has unit constant.

For the maximum bounds:

| \(N\) | Source first generating \(M\) | Its \(\Omega\) | \(TH^2/M\) | \(8L^2H^2/(N-3)\) |
|---:|---:|---:|---:|---:|
| 10,000 | 840 | 6 | 2,103.33 | 9,508.55 |
| 100,000 | 5,040 | 8 | 13,551.87 | 34,407.25 |
| 300,000 | 12,600 | 8 | 31,044.88 | 61,642.82 |

These measure substantial finite slack.

The separate program `constants.py` computed the roots at 45-digit working precision and checked the multinomial coefficient recurrence and
\[
q_1(n)\le2^{\Omega(n)-1}\mathfrak m(n)
\]
for every \(2\le n\le100{,}000\).

The bare harmonic coefficient sums were:

| \(X\) | \(3\)-branch | \(4\)-only branch | Total | Ordered-factorization \(3\)-branch |
|---:|---:|---:|---:|---:|
| 100 | 1.798757 | 0.806722 | 2.605479 | 3.259786 |
| 1,000 | 4.761952 | 1.676951 | 6.438903 | 17.274894 |
| 10,000 | 12.182321 | 3.341557 | 15.523878 | 92.546923 |
| 100,000 | 30.767187 | 6.539301 | 37.306488 | 496.689995 |

The last column is
\[
\sum_{n\le X/3}\frac{q_1(n)}{3n}.
\]
The growing difference confirms the distinction between the two formal coefficient systems. It does not justify discarding the logarithmic factors in (11).

These finite observations neither impose nor verify \(W_2\). In particular, the observed \(M/U^2\) values cannot be used to refute an asymptotic consequence conditional on \(W_2\).

## 8. Exact failing lines and referee verdicts

The first column refers to the request unless otherwise stated.

| Location and quoted step | Verdict | Diagnosis or repair |
|---|---|---|
| The request: optimize the head bound and \(N/X\) | **CORRECT** | Hölder gives (6); the limiting exponent is \(1-\rho/2=0.1356763805\ldots\). |
| The request: combine the weighted envelope with the exact total mass | **CORRECT procedure** | The resulting mixed bound is (9). It improves the upper bound in a different parameter range, but not the current lower exponent. |
| The request: “values above \(U^{2\rho}\) cannot occur at all” | **GAP if read as an exact cutoff** | The proved statement is \(M\le U^{2\rho+o(1)}\). |
| The request: values between \(U^2\) and \(N\) are “fresh-type” | **GAP / heuristic** | Neither endpoint bound gives a general multiplicity estimate throughout that interval. |
| The request: bounded lifetimes outside \(S\), “contribution \(O(\log)\)” | **GAP** | Individual finite lifetimes are not a uniform bound. The growing-\(\Omega\) range is essential. Equation (29) is a proved replacement. |
| The request: leading coefficients from ANS-019A are the actual recursion coefficients | **GAP** | They are coefficients of fixed-value upper bounds, with depth-dependent logarithmic powers. They do not specify actual recurrence or crossing ownership. |
| The request: “its abscissa is the true transfer exponent” | **WRONG as an identification from the stated bounds** | The bare series has abscissa \(1.399433\ldots\), while the logarithm-weighted formal series has a moving abscissa. The required uniform moment estimate is missing. |
| The request: compute the smaller abscissa and prove its transfer | **PARTLY REPAIRED** | Equations (14)–(16) compute the bare abscissae exactly. The corresponding full transfer remains unproved; (20) states a sufficient missing estimate. |
| The request: “\(M\) is the successor … \(F(x)=\sum C(d)\)” | **CORRECT after an indexing correction** | The actual successor is \(F_t(x)-1\), and \(M<F_N(x)\). This does not change the exponent calculations. |
| The request: use bounded \(\Omega\) of sources of small outputs | **CORRECT input; insufficient for the proposed maximum bound** | Bounds (40)–(41) sharpen it. Maximum-generating sources instead satisfy the growing-complexity requirement (35). |
| The request: pair injectivity gives a square-root lower bound for \(M\) | **CORRECT with endpoint adjustment** | There are \(N-1\) distinct pairs for \(2\le t\le N\), so \(M^2\ge N-1\). |
| The request: fewer scales may improve the capacity exponent | **NO IMPROVEMENT from the displayed capacity calculation** | Equation (42) retains bin-size caps, but bins at scale \(H\) still admit order \(H^2\) capacity. |
| ANS-019A, lines 585–621: fixed-value leading bounds | **CORRECT as stated** | The fixed-\(x\) qualification and the logarithmic powers must be retained. |
| ANS-019A, lines 688–704: restricting to emitter multiples preserves the coarse kernel | **CORRECT** | Equation (21) reproduces it; (22) strengthens the comparison with the leading expressions. |

The request’s description \(U_N\approx N/(\log N)^4\) is treated here as a **heuristic description**, not a proved asymptotic input.

## 9. Remaining mathematical gap

A smaller unrestricted transfer exponent requires a uniform estimate that controls the high-complexity part of the \(3\)-multiple lattice. The fixed-value leading coefficients do not provide it.

A quadratic maximum bound requires control of the heavy divisors in (33), or of the temporal mechanism producing their large counts. Their necessary complexity is outside the established low-\(\Omega\) range.

The proved outside-\(S\) refinement narrows both issues:

- near the current minimal \(U\)-exponent, almost all harmonic mass must lie in \(S\);
- a maximum generated outside \(S\) has the smaller upper exponent (39).

It does not resolve the remaining \(S\)-source case or exclude \(W_2\).

## 10. Search and execution record

Local references used were ANS-018, ANS-019A, ANS-021B, ANS-022A, and ANS-022B.

External checks covered:

- OEIS A384336;
- `"A384336"` restricted to arXiv;
- `"A384336"` restricted to `the-omega-institute/trureturing`;
- `"A384336"` restricted to Left to Solve pull-request URLs;
- the prime zeta definition and computational documentation.

The [OEIS entry](https://oeis.org/A384336) appeared in search, but opening its full page failed through the web tool. The targeted arXiv and repository searches returned no results. These were limited identifier searches, not exhaustive prior-art reviews. No novelty or priority claim is made.

Observed timestamps read with `TZ=Asia/Tokyo date` included **2026-12-05 23:51:52 JST** during the work and **2026-12-05 23:58:13 JST** at final verification.

Programs and scratch outputs (not included here):

- `audit.py`, `audit_results.json`;
- `constants.py`, `constants_results.json`, `constants_stdout.json`.

The final constants run completed successfully; its stdout JSON matched the saved results. All reported audit assertions passed.

