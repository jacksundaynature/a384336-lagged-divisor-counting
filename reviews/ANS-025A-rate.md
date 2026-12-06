> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2–§6 were checked by Claude (`ANS-028-claude-referee-of-ANS-025.md`): correct, several statements given earlier conditional (W_2) inputs that were not re-derived there. Theorem 1 (with its corollary for the maximum) is machine-checked in Lean (`lean/Landing/LOccupancy.lean`), together with the analogue for A124056 found by the referee. **§7–§9 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-025A — A smaller leading constant, but no smaller upper exponent

**Status: partial positive result.** Under \(W_2\), I prove
\[
\boxed{
U_N\le \sqrt{\frac N2}
   +O\!\left(\frac{\sqrt N}{\log N}\right).
}
\]
Thus the leading constant improves from \(1\) to \(1/\sqrt2\). The exponent remains \(1/2\); I do **not** exclude \(W_2\).

The main new unconditional estimate is
\[
\boxed{
2a(t+1)\le t+\tau(a(t))^2\qquad(t\ge2).
}
\]
It follows by counting visits to the divisor set of the current source.

I also obtain a dyadic emission bound
\[
\boxed{U_N^3\ll M_NH_N^2,}
\]
identify a proper heavy divisor at each sufficiently late composite event, and exclude \(z=4\) in the three-step configuration \(z\to y\to x\to3\). These constraints leave the existing exponent region nonempty.

The numerical computation reached **\(1{,}000{,}001\) terms**. Through position \(10^6\), all \(3{,}455\) predecessors of occurrences of \(3\) were prime; there were **no composite events of the conditional type being counted**.

Throughout, **PROVED** denotes an argument below, possibly conditional on explicitly retained results; **NUMERICAL** denotes a finite computation. No asymptotic conjecture is inferred from the numerical prefix.

## 1. Definitions and retained inputs

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=F_t(a(t))-1,
\]
where
\[
C_t(v)=\#\{j\le t:a(j)=v\},\qquad
F_t(v)=\sum_{d\mid v}C_t(d).
\]
Write
\[
U_t=C_t(3),\quad V_t=C_t(4),\quad
H_t=\sum_v\frac{C_t(v)}v,\quad
M_t=\max_{j\le t+1}a(j),
\]
and
\[
T_N=\max_{2\le t\le N}\tau(a(t)).
\]
The elementary divisor bound gives \(T_N=N^{o(1)}\).

After the initial segment,
\[
C_t(1)=3,\qquad C_t(2)=2.
\]
Successive outputs of every fixed source strictly increase. In particular, the ordered pairs
\[
(a(t),a(t+1)),\qquad t\ge2,
\]
are distinct.

I retain the following established \(W_2\) inputs:

- Sufficiently large primes occur exactly twice, first after \(3\), then after \(4\); \(V_t\sim\sqrt{U_t}\). See ANS-010, lines 45–72 and Theorem 3.
- For every fixed suitable \(\kappa>1\),
  \[
  C_t(v)\le B_t+\kappa\sum_{\substack{d\mid v\\d<v}}C_t(d),
  \qquad B_t\le (U_t+1)t^{o(1)}.
  \tag{1}
  \]
  See ANS-023B, lines 97–105.
- If \(\zeta(\rho)=2\), then
  \[
  H_t\le U_t^{\rho+o(1)},\qquad
  U_t^{2-o(1)}\le M_t\le U_t^{2\rho+o(1)},
  \tag{2}
  \]
  where \(\rho=1.728647238998\ldots\).
- The harmonic theorem is
  \[
  N-3\le eH_NG_N,\qquad
  G_N=\sum_{v\le M_N}\frac{F_N(v)}v
      \le \mathfrak h_{M_N}H_N.
  \tag{3}
  \]
  See ANS-023A, lines 91–172.

Consequently,
\[
U_t\ge t^{1/(2\rho)-o(1)}.
\tag{4}
\]
In particular, \(\log U_t\asymp\log t\), so subpower factors in \(t\) can also be expressed as subpower factors in \(U_t\).

## 2. Exact late-event structure

### 2.1 Two steps: \(y\to x\to3\)

**PROVED.** Index a composite event by its emission time:
\[
a(t)=y,\qquad a(t+1)=x,\qquad a(t+2)=3,
\]
where \(x\) is composite and \(t\) exceeds a fixed cutoff. Put \(u=U_t\). Then
\[
\boxed{
F_t(y)=x+1,\qquad
C_t(d)=0\quad(d\mid x,\ d>1).
}
\tag{5}
\]
Thus \(x\) is making its first visit, and every proper nontrivial divisor of \(x\) is unvisited.

Indeed,
\[
3=F_{t+1}(x)-1
 =2+C_{t+1}(x)
   +\sum_{\substack{d\mid x\\1<d<x}}C_{t+1}(d).
\]
The own count is at least one, and all terms are nonnegative. Therefore the own count is exactly one and the displayed proper-divisor sum is zero.

The completed \(3\)-emitter stream has already visited every integer through \(u+2\). Hence
\[
P^-(x)>u+2,\qquad x>(u+2)^2.
\tag{6}
\]
In particular, \(x\) is odd. Combining (2) and (6), and using \(2\rho<4\), gives
\[
\boxed{2\le\Omega(x)\le3}
\tag{7}
\]
at every sufficiently late composite event.

The source \(y\) is neither \(3\) nor \(4\): their outputs have sizes \(u+2\) and \(V_t+4\), respectively, both much smaller than \(u^2\).

There is **no proved conclusion here that \(y\in S=3\mathbb N\cup4\mathbb N\)**. The fact that every fixed value outside \(S\) eventually disappears does not exclude a growing sequence of distinct sources outside \(S\).

Nor does (5) imply a coprimality condition between \(x\) and \(y\). It does imply that no previously visited nontrivial divisor of \(x\) can be \(y\), \(z\), or another earlier value.

### 2.2 A proper heavy divisor, not merely a possibly self-heavy divisor

Let
\[
P_t(y)=\sum_{\substack{d\mid y\\d<y}}C_t(d).
\]
From (1) and (5),
\[
x+1=C_t(y)+P_t(y)
 \le B_t+(1+\kappa)P_t(y).
\]
Therefore
\[
P_t(y)\ge\frac{x+1-B_t}{1+\kappa}.
\]
Some **proper** divisor \(d\mid y\) satisfies
\[
\boxed{
C_t(d)\ge
\frac{x+1-B_t}{(1+\kappa)(\tau(y)-1)}
=u^{2-o(1)}.
}
\tag{8}
\]
Here \(B_t=o(u^2)\), by (4).

This strengthens the immediate pigeonhole statement, which allows \(d=y\).

The distinct-predecessor argument gives, for every value \(d\),
\[
dC_t(d)\le M_tH_t.
\tag{9}
\]
For \(d\ge3\), its occurrences have distinct predecessor values, each with terminal divisor counter exceeding \(d\); summing those counters and using
\[
\sum_{v\le M_t}F_t(v)
=\sum_r C_t(r)\left\lfloor\frac{M_t}{r}\right\rfloor
\le M_tH_t
\]
proves (9). The frozen cases are harmless.

Writing \(c=C_t(d)\), we obtain the exact localization
\[
\boxed{\frac c{H_t}\le d\le\frac{M_tH_t}{c}.}
\tag{10}
\]

There is also a useful lower bound from the weighted crossing estimate. For fixed \(s>\rho\), choose \(\kappa\) with
\(\kappa(\zeta(s)-1)<1\). Summing (1) against \(v^{-s}\) gives
\[
D_s(t):=\sum_v\frac{C_t(v)}{v^s}
\ll_s B_t
\le u\,t^{o(1)}.
\]
Combining this with (8),
\[
d^s\ge u^{1-o(1)}.
\]
Letting \(s\downarrow\rho\),
\[
\boxed{y>d\ge u^{1/\rho-o(1)}.}
\tag{11}
\]

Finally, expanding (1) through divisor chains gives the retained bound
\[
C_t(d)\le u\,t^{o(1)}(1+\kappa)^k k!,
\qquad k=\Omega(d).
\]
Together with (8), this implies
\[
\log u\le k\log k+O(k)+o(\log t).
\]
Since \(k=O(\log t)\),
\[
\boxed{
\Omega(d),\ \Omega(y)
\ge(1-o(1))\frac{\log u}{\log\log t}.
}
\tag{12}
\]

### 2.3 Three steps: \(z\to y\to x\to3\)

The additional exact equation is
\[
\boxed{F_{t-1}(z)=y+1.}
\tag{13}
\]

**PROVED.** For sufficiently late composite events,
\[
\boxed{z\ne4.}
\tag{14}
\]
Otherwise
\[
y=V_{t-1}+4=u^{1/2+o(1)},
\]
contradicting (11), since \(1/\rho>1/2\).

A sufficiently late prime \(z\ne3\) outputs only \(3\) or \(4\), so it is also impossible. Thus \(z\) is either \(3\) or a composite nonemitter.

If \(z=3\), necessarily
\[
y=u+2.
\tag{15}
\]
This case supplies only \(o(U_N)\) composite events.

To see this quantitatively, discard events with \(u<U_N/\log N\), of which there are at most \(U_N/\log N+O(1)\). For the remaining events, (12) implies
\[
\Omega(u+2)\ge c\frac{\log N}{\log\log N}
\]
for some fixed \(c>0\). Different \(3\)-emissions give different \(u+2\). Using
\[
\sum_{m\le X}\Omega(m)
=\sum_{p^j\le X}\left\lfloor\frac X{p^j}\right\rfloor
\ll X\log\log X,
\]
the number of such values is
\[
O\!\left(
U_N\frac{(\log\log N)^2}{\log N}
\right)=o(U_N).
\tag{16}
\]

Therefore, **almost all composite events have a composite nonemitter as their third predecessor \(z\)**. The available estimates do not force \(\Omega(z)\to\infty\).

### 2.4 Correct event accounting

Let \(E_N\) contain the sufficiently late composite events whose final \(3\) occurs by position \(N\). Then
\[
\boxed{
|E_N|=U_N-\pi(U_N+2)+O(1)\sim U_N.
}
\tag{17}
\]
The \(O(1)\) absorbs the fixed cutoff, exceptional small primes, and endpoint effects.

Thus the request’s “\(U_N\) emission events” is asymptotically correct, but is not an exact identity.

## 3. A divisor-set occupancy bound

### Theorem 1 — PROVED unconditionally

For every \(t\ge2\),
\[
\boxed{2a(t+1)\le t+\tau(a(t))^2.}
\tag{18}
\]
Consequently,
\[
\boxed{
M_N\le\frac{N+T_N^2}{2}
=\frac N2+N^{o(1)}.
}
\tag{19}
\]

**Proof.** Put \(y=a(t)\), and let \(A\) be the set of divisors of \(y\), with \(k=|A|=\tau(y)\).

Consider positions \(2,\ldots,t\). Their number is \(L=t-1\), and exactly
\[
B=F_t(y)-1
\]
of them belong to \(A\), because position \(1\) contains \(1\in A\).

Let \(I\) count adjacent \(A\)-to-\(A\) transitions within these positions. In any binary word,
\[
I\ge 2B-L-1.
\]
Indeed, the number of runs of \(A\)-positions is \(B-I\), and there are at most \(L-B+1\) such runs.

All these transitions start at positions at least \(2\). Pair injectivity therefore gives \(I\le k^2\). Hence
\[
2(F_t(y)-1)\le t+k^2.
\]
The recurrence identifies \(F_t(y)-1=a(t+1)\), proving (18). Taking the maximum proves (19). \(\square\)

The same argument on any interval of positions after position \(1\) gives
\[
2\bigl(F_b(y)-F_a(y)\bigr)
\le b-a+\tau(y)^2+1
\qquad(a\ge1).
\tag{20}
\]

### Theorem 2 — PROVED under \(W_2\)

\[
\boxed{
U_N\le\sqrt{\frac N2}
 +O\!\left(\frac{\sqrt N}{\log N}\right).
}
\tag{21}
\]

**Proof.** At a composite event indexed by \(t\), equations (6) and (18) give
\[
2(U_t+2)^2<2x\le t+\tau(y)^2.
\tag{22}
\]

Choose the last such event completed by \(N\). By (17),
\[
U_t\ge U_N-\pi(U_N+2)-O(1).
\]
Consequently,
\[
U_N
\le
\sqrt{\frac{N+T_N^2}{2}}
+\pi(U_N+2)+O(1).
\tag{23}
\]
First use \(\pi(v)=O(v/\log v)\) to obtain \(U_N=O(\sqrt N)\). Substitute this back into (23), and use \(T_N^2=N^{o(1)}\). This proves (21). \(\square\)

This is a different proof with exponent \(1/2\), and a strictly smaller leading constant. It does not supply the requested fixed-power improvement.

## 4. Counting emissions dyadically

Fix a completed block
\[
u\le U_t<2u.
\]
Let \(K_u\) count its composite events, and let \(n\) be a horizon containing the block and its final successors. Use terminal quantities \(M=M_n\), \(H=H_n\), and put
\[
R=(u+2)^2.
\]
By (17),
\[
K_u=u+O(u/\log u).
\tag{24}
\]

Using the block’s terminal counters is legitimate by monotonicity. It does not replace the event’s own \(U_t\) by \(U_N\).

### 4.1 Distinct sources versus repeated visits

The exact divisor-sum identity gives
\[
\#\{y\le Z:F_n(y)>R\}\le\frac{ZH}{R}.
\tag{25}
\]
This counts **distinct source values**, not emission events.

If \(e_y\) is the number of block events supplied by \(y\), then
\[
e_y\le C_n(y).
\tag{26}
\]
If
\[
\mathcal R_u(X)
=\#\{m\le X:m\text{ composite},\ P^-(m)>u+2\},
\]
strictly increasing outputs also give
\[
e_y\le \mathcal R_u(F_n(y)-1).
\tag{27}
\]
Global freshness gives the stronger column condition that every output value \(x\) is used at most once:
\[
\boxed{K_u\le\mathcal R_u(M).}
\tag{28}
\]

The missing step in using (25) alone is a bound on the multiplicity \(e_y\). A source can be counted once in (25) and contribute many events.

### 4.2 A three-step capacity bound

**PROVED.**
\[
\boxed{K_u\le\frac{MH^2}{R}.}
\tag{29}
\]

**Proof.** Fix \(z=a(t-1)\) in an event. Its next value satisfies
\[
y<F_n(z),\qquad F_n(y)>R.
\]
Different occurrences of this \(z\) have different \(y\). By (25), their number is at most
\[
\frac{F_n(z)H}{R}.
\]
Summing over \(z\le M\),
\[
K_u\le\frac H R\sum_{z\le M}F_n(z)
\le\frac{MH^2}{R}.
\]
\(\square\)

Applying this to the final block with \(u\asymp U_N\) yields
\[
\boxed{U_N^3\ll M_NH_N^2.}
\tag{30}
\]

This explicitly incorporates visits to sources whose counters exceed \(u^2\). It is too weak to improve the upper exponent.

### 4.3 Heavy divisors can be reused

Equation (8) implies that the relevant heavy-divisor set has size at most
\[
\#\{d:C_n(d)\ge u^{2-o(1)}\}
\le \frac{n^{1+o(1)}}{u^2}.
\tag{31}
\]

However, the same \(d\) may support many source values \(y\), and the same \(y\) may supply many events. The inference
\[
K_u\le \#\{\text{heavy divisors}\}
\]
is unsupported.

Even one heavy divisor can have enough accumulated mass to support all the required counter thresholds in a block. The relaxation in Section 6 makes this reuse explicit.

### 4.4 Exact own-visit accounting between two events

Suppose a fixed \(y\) emits \(x_i<x_j\) at times \(t_i<t_j\). Put
\[
m=C_{t_j}(y)-C_{t_i}(y),\qquad
p=P_{t_j}(y)-P_{t_i}(y).
\]
Then
\[
\boxed{x_j-x_i=m+p.}
\tag{32}
\]
Here \(m\ge1\).

Every sufficiently large prime level in \((x_i,x_j]\) must be crossed at a proper-divisor visit, since \(y\) is a nonemitter. Within the block, the same holds for levels \(2p\) with prime \(p>2u+2\). Such a prime is still unvisited; a first visit to \(2p\) would then output \(5\).

Thus these forbidden levels give a lower bound on \(p\). They do **not** give a lower bound \(m\gg u^\delta\) per event. Locally, one own visit per event is possible if the intervening levels are traversed by proper-divisor visits.

The global crossing estimate supplies
\[
C_n(y)\le B_n+\kappa P_n(y).
\tag{33}
\]
It is not an estimate for arbitrary increments \(m,p\) obtained by subtracting two instances of (33).

The time cost is more definite: (20) and (32) give
\[
\boxed{
t_j-t_i\ge 2(x_j-x_i)-\tau(y)^2-1.
}
\tag{34}
\]
But intervals belonging to different sources overlap. Summing their costs as disjoint time expenditures is invalid.

### 4.5 What rough-number density would add

Even granting a suitable long-range upper-sieve bound of size \(M/\log u\), (28) gives only
\[
u\log u\ll M,
\]
which is weaker at the level of powers than \(u^2\lesssim M\).

An estimate
\[
\#\{\text{\(u\)-rough numbers in }I\}\asymp |I|/\log u
\]
is not uniform over arbitrary short intervals \(I\). It cannot be applied automatically to the interval between two selected outputs.

There is also a definitional issue: **first visit plus roughness is not sufficient for \(x\to3\)** when \(\Omega(x)\ge3\). For example, the local profile
\[
C(p)=0,\qquad C(p^2)=1,\qquad C(p^3)=1
\]
makes the first \(p^3\) output \(4\), not \(3\). The exact condition is absence of **all** previously visited proper nontrivial divisors, as in (5).

## 5. Combination with the harmonic and maximum bounds

A useful consequence of (9) is
\[
\begin{aligned}
F_t(y)^2
&\le
\left(\sum_{d\mid y}\frac{C_t(d)}d\right)
\left(\sum_{d\mid y}dC_t(d)\right)\\
&\le \tau(y)M_tH_t^2.
\end{aligned}
\]
Therefore an event gives
\[
\boxed{U_t^4\le M_tH_t^2\,t^{o(1)}.}
\tag{35}
\]

If \(y\notin S\), divisor closure of the complement improves this to
\[
U_t^4\le M_tH_tH_t^{\rm out}\,t^{o(1)}.
\tag{36}
\]
This is a conditional restriction on that source class, not a proof that the class is absent.

Write
\[
U=N^{\theta+o(1)},\quad
H=N^{h+o(1)},\quad
M=N^{\mu+o(1)}.
\]
The new exponent constraints are
\[
3\theta\le\mu+2h,\qquad
4\theta\le\mu+2h.
\tag{37}
\]
The improved time bound changes a leading constant, not an exponent.

Both inequalities in (37) are already implied by
\[
\mu\ge2\theta,\qquad h\ge\theta.
\]
Thus adding the new inequalities to ANS-023A (34) leaves exactly
\[
\boxed{
\frac1{2\rho}\le\theta\le\frac12,\qquad
\frac12\le h\le\rho\theta,\qquad
2\theta\le\mu\le1.
}
\tag{38}
\]

If the mixed transfer bound from ANS-023B is also retained, the stronger region is
\[
\boxed{
\begin{aligned}
&\frac1{2\rho}\le\theta\le\frac12,\\
&\frac12\le h\le
 \min\!\left\{\rho\theta,\frac{\theta+\rho-1}{\rho}\right\},\\
&2\theta\le\mu\le1.
\end{aligned}}
\tag{39}
\]
It is still nonempty throughout the stated \(\theta\)-interval.

In particular,
\[
\left(\theta,h,\mu\right)
=
\left(\frac1{2\rho},\frac12,\frac1\rho\right)
\]
remains feasible.

The harmonic theorem supplies a **lower** bound on \(H\). Substituting that lower bound into the right-hand side of (30) cannot produce a stronger upper bound on \(U\).

## 6. An explicit counter-array relaxation

This construction satisfies the retained scalar system, the pointwise crossing inequalities, the heavy-divisor requirements, and the new aggregate event bounds.

**Scope:** it is not a full chronological word satisfying all conditions of ANS-023A Proposition 2. I give a seeded chronological extension below and identify its exact failure. Accordingly, this is a barrier for the displayed aggregate constraints, not an optimality theorem for the full dynamics.

### 6.1 An amplifying divisor family

For integers supported on primes \(2,3\), define
\[
f(1)=1,\qquad
f(n)=\sum_{\substack{d\mid n\\d<n}}f(d).
\tag{40}
\]
Let \(\sigma\) be the solution of
\[
(1-2^{-\sigma})(1-3^{-\sigma})=\frac12.
\]
Numerically,
\[
\sigma=1.4352790836694176\ldots.
\]

**PROVED.** There are \(n=2^a3^b\to\infty\) with
\[
f(n)=n^{\sigma+o(1)}.
\tag{41}
\]

Indeed, the Dirichlet series of allowed factors is
\[
A(s)=\frac1{(1-2^{-s})(1-3^{-s})}-1,
\]
and the ordered-factorization expansion gives
\[
\sum_{n\in\langle2,3\rangle}\frac{f(n)}{n^s}
=\sum_{j\ge0}A(s)^j.
\]
Its convergence threshold is \(\sigma\). For every \(s>\sigma\), this bounds \(f(n)\ll_s n^s\).

If \(f(n)\le n^{\sigma-\varepsilon}\) eventually, the series would converge at \(s=\sigma-\varepsilon/2\), because
\[
\sum_{a,b\ge0}(2^a3^b)^{-\varepsilon/2}<\infty.
\]
That contradicts divergence there. Choosing a diagonal subsequence proves (41).

Put
\[
q=f(n),\quad L=\lfloor q^{3/2}\rfloor,\quad
D=3^{\lceil\log q/\log\log q\rceil},\quad M=12q^2.
\]

### 6.2 The counts

Construct a finite count array as follows, taking maxima when assignments overlap:

1. Set \(C(1)=3,C(2)=2,C(3)=q,C(4)=\lfloor\sqrt q\rfloor\).
2. For \(m\mid n\), assign \(C(3m)=qf(m)\), except that
   \[
   C(3n)=\lfloor q^2/2\rfloor.
   \]
3. Give each \(Dk\), \(1\le k\le L\), count \(q\).
4. Give every multiple of \(3\) through \(M\) at least one visit.
5. Supply coverage through \(q+2\), and two visits through \(\lfloor\sqrt q\rfloor+4\), apart from the frozen/emitter counts already specified.
6. Choose
   \[
   e=q-\pi(q+2)
   \]
   distinct products of two primes from
   \[
   (1.20q,1.21q),
   \]
   and give each product count one.

There are enough products for large \(q\), by the prime number theorem. They lie in
\[
(1.44q^2,1.4641q^2)
\]
and have unvisited prime factors. Each therefore has the exact local successor profile \(x\to3\).

The total mass and harmonic mass satisfy
\[
N=q^{5/2+o(1)},\qquad
H=q^{2-1/\sigma+o(1)}.
\tag{42}
\]
For the harmonic lower bound, use the count at \(3n\). For the upper bound, for fixed \(s>\sigma\),
\[
q\sum_{m\mid n}\frac{f(m)}{3m}
\ll_s q\,\tau(n)n^{s-1}.
\]
The bulk contributes at most \(O(q\log L/D)\), and the remaining contributions are smaller. Let \(s\downarrow\sigma\).

The crossing inequality holds with
\[
C(v)\le q+O(1)+\sum_{\substack{d\mid v\\d<v}}C(d).
\tag{43}
\]
For a core value this follows from (40); reducing the top count only helps. All other counts are at most \(q+O(1)\).

Also, for every fixed \(s>\sigma\),
\[
\sum_v\frac{C(v)}{v^s}\ll_s q.
\tag{44}
\]
Thus the weighted crossing envelopes hold.

There is a proper core divisor carrying a constant fraction of \(q^2\). Since every proper divisor of \(n\) divides either \(n/2\) or \(n/3\),
\[
q=f(n)\le2f(n/2)+2f(n/3).
\]
For one \(p\in\{2,3\}\),
\[
d=3n/p,\qquad C(d)\ge q^2/4.
\tag{45}
\]
Both \(d\) and \(y=3n\) have \(\Omega\gg\log q\).

Finally,
\[
F(y)=\frac32q^2+o(q^2),
\]
so all selected rough products lie below its counter upper envelope. Their number is much smaller than \(C(y)\), and their values are distinct.

### 6.3 The feasible exponents

This array has
\[
\boxed{
\theta=0.4,\qquad
h=\frac25\left(2-\frac1\sigma\right)
 =0.5213085562583657\ldots,\qquad
\mu=0.8.
}
\tag{46}
\]

It satisfies (39). Moreover:

- \(N\ll H^2\le HG\), so the harmonic theorem’s scalar inequality holds.
- \(M=o(N)\), so the new maximum and event-time bounds hold with room to spare.
- The heavy-divisor number and localization bounds hold.
- \(vC(v)\le MH\) for every supported value, for sufficiently large \(q\).
- \(H^{\rm out}=O(\log q)\), so the restricted transfer bound causes no obstruction.

The numerical slacks include
\[
2h-1=0.0426171\ldots,
\]
\[
\mu+2h-3\theta=0.6426171\ldots,\qquad
\mu+2h-4\theta=0.2426171\ldots.
\]

### 6.4 Exact failures of the recurrence

If the terminal array is used as the current counter array at every proposed emission, then
\[
F(y)-1=\frac32q^2+o(q^2)
\]
whereas every selected output is at most \(1.4641q^2\). Thus the defining line
\[
\boxed{a(t+1)=F_t(a(t))-1}
\]
fails already at \(y\to x\). The upper-envelope inequality holds; equality does not.

One can repair the \(y\)-counter chronology locally without obtaining a recurrence trajectory.

Write the selected products increasingly as \(x_1<\cdots<x_e\). Between two visits to \(y\), insert
\[
y,\ x_i,\ 3,\ b_0,\ d,\ b_1,\ldots,d,\ b_r,\ y,
\qquad r=x_{i+1}-x_i-2.
\tag{47}
\]
Choose all bridge values \(b\) distinct, increasing, divisible by \(3\), and lying between \(DL\) and \(q^2/10\). There are enough such bridges.

There is one new visit to \(3\), \(r\) visits to \(d\), and one new visit to \(y\). Hence
\[
\Delta F(y)=r+2=x_{i+1}-x_i.
\]
Suitable initial counts make every \(y\to x_i\) exact. Every \(x_i\to3\) is also exact. The available \(d\)-count in (45) accommodates all required increments: the whole output span is at most \(0.0241q^2\).

This gadget has:

- one own visit to \(y\) per composite event;
- increasing outputs at every source within the gadget;
- distinct ordered pairs;
- exact time cost \(2(x_{i+1}-x_i)\) between consecutive \(y\)-events.

Its unavoidable explicit failure is
\[
3\to b_0:
\qquad
F_t(3)-1=C_t(3)+2\le q+2,
\qquad b_0>DL\gg q.
\tag{48}
\]
Thus it violates even the counter upper envelope at this connector. Other connector equalities are not asserted.

The seeded history is not claimed to be a valid recurrence prefix. This construction shows why charging a new \(u^2\)-sized expenditure to every event fails in a source-local relaxation; it does **not** settle the stronger chronological problem.

## 7. Numerical audit through \(10^6\)

**NUMERICAL; no \(W_2\) assumption was imposed.**

The independent generator used the inclusive divisor formula. A second implementation counted the defining eligible indices directly through term \(2{,}001\), with complete agreement.

| \(N\) | \(U_N\) | \(V_N\) | \(C_N(5)\) | \(H_N\) | \(M_N\) | Composite events |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 26 | 68.135932 | 247 | 0 |
| 10,000 | 147 | 123 | 111 | 313.367774 | 1,494 | 0 |
| 100,000 | 669 | 548 | 498 | 1,481.308206 | 9,715 | 0 |
| 300,000 | 1,448 | 1,197 | 1,088 | 3,205.261386 | 23,827 | 0 |
| 1,000,000 | 3,455 | 2,805 | 2,546 | 7,630.172292 | 63,231 | 0 |

At the final horizon:

- There were \(3{,}455\) recorded triples \(y\to x\to3\).
- All \(x\) were first-visit primes.
- There were \(1{,}094\) distinct sources \(y\).
- \(3{,}438\) events had \(y\in S\); \(17\) had \(y\notin S\).
- The largest observed \(\Omega(y)\) was \(14\).
- The largest own counter at an event was \(845\); the largest divisor counter was \(57{,}270\).

Some frequently occurring sources are:

| \(y\) | \(\Omega(y)\) | Events | First–last own counter | First–last divisor counter |
|---:|---:|---:|---:|---:|
| 120 | 5 | 30 | 7–562 | 510–25,802 |
| 240 | 6 | 21 | 7–250 | 798–28,772 |
| 1,080 | 7 | 21 | 8–172 | 4,604–37,832 |
| 1,800 | 7 | 17 | 1–150 | 3,408–37,512 |
| 2,160 | 8 | 17 | 9–112 | 7,188–33,024 |
| 60 | 4 | 16 | 18–845 | 348–18,732 |
| 108 | 5 | 16 | 1–594 | 168–17,540 |

For example, at \(t=810{,}858\),
\[
y=24{,}576,\quad \Omega(y)=14,\quad C_t(y)=2,
\]
but
\[
F_t(y)=19{,}140,\qquad x=19{,}139.
\]
The largest divisor count there was \(C_t(3)=2{,}977\). Thus a high-\(\Omega\) source need not have a large **own** counter. This event is a prime-output event, so the conditional \(x>U_t^2\) analysis does not apply.

The complete requested lists are retained as computational appendices:

- `events.csv` (all 3,455 events, with event-time counters and heavy divisors), `sources.csv` (all 1,094 sources), `audit.py` (generator and independent direct-definition check), `results.json`, `relaxation_check.py` (not included here).

Verification performed:

| Check | Executed range |
|---|---|
| Direct eligible-history comparison | First 2,001 terms |
| Strictly increasing source outputs | 999,999 transitions |
| New bound \(2a(t+1)\le t+\tau(a(t))^2\) | 999,999 transitions |
| Exact successor-\(3\) profile | 3,455 occurrences |
| Harmonic theorem inequality | Five displayed horizons |
| Ordered-factorization recurrence | \(0\le a,b\le100\), 10,201 grid points |
| CSV/source aggregation and saved-output consistency | Complete output files |

The finite prefix does not exhibit the hypothesized \(W_2\) tail. Its absence of fresh composite events neither proves nor disproves \(W_2\).

## 8. Referee table and failed inferences

The first column refers to the request unless another document is named.

| Location and statement | Verdict | Correction or exact limitation |
|---|---|---|
| The request: the retained lower and upper exponents | **CORRECT**, as retained conditional inputs | The upper leading constant improves by Theorem 2. |
| The request: optimality of “every relaxation tried so far” | **GAP if read universally** | ANS-023A proves optimality for its explicitly listed relaxations. It does not establish optimality for every dynamical refinement. |
| The request: “a late 3 is preceded by … a composite” | **GAP; repairable** | Prime first visits remain. Composite events number \(U_N-\pi(U_N+2)+O(1)\). |
| The request: \(F_t(y)-1=x\ge U_t^2\) | **CORRECT with an explicit time convention** | With \(y=a(t)\), the exact equation is (5), and \(x>(U_t+2)^2\). |
| The request: a heavy divisor has growing \(\Omega\) and is localized | **CORRECT** | Equations (8)–(12) give the details, including a proper-heavy-divisor strengthening. |
| The request: there are “\(U_N\)” such events | **GAP in exact form** | Replace by (17). |
| The request: the superlevel source bound | **CORRECT** | It counts distinct source values, not repeated visits. |
| The request: increasing outputs and crossing intermediate levels | **CORRECT** | Equation (32) distinguishes own increments from proper-divisor increments. |
| The request: nonemitters “never” output primes | **CORRECT only after a cutoff** | Sufficiently large primes are reserved for the two emitters. Early and fixed exceptional cases must be removed. |
| The request: no \(2p\) with \(p\) unvisited | **CORRECT after the cutoff** | Its first visit would produce a forbidden \(5\). |
| The request: fresh rough composites are precisely events of \(E\) | **GAP unless “fresh” includes all proper divisors being unvisited** | First visit and prime roughness alone are insufficient for \(\Omega\ge3\). |
| The request: the levels are passed “mostly” by proper-divisor visits | **GAP** | The listed forbidden sets do not establish that conclusion. Global crossing gives (33), not a stronger interval statement. |
| The request: few heavy divisors | **CORRECT** | Reuse by many events is uncontrolled; counting heavy divisors is not counting events. |
| The request: use the event’s own time and dyadic \(U_t\) | **CORRECT and necessary** | Equations (22), (24), and (29) implement this. |
| The request: rough density \(\asymp1/\log U\) in an interval | **GAP without interval hypotheses** | No uniform short-interval estimate of this form is available for the proposed application. |
| The request: combine with \(N-3\le eHG\) and the maximum bounds | **CORRECT as a program** | The resulting regions are (38)–(39), and are nonempty. |
| Possible inference \(K_u\le n/u^2\) from heavy-divisor counting | **GAP** | It assumes bounded reuse of heavy divisors. |
| Possible inference obtained by summing (34) over different sources | **GAP** | The time intervals overlap. |
| Possible inference that \(y\in S\) eventually | **NOT PROVED** | Fixed-value nonrecurrence outside \(S\) is not a uniform exclusion of growing sources. |
| Claim that the counter-array construction is a \(W_2\) trajectory | **WRONG** | It fails the defining equality; the seeded extension explicitly fails at (48). |

## 9. Scope and remaining obstruction

The new result is the conditional upper bound with leading constant \(1/\sqrt2\). A fixed-power improvement remains unresolved.

The unresolved quantity is the aggregate reuse of accumulated divisor counts by many fresh-composite emissions. The proved constraints permit that reuse at the scalar level. A successful continuation needs a restriction enforcing the actual connector outputs, or another estimate that converts this reuse into a substantially larger time cost.

On **2026-12-06 JST**, I searched for A384336 and targeted indexed results from arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests. No relevant matching proof was returned by those searches. The [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) was accessible; direct retrievals of OEIS and the filtered GitHub pull-request page failed. This was a limited search, not an exhaustive literature audit, and no priority claim is made.
