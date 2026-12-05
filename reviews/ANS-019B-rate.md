> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. **It has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-019B: High-\(\Omega\) occupancy, counter incidences, and the alternating escape

**The requested contradiction remains unresolved.** I do not exclude \(W_2\), prove recurrence of \(5\), or establish \(U_N\ge N^{1/2-o(1)}\).

The high-\(\Omega\) escape can, however, be characterized more precisely:

1. **Proved:** for cumulative prefixes, the initial-segment \(\Omega\)-tail estimate suffices to remove the short-interval error \(E\) from the harmonic recursion.
2. **Proved:** the resulting estimate controls \(\sum_x h(x)/x\), not \(\sum_x h(x)\). The proposed conversion to an unweighted bound with only polylogarithmic losses does not follow.
3. **Proved:** under \(W_2\) and \(U_N\le N^\theta\), \(\theta<1/2\), low→low transitions number \(o(N)\). Consequently,
   \[
   \#\mathrm{Hi}
   =\frac{N+\#(\mathrm{Hi}\to\mathrm{Hi})}{2}+o(N).
   \]
4. **Proved:** even an estimate \(\#(\mathrm{Hi}\to\mathrm{Hi})=o(N)\) would leave a specific escape: almost all transitions alternate between **large low-\(\Omega\) multiples of \(3\) or \(4\)** and **small high-\(\Omega\) values**.
5. **Proved:** if high→high transitions instead have positive density, the associated proper-divisor incidence budget must be superlinear, quantitatively at least \(N/\varepsilon_N\), where \(\varepsilon_N\) is the arithmetic high-\(\Omega\) density bound.

Neither alternative is excluded by the supplied results.

## 1. Definitions and retained inputs

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1\quad(t\ge2),
\]
where
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
U_N=C_N(3),\qquad S=3\mathbb N\cup4\mathbb N.
\]
This agrees with the defining lagged recurrence in [OEIS A384336](https://oeis.org/A384336).

Fix \(T\ge5\), independent of \(N\), after the last occurrences of \(1,2\). For \(x\ge3\), put
\[
h(x)=C_N(x)-C_T(x),\qquad
P(x)=\sum_{\substack{d\mid x\\3\le d<x}}h(d),
\]
and define the shifted counter
\[
L_t(x)=\sum_{d\mid x}C_t(d)-1.
\]
Thus
\[
L_N(x)-L_T(x)=h(x)+P(x).
\tag{1}
\]

Let
\[
\mathcal A_K=\{m\ge1:\Omega(m)>K\}.
\]
Over the source window \(T<t\le N\), define
\[
b(x)=\#\{t:a(t)=x,\ a(t+1)\notin\mathcal A_K\},
\]
\[
c(x)=\#\{t:a(t)=x,\ a(t+1)\in\mathcal A_K\}.
\]
Then
\[
h(x)=b(x)+c(x).
\tag{2}
\]

Write \(M=\max_{t\le N+1}a(t)\), and distinguish
\[
\mathsf H=\sum_{x\in\mathcal A_K}h(x)
\]
from the harmonic occupancy
\[
\mathcal H=\sum_{x\ge3}\frac{h(x)}x.
\]
Confusing these two quantities is the main danger in this argument.

The following established results are retained as inputs:

- the \(W_2\) saturation and emitter structure;
- the uniform multiplicity bound of ANS-017B, lines 198–285;
- the outside-\(S\) lifetime and aggregate bounds of ANS-017B, lines 294–430;
- the positive-density counter envelope of ANS-018, lines 282–370;
- the harmonic lower bound
  \[
  \mathcal H\ge N^{1/4-o(1)},
  \tag{3}
  \]
  obtained from ANS-018, lines 130–155, after subtracting the fixed initial contribution.

The arguments below prove the stated refinements from these inputs.

## 2. Exact transition accounting and the short-window estimate

### Proposition 1 — PROVED

For every source \(x\),
\[
c(x)\le
\#\bigl(\mathcal A_K\cap(L_T(x),L_N(x)]\bigr).
\tag{4}
\]

**Proof.** The counter increases by one at each occurrence of a divisor of \(x\). Each integer level in the displayed interval is crossed exactly once. At an own event, the crossed level is the successor \(a(t+1)\). Therefore distinct own events producing high-\(\Omega\) successors occupy distinct high-\(\Omega\) levels in the interval. ∎

Suppose a short-interval density estimate is available in the form
\[
\#(\mathcal A_K\cap I)\le\eta |I|
\quad\text{whenever }|I|\ge E
\tag{5}
\]
for intervals in the counter range. Equation (4) gives
\[
h(x)\le \frac{\eta}{1-\eta}P(x)+E+\frac{b(x)}{1-\eta}.
\tag{6}
\]
For \(\eta\le1/2\), this is the paper’s
\[
h(x)\le \frac{\eta}{1-\eta}P(x)+E+2b(x).
\]

This is precisely an unpublished draft on the parent sequence, with the shifted interval justified by `notes/03_theorem.md`. The paper uses \(\Omega\ge K_{\rm paper}\); our convention corresponds to \(K=K_{\rm paper}-1\).

For high→high transitions, define
\[
\mathcal V_H=\{x:h(x)>0,\ \Omega(x)>K\},
\]
\[
D_{HH}=\sum_{x\in\mathcal V_H}c(x),\qquad
P_H=\sum_{x\in\mathcal V_H}P(x).
\]
Let \(R_{\rm short}\) count those \(x\in\mathcal V_H\) with \(h(x)+P(x)<E\). Then
\[
\boxed{
D_{HH}\le
\eta(\mathsf H+P_H)+E R_{\rm short}.
}
\tag{7}
\]

**Proof.** Apply (5) and (4) to long swept intervals. For a short interval, use \(c(x)\le h(x)<E\). Sum. ∎

Equation (7) is a valid transition estimate, but its two extra terms are not controlled by \(O(N)\) times harmless factors:

- \(P_H\) counts proper-divisor **incidences**, with repeated charging of time positions;
- \(R_{\rm short}\) counts sources, not exceptional time positions. Many sources with individually short intervals can collectively carry substantial occupancy.

For cumulative prefixes, the second issue can be removed altogether.

## 3. An \(E\)-free prefix recursion

### Proposition 2 — PROVED: uniform initial-segment tail bound

Let \(W\ge2\), \(m=\lceil\log_2 W\rceil\), and
\[
\varepsilon=
\min\!\left\{1,\,
4e^{12}m^{12}(3/2)^{-(K+1)}
\right\}.
\]
Then, simultaneously for \(1\le y\le W\),
\[
\#(\mathcal A_K\cap[1,y])\le\varepsilon y.
\tag{8}
\]

**Proof.** Put \(z=3/2\). The finite Euler-product bound in an unpublished draft on the parent sequence gives
\[
\sum_{n\le y}\frac{z^{\Omega(n)}}n
\le
\prod_{p\le2^m}\left(1-\frac zp\right)^{-1}
\le4e^{12}m^{12}.
\]
Every member of \(\mathcal A_K\) has \(z^{\Omega(n)}\ge z^{K+1}\). Hence
\[
\begin{aligned}
\#(\mathcal A_K\cap[1,y])
&\le z^{-(K+1)}\sum_{n\le y}z^{\Omega(n)}\\
&\le yz^{-(K+1)}
       \sum_{n\le y}\frac{z^{\Omega(n)}}n.
\end{aligned}
\]
The trivial bound by \(y\) supplies the minimum with \(1\). ∎

In particular, for
\[
K=\lceil C\log\log(N+3)\rceil,
\]
one has
\[
\varepsilon_N=(\log N)^{12-C\log(3/2)+o(1)}.
\tag{9}
\]
Thus \(C>13/\log(3/2)\) suffices for \(\varepsilon_N\log N=o(1)\).

This smaller cutoff is justified for the **prefix argument below**. It is not a claim that the paper’s short-interval theorem holds with this constant.

### Proposition 3 — PROVED: cumulative harmonic recursion without \(E\)

Take \(W=N+1\), and let
\[
J_M=\sum_{m=2}^{M}\frac1m,\qquad
B=\sum_{x\ge3}\frac{b(x)}x.
\]
Then
\[
(1-\varepsilon)h(x)
\le \varepsilon P(x)+b(x)+\varepsilon T,
\tag{10}
\]
and consequently
\[
\boxed{
\bigl[1-\varepsilon(1+J_M)\bigr]\mathcal H
\le B+\varepsilon T J_M.
}
\tag{11}
\]

**Proof.** All own high-output levels lie in \([1,L_N(x)]\), so (8) gives
\[
c(x)\le\varepsilon L_N(x).
\]
Since
\[
L_N(x)=L_T(x)+h(x)+P(x),\qquad 0\le L_T(x)\le T,
\]
equation (2) yields (10).

Multiply (10) by \(1/x\) and sum over \(3\le x\le M\). Interchanging the finite divisor sums,
\[
\begin{aligned}
\sum_{x=3}^{M}\frac{P(x)}x
&=
\sum_{d=3}^{M}\frac{h(d)}d
\sum_{2\le m\le M/d}\frac1m\\
&\le J_M\mathcal H.
\end{aligned}
\]
Also \(\sum_{x=3}^{M}1/x\le J_M\). Substitution proves (11). ∎

For the cutoff in (9) with \(C>13/\log(3/2)\),
\[
\boxed{\mathcal H\le(1+o(1))B+o(1).}
\tag{12}
\]

This removes the \(E_N\log N=N^{1/100+o(1)}\) error in the corresponding prefix estimate of ANS-018, lines 180–207.

If \(\mathcal L\) denotes the number of low-\(\Omega\) source positions, shifting to successor positions changes the count by at most one. Since every source after \(T\) is at least \(3\),
\[
B\le\frac{\mathcal L+1}{3}.
\]
Therefore (3) and (11) recover
\[
\mathcal L\ge N^{1/4-o(1)}.
\tag{13}
\]
They do not improve its fixed exponent.

### The exact high→high consequence

Applying the same prefix bound only to high sources gives
\[
\boxed{
D_{HH}\le
\varepsilon\bigl(\mathsf H+P_H+T|\mathcal V_H|\bigr).
}
\tag{14}
\]

Thus, along any horizons with \(D_{HH}\ge cN\), \(c>0\),
\[
\boxed{
P_H\ge \frac{cN}{\varepsilon}-O(N).
}
\tag{15}
\]

For example, choosing \(C\) sufficiently large that
\(\varepsilon\le(\log N)^{-A}\) forces
\[
P_H\ge(c-o(1))N(\log N)^A.
\tag{16}
\]

This is a necessary structural condition for positive-density high→high transitions. It is not contradictory: the available incidence budget can be much larger than \(N\).

## 4. Why harmonic control does not give the proposed occupancy bound

The exact incidence identity is
\[
\boxed{
P_H=\sum_{d\ge3}h(d)\,
\#\{x\in\mathcal V_H:d\mid x,\ d<x\}.
}
\tag{17}
\]
In particular,
\[
P_H\le
\sum_{d\ge3}h(d)\left(\left\lfloor\frac Md\right\rfloor-1\right)
\le M\mathcal H.
\tag{18}
\]

A visit to one divisor can update many high-source counters. It cannot be charged only once.

Likewise,
\[
\mathsf H
\le
M\sum_{x\in\mathcal A_K}\frac{h(x)}x
\le M\mathcal H.
\tag{19}
\]
The factor \(M\), potentially of order \(N\), is not polylogarithmic.

Consequently, (11) yields only a bound of the shape
\[
\mathsf H
\ll
M\bigl(\mathcal L_{\rm in}
       +(U_N+1)N^{o(1)}+1\bigr),
\tag{20}
\]
where \(\mathcal L_{\rm in}\) counts low-\(\Omega\) terms inside \(S\). It does **not** yield the bound suggested in the request.

### A precise limitation of the scalar recursion

This limitation is not just an inconvenient estimate in the proof.

Fix a large \(M\), let
\[
\kappa=\frac1{4\log M},\qquad
d=2^{K+1},\qquad r=\lceil1/\kappa\rceil,
\]
with \(K=O(\log\log M)\). Define nonnegative integer arrays by
\[
h(d)=b(d)=r,\qquad
h(md)=1\quad(2\le m\le M/d),
\]
and set all other entries, including all other \(b\)-entries, to zero.

These arrays satisfy
\[
h(v)\le
\kappa\sum_{\substack{e\mid v\\3\le e<v}}h(e)+b(v).
\tag{21}
\]
At \(v=d\), the \(b\)-term suffices. At any other supported \(v\), the proper divisor \(d\) contributes \(\kappa r\ge1\).

Nevertheless,
\[
\sum_v b(v)=O(\log M),\qquad
\sum_v h(v)\asymp \frac Md,
\]
and every supported value has \(\Omega(v)>K\). Since \(d\) is a fixed power of \(\log M\), no fixed polylogarithmic multiple of \(\sum b(v)\) bounds \(\sum h(v)\).

**Scope:** these are arrays satisfying the scalar recursion, not a sequence trajectory or a counterexample to \(W_2\). They prove that additional temporal information is necessary after reducing the dynamics to that recursion.

## 5. What is actually bounded inside \(S\)?

Let \(K=O(\log\log N)\), with its implied constant fixed.

### Proposition 4 — PROVED from the supplied counter bounds

Under \(W_2\), there are quantities
\[
A_N=(U_N+1)N^{o(1)},\qquad
Q_N=(U_N+1)N^{o(1)}
\tag{22}
\]
such that:

1. every value \(x\) with \(\Omega(x)\le K\) satisfies
   \[
   C_{N+1}(x)\le A_N;
   \tag{23}
   \]
2. every low-\(\Omega\) source through time \(N\) has successor at most \(Q_N\);
3. the low-\(\Omega\) occupancy outside \(S\) satisfies
   \[
   \mathcal L_{\rm out}\le(U_N+1)N^{o(1)}.
   \tag{24}
   \]

**Proof.** The uniform bound of ANS-017B gives
\[
C_{N+1}(x)\le
(U_N+1)
\exp\!\left(
O\bigl((K+1)(\log\log(N+3)+\log(K+2))\bigr)
\right).
\]
Bounded horizon shifts are absorbed using \(U_{N+O(1)}\le U_N+O(1)\). This proves (23).

Every divisor of a low-\(\Omega\) source is also low-\(\Omega\), and
\(\tau(x)\le2^K\). Thus its successor is at most \(2^K A_N\), which has the asserted form.

For the final claim, ANS-017B’s outside-\(S\) estimate is
\[
\mathcal L_{\rm out}
\le
C(U_N+1)
\exp\!\left(
C(K+1)\log(K+2)\log\log(N+3)
\right).
\]
Its extra factor is \(N^{o(1)}\) at this cutoff. ∎

The individual bound (23) also holds inside \(S\). The missing information is the number and distribution of distinct low-\(\Omega\) sources there.

### Proposition 5 — PROVED: the available aggregate bound

Let \(\rho>1\) be defined by \(\zeta(\rho)=2\). For every fixed \(s>\rho\),
\[
\boxed{
\mathcal L_{\rm in}\le\mathcal L
\le
\min\left\{N,\,
C_s(U_N+1)^{s+1}N^{o(1)}
\right\}.
}
\tag{25}
\]

**Proof.** I recall the counter-envelope step to identify its precise cost.

Choose a fixed \(\delta<1/2\), sufficiently close to \(1/2\), and put
\[
\kappa=\frac{1-\delta}{\delta},
\]
so that \(\kappa(\zeta(s)-1)<1\).

The low-\(\Omega\), outside-\(S\) levels have initial-segment density at least \(\delta\), up to a fixed additive error, and total own-output budget \((U_N+1)N^{o(1)}\). Crossing these levels therefore gives
\[
C_{N+1}(x)
\le
\kappa\sum_{\substack{d\mid x\\d<x}}C_{N+1}(d)+B_N,
\qquad B_N=(U_N+1)N^{o(1)}.
\tag{26}
\]
Initialization is absorbed into \(B_N\).

Define
\[
w_\kappa(1)=1,\qquad
w_\kappa(x)=1+\kappa\sum_{\substack{d\mid x\\d<x}}w_\kappa(d).
\]
Induction gives \(C_{N+1}(x)\le B_Nw_\kappa(x)\), and the nonnegative divisor-chain expansion gives
\[
\sum_{x\ge1}\frac{w_\kappa(x)}{x^s}
=
\frac{\zeta(s)}{1-\kappa(\zeta(s)-1)}.
\]
Hence
\[
\sum_{y\le X}C_{N+1}(y)\le C_s B_NX^s.
\tag{27}
\]

Every low source has successor at most \(Q_N\). Distinct source positions have distinct successor positions, so
\[
\mathcal L\le\sum_{y\le Q_N}C_{N+1}(y)
\le C_sB_NQ_N^s.
\]
Use (22). ∎

Thus the answer to “inside \(S\): ?” is presently (25), together with the individual bound (23), not an aggregate \((U_N+1)N^{o(1)}\) bound.

Even if another argument supplied
\[
\mathcal L_{\rm in}\ge N^{1-o(1)},
\]
equation (25) would imply only
\[
U_N\ge N^{1/(1+\rho)-o(1)}
=N^{0.36648196\ldots-o(1)}.
\tag{28}
\]

Moreover, near-linear occupancy and (23) force **many distinct sources**:
\[
\#\{x\in S:\Omega(x)\le K,\ h(x)>0\}
\ge
\frac{\mathcal L_{\rm in}}{A_N}.
\tag{29}
\]
They do not, without a source-size restriction, force one low-\(\Omega\) multiple of \(3\) or \(4\) to have an excessive multiplicity.

## 6. The transition structure under slow emitter growth

This is the principal additional characterization.

Assume along unbounded horizons that
\[
U_N\le N^\theta,\qquad \theta<\frac12.
\tag{30}
\]
Keep the fixed-multiple cutoff \(K=O(\log\log N)\).

Write \(D_{LL},D_{LH},D_{HL},D_{HH}\) for the four transition counts in \(T<t\le N\), where \(L\) means \(\Omega\le K\) and \(H\) means \(\Omega>K\).

### Proposition 6 — PROVED: low→low transitions are negligible

\[
\boxed{
D_{LL}\le Q_NA_N=N^{2\theta+o(1)}=o(N).
}
\tag{31}
\]

**Proof.** The target of a low-source transition is at most \(Q_N\). If the target is also low, it belongs to one of at most \(Q_N\) low values, each visited at most \(A_N\) times. Counting the distinct target positions proves the result. ∎

This also supplies a direct proof of the half-high alternative at the present cutoff.

### Proposition 7 — PROVED: exact density relation

\[
\boxed{
\mathsf H
=
\frac{N-T+D_{HH}-D_{LL}}2+O(1)
=
\frac{N+D_{HH}}2+o(N).
}
\tag{32}
\]

**Proof.** In a finite binary word, the numbers of \(LH\) and \(HL\) transitions differ by at most one. Also,
\[
N-T=D_{LL}+D_{LH}+D_{HL}+D_{HH},
\qquad
\mathsf H=D_{HL}+D_{HH}.
\]
Eliminate the mixed-transition counts, then use (31). ∎

In particular,
\[
\mathsf H\ge(1/2-o(1))N.
\]
But \(D_{HH}=o(N)\) is entirely consistent with this lower bound: it gives \(\mathsf H=(1/2+o(1))N\).

### Proposition 8 — PROVED: the alternating escape

Under (30), suppose additionally that
\[
D_{HH}=o(N).
\tag{33}
\]
Then:

1. \(D_{LH}=D_{HL}=(1/2+o(1))N\);
2. all but \(o(N)\) low source positions have
   \[
   a(t)>Q_N,\qquad a(t)\in S;
   \tag{34}
   \]
3. all but \(o(N)\) high source positions have
   \[
   a(t)\le Q_N;
   \tag{35}
   \]
4. consequently, all but \(o(N)\) transitions alternate between the two classes
   \[
   \boxed{
   \begin{array}{c}
   x>Q_N,\quad x\in3\mathbb N\cup4\mathbb N,\quad\Omega(x)\le K,\\[2mm]
   \updownarrow\\[-1mm]
   y\le Q_N,\quad\Omega(y)>K.
   \end{array}}
   \tag{36}
   \]

**Proof.** Equations (31)–(33) prove the first assertion.

The total occupancy of low values at most \(Q_N\) is at most
\(Q_NA_N=o(N)\). The total low occupancy outside \(S\) is, by (24),
\(N^{\theta+o(1)}=o(N)\). Removing these two exceptional sets proves (34).

Except at a boundary position, a high source not preceded by a low source belongs to an \(HH\) transition. There are only \(o(N)\) such positions. Every high source preceded by a low source is at most \(Q_N\), by Proposition 4. This proves (35), and the final assertion follows. ∎

The large endpoint in (36) prevents a \(Q_N^2\) pair-capacity argument. These pairs do not lie in \([1,Q_N]^2\).

### A heavily visited small high-\(\Omega\) value is then forced

Under the assumptions of Proposition 8, there is a moving value \(y_N\le Q_N\) with
\[
\boxed{
C_N(y_N)\ge N^{1-\theta-o(1)}.
}
\tag{37}
\]
Indeed, \((1/2+o(1))N\) high source positions occupy at most \(Q_N\) possible values.

One can quantify its complexity:
\[
\boxed{
\Omega(y_N)\ge
(1-2\theta-o(1))\frac{\log N}{\log\log N}.
}
\tag{38}
\]

**Proof.** The envelope in (26) gives
\[
C_N(y)\le B_Nw_\kappa(y),\qquad B_N\le N^{\theta+o(1)}.
\]
For \(k=\Omega(y)\),
\[
w_\kappa(y)\le(1+\kappa)^k k!.
\tag{39}
\]
To see this, expand into strict divisor chains. After labeling the \(k\) prime factors, a chain of length \(r\) can be represented by an ordering of the factors and \(r\) cuts, with a possibly empty final remainder. Thus its number is at most \(k!\binom kr\). Summing with weights \(\kappa^r\) proves (39).

Combining (37) and (39),
\[
(1-2\theta-o(1))\log N
\le \log(k!)+O(k)
\le k\log k+O(k).
\]
Since \(k\le\log_2 N\), the conclusion follows. ∎

This identifies where a near-linear alternating trajectory must concentrate its multiplicity. The moving value need not have bounded \(\Omega\), and the supplied lifetime estimates do not exclude it.

## 7. What remains missing

There are two distinct unresolved mechanisms.

### A. Positive-density high→high transitions

Equation (14) would give \(D_{HH}=o(N)\) from an estimate such as
\[
\boxed{\varepsilon_N P_H=o(N).}
\tag{40}
\]
The available bound \(P_H\le M\mathcal H\) does not establish this.

The arithmetic sparsity of counter levels is insufficient because own events can select a sparse subset of crossings. For one source, having \(c(x)\) comparable to \(h(x)\) is compatible with
\[
c(x)\le\varepsilon\bigl(h(x)+P(x)+T\bigr)
\]
when \(P(x)/h(x)\) is sufficiently large.

No equidistribution of own events among counter levels has been proved.

At consecutive own visits \(t_i<t_{i+1}\) to \(x\),
\[
L_{t_{i+1}}(x)-L_{t_i}(x)
=
1+\#\{\text{proper-divisor visits in }(t_i,t_{i+1}]\}.
\tag{41}
\]
Modulo a small prime, the proper-divisor term remains uncontrolled. The known prime-output exclusions are useful rigidity, but they do not supply a random-level law or the needed \(\Omega\)-transition estimate.

### B. Near-alternation

Even proving (40) would leave Proposition 8.

To contradict the half-high alternative directly, one would need, for example, an estimate implying
\[
\mathsf H\le(1/2-\delta)N
\]
for some fixed \(\delta>0\) under (30), or another estimate ruling out the configuration (36).

A sufficient further occupancy input, **if near-linear low occupancy had first been established**, would be
\[
\mathcal L\le(U_N+1)^2N^{o(1)}.
\tag{42}
\]
This would yield \(U_N\ge N^{1/2-o(1)}\). Equation (42) is not proved here; the current replacement is (25), with exponent \(s+1>1+\rho\).

Finally,
\[
U_N\ge N^{1/2-o(1)}
\quad\text{and}\quad
U_N\le(1+o(1))\sqrt N
\]
are compatible. For example, \(\sqrt N/\log N\) satisfies both scales. A contradiction at the square-root boundary requires additional quantitative information.

## 8. Transfer to the parent’s saturated \(W_4\) world

The following arguments transfer unchanged to the parent sequence:

- the exact crossing inequality (4);
- the short-window bound (7);
- the \(E\)-free prefix recursion (11);
- the incidence identity (17);
- the binary transition identities;
- the alternating characterization, conditional on \(U_N\le N^\theta\), \(\theta<1/2\).

Use the unshifted counter, choose a fixed cutoff after the last occurrences of \(1,2\), and replace \(S\) by
\[
S_{\mathcal E}=\bigcup_{e\in\mathcal E}e\mathbb N.
\]

In the saturated parent world, the supplied emitter comparisons and outside-\(S_{\mathcal E}\) bounds again give
\[
A_N,Q_N,\mathcal L_{\rm out}\le(U_N+3)N^{o(1)}.
\]
Thus, under a slow-growth hypothesis, negligible \(HH\) transitions would force alternation between large low-\(\Omega\) emitter multiples and small high-\(\Omega\) values.

The aggregate low-occupancy bound becomes
\[
\mathcal L\le(U_N+3)^{s+1}N^{o(1)},
\qquad s>\rho_{\mathcal E},
\]
with the density-dependent root from ANS-018.

The parent’s available upper bound for \(U_N\) does not itself imply \(\theta<1/2\). Nor does the argument transfer a sufficiently large lower bound to the fourth emitter. **No contradiction in saturated \(W_4\) follows.**

## 9. Referee verdicts and exact failing lines

| Location | Verdict | Explanation |
|---|---|---|
| The request: own high outputs occupy high levels of \(J_x\) | **CORRECT** | Proposition 1 gives the exact inequality. |
| The request: use the short-interval density lemma | **CORRECT with its stated threshold and cutoff** | It gives (7). For cumulative prefixes, Proposition 3 removes the need for the \(E\)-error. |
| An unpublished draft on the parent sequence: window recursion | **CORRECT** | The shifted lagged version follows by applying density to the output-level interval. |
| An unpublished draft on the parent sequence: weighted summation | **CORRECT** | Its conclusion concerns \(\sum h(v)/v\). |
| The request: infer an unweighted bound with only polylogarithmic loss | **GAP; not repaired** | Unweighting introduces the source scale; the scalar recursion alone cannot provide the proposed conclusion. |
| The request: near-linear low occupancy, “then some value \(3m\) or \(4m\)” | **GAP if interpreted as an excessive multiplicity conclusion** | Near-linear mass can be distributed over many large low-\(\Omega\) values. Equation (29) quantifies the required support size. |
| The request: successor is generically “random” | **HEURISTIC, unproved** | Own events are a dynamically selected subset of counter crossings. |
| The request: use a small \(HH\) count to defeat the half-high alternative | **GAP** | \(HH=o(N)\) permits asymptotically exact alternation. Proposition 8 describes it. |
| The request: compare a square-root exponent lower bound with the upper bound | **Insufficient for a contradiction by itself** | Matching exponents allow substantial subpower slack. |

## 10. Numerical audit and measured slack

**Numerical only.** The independent program `audit_high_omega.py` generates both sequences from their defining divisor-count recurrences. Results are stored in `audit_high_omega_results.json`; `audit_stdout.json` contains the verification output.

The completed audit used **30,000 source positions and one additional successor** for each sequence.

Checks performed:

- agreement with direct history counting for the first **1,001 terms** of each sequence;
- pair injectivity after the fixed initial cutoff;
- every active source’s prefix crossing inequality for \(K=4,6,8\);
- the harmonic inequality whenever its measured coefficient was contractive;
- both forms of the proper-incidence identity;
- all four transition counts and the boundary-flow identity.

All these checks passed.

| Quantity | Lagged | Parent |
|---|---:|---:|
| Fixed cutoff \(T\) | 5 | 3 |
| Audited post-cutoff transitions | 29,995 | 29,997 |
| Maximum through the additional successor | 3,911 | 3,742 |
| \(U_N\) | 305 | 309 |
| \(C_N(4)\) | 252 | 263 |
| Harmonic occupancy \(\mathcal H\) | 647.301 | 657.665 |

The high-source and high→high counts were:

| Cutoff | Lagged high sources | Lagged \(HH\) | Parent high sources | Parent \(HH\) |
|---|---:|---:|---:|---:|
| \(\Omega>4\) | 3,263 | 512 | 3,296 | 544 |
| \(\Omega>6\) | 525 | 15 | 511 | 22 |
| \(\Omega>8\) | 55 | 0 | 47 | 0 |

For \(K=6\), the audit measured the exact initial-segment maximum
\[
\varepsilon_{\rm emp}
=
\max_{1\le y\le30000}
\frac{\#\{m\le y:\Omega(m)>6\}}y
=
0.048766666\ldots.
\]
This is an empirical finite-range bound, not an asymptotic estimate.

| \(K=6\) quantity | Lagged | Parent |
|---|---:|---:|
| Actual \(HH\) count | 15 | 22 |
| High levels in all active high-source swept intervals | 4,053 | 4,123 |
| Prefix-density upper bound in (14), using actual baselines | 6,430.031 | 6,491.233 |
| Proper incidence count \(P_H\) | 131,082 | 132,414 |
| Distinct positions supplying at least one such proper incidence | 10,280 | 10,734 |
| Weighted low-output sum \(B\) | 637.538 | 648.859 |
| Upper bound for \(\mathcal H\) from (11) | 1,124.867 | 1,139.107 |

The measured losses are substantial:

- Counting all high levels in swept intervals overestimates actual \(HH\) transitions by factors **270.2** and **187.4**.
- Proper incidences exceed the number of distinct contributing positions by factors **12.75** and **12.34**.
- The harmonic upper bound exceeds actual harmonic occupancy by factors about **1.74** and **1.73**.
- Converting harmonic occupancy to total occupancy with \(M\mathcal H\) loses factors **84.40** and **82.04** on these windows.

For the lagged high-source class at \(K=6\), specifically,
\[
\frac{\sum_{\Omega(x)>6}h(x)}
     {\sum_{\Omega(x)>6}h(x)/x}
=350.153\ldots.
\]
Thus even the restricted high-class conversion has a large source-scale cost.

The computed cutoff coefficients are
\[
\frac{13}{\log(3/2)}=32.061945\ldots,\qquad
\frac{14}{\log(3/2)}=34.528248\ldots.
\]
The first is the strict asymptotic threshold for the prefix harmonic contraction derived above; the second leaves an additional logarithmic margin.

These finite prefixes do **not** satisfy an imposed \(W_2\) or saturated \(W_4\) hypothesis. They audit the unconditional accounting and measure its slack; they do not verify the conditional asymptotic conclusions.

## 11. Search scope and final mathematical status

The external-search/audit interval was bracketed by observed timestamps **2026-12-05 23:08:43 JST** and **2026-12-05 23:13:59 JST**, read using `TZ=Asia/Tokyo date`.

Searches included:

- the OEIS A384336 entry;
- `site:arxiv.org "A384336" OR "A124056"`;
- `site:github.com/the-omega-institute/trureturing "A384336" OR "A124056"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "A384336" OR "A124056"`;
- a targeted search for the previously cited trureturing issue number.

The OEIS entry was accessible. The three combined sequence-ID searches returned no results. These searches are not exhaustive; **no novelty or priority claim is made**.

**The remaining obstruction is now explicit:** a slow-\(U_N\) trajectory must either support many high→high transitions through a very large proper-divisor incidence budget, or approach the alternating configuration (36). Arithmetic sparsity of high-\(\Omega\) counter levels and the current multiplicity bounds exclude neither mechanism.