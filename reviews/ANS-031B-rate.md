> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2, §3, (27) of §4.4 and §6.1–§6.3 were checked by Claude (`ANS-032-claude-referee-of-ANS-029-031.md`): correct, given the earlier input V ∼ √U and the cited Chen theorem. **The rest has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

## Executive summary

- **PROVED, conditional on \(W_2\):** there are \(\gg X/\log^2X\) primes \(p\le X\) for which \(3p\) receives an E-arrival before \(A(3p)\), recovering ANS-029B.
- **PROVED, conditional on \(W_2\):** there are also \(\gg X/\log^2X\) primes \(p\le X\) for which \(4p\) receives an E-arrival before \(B(4p)\). This does not establish that the E-arrival precedes \(A(4p)\).
- **PROVED:** the additional family follows from a temporal theorem for doubled semiprimes. Apart from \(o(Y/\log^2Y)\) values \(2rs\le Y\), with sufficiently large prime factors, their complete histories are \(12_A,16_B\) or \(12_A,15_E,16_E,18_B\). In the latter history, both E-arrivals occur between \(B(2s)\) and \(B(rs)\), where \(r<s\).
- **PROVED:** for each fixed \(j\not\equiv2\pmod3\), the state \(C_{A(3p)}(3p)=j\) is excluded for \(\gg_j X/\log^2X\) primes. For each fixed \(j\ge2\), \(j\not\equiv0\pmod4\), the state \(C_{B(4p)}(4p)=j\) is similarly excluded. These parameter sets need not coincide.
- **PROVED:** every sufficiently large early delivery \(y\to3p\) with \(3\nmid y\) satisfies \(\Omega(y)>\sqrt{\log p}\). Thus bounded-rank suppliers must eventually be divisible by \(3\); the exclusion includes suppliers divisible by \(4\) but not \(3\).
- **PROVED:** closed suppliers \(3q\), with \(q\) prime, can account for only \(O(\sqrt X/\log X)\) early deliveries to \(3p\), \(p\le X\).
- **PROVED:** if an early first visit to \(3p\) is supplied by the compulsory A-visit of \(3q\), that visit to \(3q\) has index \(j'\equiv5\pmod6\), hence \(j'\ge5\). It therefore requires at least four earlier E-arrivals to \(3q\).
- **PROVED:** bounded \(\Omega\) does not imply a bounded-width window in the 3-clock. The relevant width contains the supplier’s visit count.
- **PROVED:** a tick has exactly one A-delivery and \(b_u\) B-deliveries, where \(b_u\) counts its occurrences of \(4\). Among the first \(H\) ticks, only \(O(\sqrt H)\) contain any \(4\). This is a statement about the number of ticks, not their total length.
- **PROVED:** within one sufficiently late tick, each of \(6,9,3q\) is visited at most \(u^{0.525+o(1)}\) times, uniformly for sufficiently large prime \(q\). Almost every tick also contains a supplier of factor complexity exceeding \(\sqrt{\log u}\) immediately before its terminating fresh composite.
- **NUMERICAL:** an independently generated prefix of \(1{,}000{,}001\) terms gives 3,454 complete ticks through \(N=10^6\), with mean length \(289.3034\), median \(193\), and maximum \(2,705\). All 999,999 relevant transitions were independently verified.
- **UNRESOLVED:** no aggregate upper bound \(\sum_{u\le H}\ell_u=O(H^{2-\delta})\) is proved. The missing controls are the number of distinct suppliers used within ticks and the aggregate contribution of growing-rank suppliers. \(W_2\) remains unresolved.

## 1. Definitions and inherited inputs

All mathematical assertions below, except the numerical computations and explicitly cited number-theoretic theorems, assume \(W_2\): the value \(5\) occurs only finitely often.

Write
\[
C_t(x)=\#\{i\le t:a(i)=x\},\qquad
F_t(y)=\sum_{d\mid y}C_t(d),
\]
and
\[
U_t=C_t(3),\qquad V_t=C_t(4),\qquad
S=3\mathbb N_{>0}\cup4\mathbb N_{>0}.
\]
The recurrence is
\[
a(t+1)=F_t(a(t))-1.
\tag{1}
\]

After the initial prefix, \(C_t(1)=3\) and \(C_t(2)=2\). Consequently, at a visit to \(y\ge5\),
\[
a(t+1)=\beta_y+C_t(y)+
\sum_{\substack{d\mid y\\3\le d<y}}C_t(d),
\qquad
\beta_y=
\begin{cases}
2,&y\text{ odd},\\
4,&y\text{ even}.
\end{cases}
\tag{2}
\]

An A-arrival is supplied by \(3\), a B-arrival by \(4\), and an E-arrival by any other value. For \(m\ge5\),
\[
U_{A(m)}=m-2,\qquad V_{B(m)}=m-4.
\]
A value is **closed** if its lifetime multiplicity is two.

The inherited inputs used are:

| Input | Reference |
|---|---|
| Fixed values outside \(S\) have finite multiplicity; sufficiently large primes are closed | ANS-027A, lines 72–84 |
| Sufficiently large \(2p\) are closed; distinct large-prime semiprimes have multiplicity \(2\) or \(6\) | ANS-027A, Theorem 4 |
| Complete labelled square and semiprime histories | ANS-029B, lines 160–196 |
| \(V_t\sim\sqrt{U_t}\) | ANS-010, lines 164–199; also ANS-029A, lines 64–75 |
| Only \(O(Y^{1/4})\) rough semiprimes at most \(Y\) are nonclosed | ANS-029B, lines 265–303 |
| Uniform bounded-rank multiplicity outside \(S\) | ANS-029B, lines 473–498 |
| The closed-output inverse-count bound | ANS-029A, lines 662–734 |

Here “rough semiprime” means that both prime factors exceed a sufficiently large **fixed** cutoff \(P\). Prime factors are counted with multiplicity.

Every fixed finite collection of forbidden outputs outside \(S\) can be removed by choosing a sufficiently late cutoff. Large source values have all their visits after that cutoff. This does not assert that the entire tail lies in \(S\).

Put
\[
L(u)=\frac{\log u}{\log\log u}
\]
for sufficiently large \(u\).

## 2. A temporal theorem for doubled semiprimes

This is the additional ingredient needed for \(B(4p)\).

### 2.1 The two-history lemma

**PROVED.** Fix \(0<\varepsilon<1/4\). Let \(r<s\) be sufficiently large primes, and put \(n=2rs\). Suppose:

1. \(rs\) is closed;
2. \(\left|s/(2r)-1\right|\ge\varepsilon\);
3. the first visit to \(n\) outputs neither \(6\) nor \(8\).

Then the complete labelled history of \(n\) is exactly one of
\[
12_A,\ 16_B
\tag{3}
\]
or
\[
12_A,\ 15_E,\ 16_E,\ 18_B.
\tag{4}
\]
In (4), both E-arrivals occur strictly between \(B(2s)\) and \(B(rs)\).

**Proof.** Its five nontrivial proper divisors other than \(2\) are
\[
r,\ s,\ 2r,\ 2s,\ rs.
\]
They are all closed. Let their current count sum be \(D\). At visit \(j\) to \(n\), the successor is
\[
4+j+D,\qquad 0\le D\le10.
\tag{5}
\]

At \(A(n)\), all five proper A-arrivals have occurred. Furthermore,
\[
U=2rs-2,\qquad V\sim\sqrt{2rs}.
\]
The B-arrival of \(r\) has occurred, while those of \(2s\) and \(rs\) have not. The ratio assumption puts \(\sqrt{2rs}\) strictly, with a uniform relative margin, between \(s\) and \(2r\). Exactly one of \(B(s),B(2r)\) has therefore occurred. Thus
\[
D(A(n))=5+2=7.
\tag{6}
\]

At the first visit to \(n\), the output is \(5+D\). The allowable outputs in \([5,15]\), after the finite cutoff, are
\[
6,\ 8,\ 9,\ 12,\ 15.
\]
The first visit cannot follow \(A(n)\). By monotonicity of \(D\), its count sum is at most seven, so the first output cannot be \(15\).

The hypothesis removes \(6,8\). Suppose the first output is \(9\), so \(D=4\). A second visit before A can only output \(12\), at \(D=6\). A third visit before A is then impossible: its output would lie in \(\{13,14\}\). But A, at \(D=7\), could consequently be only visit two or three, again outputting \(13\) or \(14\). Contradiction.

The first output is therefore \(12\), with \(D=7\). This visit must be A: if it were E, the next compulsory A-visit at the same \(D=7\) would output \(13\).

After \(12_A\), a second visit can occur only at:

- \(D=9\), outputting \(15\); or
- \(D=10\), outputting \(16\).

If it occurs at \(D=10\), it must be B, since a subsequent B would output \(17\). This gives (3), and \(17\) forbids any further visit.

If it occurs at \(D=9\), it is E. The third visit must also occur at \(D=9\), outputting \(16\), because at \(D=10\) it would output \(17\). The fourth visit must then be B at \(D=10\), outputting \(18\); otherwise the later B would output \(19\). This gives (4).

Since \(rs\) is the largest proper divisor in the list, \(D=9\) means precisely that every proper B-arrival except \(B(rs)\) has occurred. The last of those other B-arrivals is \(B(2s)\). This proves the stated window. ∎

The two words were also independently recovered by the exhaustive scalar check in `verify_lemma.py`. The proof above does not depend on that computation.

### 2.2 Counting the exceptional histories

**PROVED.** There is a fixed \(P\) such that the number of values
\[
n=2rs\le Y,\qquad P\le r<s,
\]
whose history is neither (3) nor (4), is
\[
o\!\left(\frac{Y}{\log^2Y}\right).
\tag{7}
\]

In particular, the number of such values admitting an E-arrival either before \(A(n)\) or after \(B(rs)\) satisfies the same bound.

**Proof.** We count the ways the lemma’s hypotheses can fail.

**Nonclosed \(rs\).** There are \(O(Y^{1/4})\) possibilities, by the inherited exceptional-semiprime bound.

**First output \(6\).** Equation (5) gives \(D=1\). Thus only \(r\) has appeared, once. This event precedes \(A(2r)\). Since \(r\le\sqrt{Y/2}\), all these distinct outputs \(6\) occur before the A-stream reaches \(O(\sqrt Y)\).

The elementary closed-prime skipping bound gives
\[
C_t(6)\ll U_t\log(U_t+2).
\]
Consequently there are
\[
O(\sqrt Y\log Y)
\tag{8}
\]
such sources.

**First output \(8\).** Here \(D=3\). The event precedes \(B(2r)\), since completion of \(r\) and \(2r\) alone would give \(D\ge4\). All these distinct outputs \(8\) therefore occur while \(V=O(\sqrt Y)\).

Because the only nonconstant proper-divisor counter of \(8\) is \(V\),
\[
C_t(8)\ll V_t\log(V_t+2).
\]
This contributes another \(O(\sqrt Y\log Y)\) sources.

**The ratio window.** For fixed \(\varepsilon\), count pairs satisfying
\[
\left|\frac{s}{2r}-1\right|<\varepsilon,\qquad 2rs\le Y.
\]
Those with \(r\le Y^{1/4}\) contribute \(O(\sqrt Y)\), even counting integer pairs.

For the remaining pairs, \(\log r\asymp\log Y\), and the prime number theorem in the fixed relative interval around \(2r\) gives, uniformly once \(Y\) is sufficiently large in terms of \(\varepsilon\),
\[
\#\{s:2(1-\varepsilon)r<s<2(1+\varepsilon)r\}
\ll \frac{\varepsilon r}{\log Y}.
\]
There are \(O(\sqrt Y/\log Y)\) relevant primes \(r\), each \(O(\sqrt Y)\). Hence the ratio window contributes
\[
O\!\left(\frac{\varepsilon Y}{\log^2Y}\right)+O(\sqrt Y),
\tag{9}
\]
with an absolute constant in the first term.

Combining the estimates,
\[
\limsup_{Y\to\infty}
\frac{\#\{\text{exceptional }2rs\le Y\}}{Y/\log^2Y}
\ll\varepsilon.
\]
Letting \(\varepsilon\downarrow0\) proves (7). All finite cutoff exceptions disappear in this limit. ∎

The \(O(\sqrt Y)\) doubled squares \(2r^2\le Y\) can also be added to the exceptional set without changing (7).

This theorem establishes **temporal sparsity of exceptional histories**. It does not establish that almost every doubled semiprime is closed: the four-visit history remains possible.

## 3. Forced E-delivery families and visit-index exclusions

### 3.1 Number-theoretic input

The linear-form Chen theorem used here states that, for fixed pairwise coprime integers \(a,c\ge1\), \(b\ne0\), with \(2\mid abc\), there are
\[
\gg_{a,b,c}\frac{X}{\log^2X}
\]
primes \(p\le X\) satisfying
\[
ap+b=ch,
\]
where \(h\) has at most two prime factors, each exceeding \(X^{3/11}\). See [Garcia–Luca–Shi–Udell, Theorem 6](https://arxiv.org/html/1906.05927v2#S3), citing the Chen–Friedlander–Iwaniec theorem.

All applications below use fixed coefficients.

### 3.2 Early E-arrivals to \(3p\)

At \(A(3p)\), let
\[
j_A(p)=C_{A(3p)}(3p).
\]
Its output is
\[
3p+j_A(p)+1.
\tag{10}
\]

If \(j_A(p)=1\), the output is \(3p+2\). Apply Chen with \((a,b,c)=(3,2,1)\).

Prime outputs are closed. Nonclosed rough semiprime outputs number only \(O(X^{1/4})\). The map \(p\mapsto3p+2\) is injective. Therefore
\[
\boxed{
\#\{p\le X:j_A(p)\ge2\}
\gg\frac{X}{\log^2X}.
}
\tag{11}
\]

Since \(A(3p)<B(3p)\) eventually, these primes each require an E-arrival before \(A(3p)\).

### 3.3 Additional E-arrivals to \(4p\)

Let
\[
j_B(p)=C_{B(4p)}(4p).
\]
Eventually \(A(4p)<B(4p)\), so \(j_B(p)\ge2\). Its output is
\[
4p+j_B(p)+4.
\tag{12}
\]

Suppose \(j_B(p)=2\). Then the output is
\[
n=4p+6=2(2p+3).
\tag{13}
\]
Apply Chen to \(2p+3\).

If \(2p+3\) is prime, \(n\) is closed and cannot receive this E-arrival.

Otherwise write \(2p+3=rs\). Doubled squares contribute only \(O(\sqrt X)\) possibilities. For distinct factors, discard the \(o(X/\log^2X)\) exceptional values from Section 2.

For every remaining value, an E-arrival to \(n=2rs\) must occur before \(B(rs)\). But at the supplying visit \(B(4p)\),
\[
V=4p-4,\qquad rs=2p+3<4p
\]
for large \(p\), so \(B(rs)\) has already occurred. Also
\[
n=4p+6>4p,
\]
so \(B(n)\) has not occurred. The proposed delivery is impossible.

Thus
\[
\boxed{
\#\{p\le X:j_B(p)\ge3\}
\gg\frac{X}{\log^2X}.
}
\tag{14}
\]

For each such prime, at least one E-arrival to \(4p\) occurs before \(B(4p)\).

The argument does **not** determine whether this E-arrival occurs before or after \(A(4p)\).

### 3.4 General fixed visit indices

The same reasoning gives the following complete list of fixed-index exclusions obtained by these two affine formulas.

| Arrival | Fixed index | Hypothetical output | Deduction |
|---|---:|---|---|
| \(A(3p)\) | Odd \(j\), \(3\nmid j+1\) | \(3p+j+1\) | Chen gives prime/rough-semiprime outputs; the state is excluded for \(\gg_j X/\log^2X\) primes |
| \(A(3p)\) | Even \(j\), \(3\nmid j+1\) | \(2h=3p+j+1\) | Chen with \(c=2\), followed by Section 2, excludes the state for \(\gg_j X/\log^2X\) primes |
| \(A(3p)\) | \(j\equiv2\pmod3\) | A multiple of \(3\) | No exclusion from these arguments |
| \(B(4p)\) | Odd \(j\ge3\) | \(4p+j+4\) | Prime/rough-semiprime argument excludes the state for \(\gg_j X/\log^2X\) primes |
| \(B(4p)\) | \(j\equiv2\pmod4\) | \(2(2p+(j+4)/2)\) | Doubled-semiprime temporal argument excludes the state for \(\gg_j X/\log^2X\) primes |
| \(B(4p)\) | \(j\equiv0\pmod4\) | A multiple of \(4\) | No exclusion from these arguments |

For the even-index A-case, the delivered value \(n=3p+j+1\) has
\[
U=3p-2<n-2,
\]
so its A-arrival is still in the future. The regular doubled-semiprime histories both begin with A, making the proposed E-arrival impossible.

For the even-index B-case, the semiprime core is \(2p+O_j(1)\). Its B-arrival precedes \(B(4p)\), giving the same obstruction as in (13).

Equivalently,
\[
\forall j\ge1,\ j\not\equiv2\pmod3:
\quad
\#\{p\le X:j_A(p)\ne j\}
\gg_j X/\log^2X,
\tag{15}
\]
and
\[
\forall j\ge2,\ j\not\equiv0\pmod4:
\quad
\#\{p\le X:j_B(p)\ne j\}
\gg_j X/\log^2X.
\tag{16}
\]

These are separate fixed-state exclusions. They do not prove simultaneous exclusion of a finite collection of indices on a common Chen-sized parameter set.

### 3.5 Other \(kp\) and \(kpq\) families

The exact formulas explain where the extension stops:

| Family | Relevant compulsory output |
|---|---|
| \(A(6p)\) | \(6p+C(6)+C(3p)+j+4\) |
| \(A(9p)\) | \(9p+C(9)+C(3p)+j+1\) |
| \(A(12p)\) | \(12p+V+C(6)+C(12)+C(3p)+C(4p)+C(6p)+j+4\) |
| \(B(8p)\) | \(8p+C(8)+C(4p)+j+4\) |

The offsets are not fixed. In general, if \(3\mid k\), \(k>3\), the divisor \(3p\) already introduces a potentially unbounded counter; if \(4\mid k\), \(k>4\), the divisor \(4p\) does the same.

For example,
\[
\operatorname{out}(A(3pq))
=
3pq+j+C(p)+C(q)+C(3p)+C(3q)+C(pq).
\tag{17}
\]
A bounded-state theorem for \(pq\) does not bound \(C(3p)\) and \(C(3q)\).

**Remaining gap:** Chen cannot simply be applied to these sequence-dependent offsets. No additional quantitative forced-E family among these \(k\in S\) cases is established here.

The theorem of Section 2 does supply a broadly applicable bounded-state result for \(2pq\), outside a set of size \(o(Y/\log^2Y)\). It does not determine how frequently its four-visit branch occurs.

## 4. Complete divisor classification of early suppliers

Let \(t=t_E(p)<A(3p)\) be the first visit to \(3p\), and let
\[
y=a(t-1),\qquad u=U_{t-1},\quad v=V_{t-1},\quad J=C_{t-1}(y).
\]
Because \(3p\ne3\), \(U_t=u\). The exact conditions are
\[
F_{t-1}(y)=3p+1,\qquad u<3p-2.
\tag{18}
\]

For sufficiently large \(p\), the supplier is a composite other than \(4\), and is neither emitter. The following three classes are exhaustive.

### 4.1 Class A: \(y\notin S\)

All divisors of \(y\) also lie outside \(S\). The inherited uniform bound gives
\[
\forall r\ \exists M_r:
\qquad
y\notin S,\ \Omega(y)\le r
\Longrightarrow
F_{t-1}(y)\le2^rM_r.
\tag{19}
\]
Thus, for fixed \(r\), this class can serve only
\[
O_r(1)
\tag{20}
\]
distinct prime targets over the entire sequence.

This does not bound the class with unrestricted \(\Omega(y)\).

### 4.2 Class B: \(3\mid y\)

Define
\[
D_3(y,t-1)=
\sum_{\substack{d\mid y\\d\notin\{1,2,3\}}}C_{t-1}(d).
\]
The term \(C(y)=J\) is included. Then
\[
\boxed{
u+D_3(y,t-1)=
\begin{cases}
3p-2,&y\text{ odd},\\
3p-4,&y\text{ even}.
\end{cases}}
\tag{21}
\]

Consequently the distance from the compulsory 3-clock level is
\[
3p-2-u=
\begin{cases}
D_3(y,t-1),&y\text{ odd},\\
D_3(y,t-1)+2,&y\text{ even}.
\end{cases}
\tag{22}
\]

Examples are:

| Supplier | Exact equation | Clock distance \(3p-2-u\) |
|---|---|---|
| \(6\) | \(u+C(6)=3p-4\) | \(C(6)+2\) |
| \(9\) | \(u+C(9)=3p-2\) | \(C(9)\) |
| \(12\) | \(u+v+C(6)+C(12)=3p-4\) | \(v+C(6)+C(12)+2\) |
| \(3q\), large prime \(q\) | \(u+C(q)+C(3q)=3p-2\) | \(C(q)+C(3q)\) |

Here
\[
C(q)\in\{0,1,2\},
\]
not merely \(\{1,2\}\).

For a fixed finite supplier set \(\mathcal F\), with \(\Omega(y)\le r\),
\[
\#\{\text{selected deliveries supplied by }\mathcal F,\ p\le X\}
\le
\sum_{y\in\mathcal F}C_{A(\lceil3X\rceil)}(y)
\ll_{\mathcal F}X L(X)^{r-1}.
\tag{23}
\]
For \(6\) and \(9\), the sharper individual bound is \(O(XL(X))\).

These bounds exceed the Chen demand. They do not give a contradiction.

The set of **all** suppliers satisfying \(\Omega(y)\le r\) is infinite. Equation (23) cannot be summed over that entire set without controlling its cardinality.

### 4.3 Class C: \(4\mid y,\ 3\nmid y\)

Put
\[
D_4(y,t-1)=
\sum_{\substack{d\mid y\\d\notin\{1,2,4\}}}C_{t-1}(d).
\]
Then
\[
\boxed{v+D_4(y,t-1)=3p-4.}
\tag{24}
\]

This class admits a stronger exclusion than stated in the request.

**PROVED.** For every fixed \(r\), sufficiently large early deliveries \(y\to3p\) cannot have
\[
3\nmid y,\qquad \Omega(y)\le r.
\tag{25}
\]

**Proof.** The closed-output inverse bound and induction over proper divisors give, uniformly in \(3\nmid y\), for fixed \(r\ge2\),
\[
\Omega(y)\le r
\Longrightarrow
F_t(y)\ll_r (V_t+1)L(V_t+2)^{r-2}.
\tag{26}
\]
The rank-two base consists of \(4\), controlled by \(V\), and values outside \(S\), controlled by (19). Each subsequent divisor-rank step costs at most one factor \(L\).

At an early delivery,
\[
V_t\ll\sqrt{U_t}\ll\sqrt p.
\]
The right-hand side of (26) is \(o(p)\), contradicting \(F_t(y)=3p+1\). ∎

Thus both Classes A and C have only finitely many eligible prime targets at any fixed rank.

### 4.4 Quantitative complexity of non-\(3\)-divisible suppliers

**PROVED.** For every sufficiently large early delivery to \(3p\),
\[
\boxed{3\nmid y\Longrightarrow\Omega(y)>\sqrt{\log p}.}
\tag{27}
\]

For completeness, uniformity in the growing rank can be justified without assuming any quantitative growth rate for \(M_r\).

The inverse-count function satisfies \(H(z)\ll z\log(z+2)\). Starting with a bound \(B_1\ll\sqrt p\) for all prime counters other than \(3\), and treating \(4\) separately, use recursively
\[
B_k=H(2^k B_{k-1}+K)+K
\]
with a sufficiently large fixed \(K\). This bounds counters of rank at most \(k\) among values not divisible by \(3\). Uniformly for \(k\le\sqrt{\log p}\),
\[
\log B_k
\le
\frac12\log p+\frac{\log2}{2}k^2
+O(k\log\log p).
\tag{28}
\]
The same estimate, with an additional \(O(k)\), bounds the divisor sum \(F_t(y)\). Therefore
\[
\log F_t(y)
\le
\left(\frac{1+\log2}{2}+o(1)\right)\log p
<\log(3p+1),
\]
contradicting (18).

The recurrence is justified by induction; throughout this range, the displayed estimate keeps \(B_k<p\), providing the required bootstrap bound.

### 4.5 What the capacity classification establishes

| Supplier class | Number of eligible prime targets \(p\le X\) controlled here |
|---|---:|
| \(y\notin S,\ \Omega(y)\le r\) | \(O_r(1)\) |
| \(4\mid y,\ 3\nmid y,\ \Omega(y)\le r\) | \(O_r(1)\) |
| Fixed finite set of \(3\)-divisible suppliers of rank at most \(r\) | \(O_{\mathcal F}(XL^{r-1})\) |
| Closed suppliers \(3q\), \(q\) prime | \(O(\sqrt X/\log X)\), proved below |
| Unrestricted \(3\)-divisible suppliers | No useful aggregate upper bound below the demand |
| Unrestricted growing-rank suppliers with \(3\nmid y\) | No useful aggregate upper bound below the demand |

The last two rows are the unresolved supply alternatives.

## 5. Backward tracing and phase restrictions

### 5.1 Closed \(3q\) suppliers are too sparse

**PROVED.** Closed values \(3q\), with \(q\) a sufficiently large prime, supply at most
\[
O(\sqrt X/\log X)
\tag{29}
\]
early deliveries to \(3p\), \(p\le X\).

**Proof.** Such a supplier has only its A- and B-visits.

At A, its output is \(3q+2\), never a multiple of three.

At B, its visit index is two and \(C(q)=2\), so its output is \(u+6\). If this equals \(3p\), then
\[
u=3p-6.
\tag{30}
\]
Also \(v=3q-4\). Since \(v\ll\sqrt u\ll\sqrt X\), necessarily \(q=O(\sqrt X)\). Each \(q\) supplies at most one such event. Prime counting gives (29). ∎

Thus a Chen-sized family cannot predominantly use closed \(3q\) suppliers.

### 5.2 A-supplied \(3q\) forces earlier branching

Suppose the supplier \(3q\) itself arrives from \(3\). Its supplying visit is \(A(3q)\). Write its visit index as \(j'\). Then
\[
3p=3q+j'+1,
\]
so
\[
j'=3(p-q)-1.
\tag{31}
\]
For large primes \(p,q\), their difference is even. Hence
\[
\boxed{j'\equiv5\pmod6,\qquad j'\ge5,\qquad q<p.}
\tag{32}
\]
Since B has not yet occurred, this requires at least four earlier E-arrivals to \(3q\).

This is a genuine backward structural constraint. It does not bound the suppliers of those earlier arrivals.

More generally, among selected early \(3p\) events with \(p\le X\), only \(O(\sqrt X)\) can have a supplier whose own immediately preceding arrival is B: each uses a distinct occurrence of \(4\), and \(V=O(\sqrt X)\) throughout the relevant prefix.

### 5.3 The claimed bounded clock window

For \(y=3q\), the correct equation is
\[
u+C(q)+j'=3p-2.
\tag{33}
\]
A window of width \(J+2\) follows if one separately knows \(j'\le J\). It does not follow from \(\Omega(3q)=2\).

For a fixed supplier \(6\), the width is \(C(6)+2\). If \(6\) supplies infinitely many distinct prime targets, these supplying visit indices tend to infinity, so the widths tend to infinity. The analogous statement holds for \(9\).

What bounded rank does imply is the much weaker lower bound
\[
u\gg_r \frac{p}{L(p)^{r-1}},
\tag{34}
\]
obtained from \(3p+1=F(y)\ll_r uL(u)^{r-1}\). This is compatible with \(u<p\), and hence with delivery before \(A(p)\).

The exact congruences are
\[
u+D_3\equiv
\begin{cases}
1\pmod6,&y\text{ odd},\\
5\pmod6,&y\text{ even},
\end{cases}
\]
and \(v+D_4\equiv5\pmod6\) in Class C. They constrain the state but do not, by themselves, eliminate an entire early phase.

### 5.4 The five prime phases

For sufficiently large \(p\),
\[
A(p)<A(2p)<A(3p)<B(p)<B(2p).
\]
At the **first** early visit to \(3p\), the visit index is one.

| Phase | Prime counts | Possible location of \(t_E(p)\) | Its successor |
|---|---|---|---|
| Before \(A(p)\) | \(C(p)=C(2p)=0\) | Not excluded by the present arguments | \(u+3\) |
| Between \(A(p)\) and \(A(2p)\) | \(C(p)=1,\ C(2p)=0\) | Not excluded | \(u+4\) |
| Between \(A(2p)\) and \(B(p)\) | \(C(p)=C(2p)=1\) | Only the portion before \(A(3p)\) | \(u+4\) |
| Between \(B(p)\) and \(B(2p)\) | \(C(p)=2,\ C(2p)=1\) | Impossible for the selected early visit | — |
| After \(B(2p)\) | Both counts two | Impossible for the selected early visit | — |

“Not excluded” means that no contradiction has been proved. It does not assert the existence of a global \(W_2\) sequence realizing that phase.

In particular, the obstruction for a first visit to \(2p\) while \(p\) is unseen does not transfer: its output would be the fixed forbidden value \(5\), whereas a first visit to \(3p\) outputs the unbounded value \(u+3\).

There is one useful exact clock exclusion: if \(u+2\) is a sufficiently large prime, the tick is
\[
3\longrightarrow u+2\longrightarrow3
\]
and has no place for an early visit to \(3p\).

### 5.5 Restrictions on the first E-visit’s own output

Let
\[
z=a(t_E(p)+1)\in\{u+3,u+4\}.
\tag{35}
\]
This is an E-arrival to \(z\), and it precedes \(A(z)\).

Therefore:

- \(z\) cannot be a sufficiently large prime or twice a sufficiently large prime.
- If \(z=r^2\) is a rough square, this must be its third visit, with successor \(6\), in the history
  \[
  3_E,4_E,6_E,8_A,9_B.
  \]
- If \(z=rs\), \(r<s\), is a rough semiprime, this must be its fourth visit, with successor \(8\), in the history
  \[
  3_E,4_E,6_E,8_E,9_A,12_B.
  \]

Indeed, both factors have already received their A-arrivals, while \(A(z)\) is still pending; the labelled tables leave precisely these possibilities.

Since \(z\le3X+1\), the number of selected first visits with rough-semiprime successor is \(O(X^{1/4})\). Each exceptional successor has at most six total visits.

There is also a consequence of Section 2:
\[
\boxed{
\#\{p\le X:\text{the first early }3p\text{-visit outputs }2rs,\ r,s\ge P\}
=o(X/\log^2X).
}
\tag{36}
\]
Such an output is an E-arrival before \(A(2rs)\), so its target belongs to the exceptional set (7). Each target \(2rs\notin S\) has uniformly bounded rank-three multiplicity by (19). Doubled squares add only \(O(\sqrt X)\) targets.

Thus, among a Chen-sized forced family, all but \(o(X/\log^2X)\) first E-visits have successors outside these certified prime, semiprime, and doubled-semiprime shapes. Multiples of \(3\) or \(4\), higher-rank values, and values involving exceptional small prime factors remain available.

## 6. Structural laws for one tick

Let \(\tau_u\) be the position of the \(u\)-th occurrence of \(3\). Define
\[
I_u=[\tau_u,\tau_{u+1}),\qquad
\ell_u=\tau_{u+1}-\tau_u,
\]
and
\[
b_u=\#\{t\in I_u:a(t)=4\}.
\]

Thus \(U_t=u\) throughout \(I_u\).

### 6.1 Exact delivery accounting

Count outgoing edges whose source positions lie in \(I_u\). Then
\[
\boxed{
\#A=1,\qquad \#B=b_u,\qquad \#E=\ell_u-1-b_u.
}
\tag{37}
\]

For the first \(H\) ticks,
\[
\sum_{u=1}^{H}b_u
=
V_{\tau_{H+1}-1}-V_{\tau_1-1}
\sim\sqrt H.
\tag{38}
\]
Hence only \(O(\sqrt H)\) of these ticks contain any \(4\).

For a single tick, \(V\sim\sqrt U\) gives
\[
b_u=o(\sqrt u),
\tag{39}
\]
but not \(b_u=O(1)\).

The exceptional \(O(\sqrt H)\) ticks could carry a disproportionate fraction of all positions. Equation (38) cannot be converted into a length-weighted assertion without another argument.

### 6.2 What is actually frozen

Only the counter \(C(3)\) is frozen by the definition of a tick. The counters \(C(6),C(9),C(12),\ldots\) can change.

For a fixed non-emitter \(y\), let \(n_y(I_u)\) count its visits in the tick. Between visits to proper divisors of \(y\) other than \(3\), its successive outputs are consecutive integers.

Let \(\mathcal Q\) be the certified closed set and let \(G_{\mathcal Q}(Z)\) be the maximum length of an integer interval in \([1,Z]\) avoiding \(\mathcal Q\). If all relevant outputs of \(y\) are at most \(Z_y\), then
\[
\boxed{
n_y(I_u)\le
\left(
1+
\sum_{\substack{d\mid y\\3\le d<y\\d\ne3}}
n_d(I_u)
\right)
G_{\mathcal Q}(Z_y).
}
\tag{40}
\]
This follows by partitioning the visits into blocks on which the proper-divisor sum is constant.

It is an exact useful inequality, but it contains both divisor activity and a separate contribution for every distinct source.

### 6.3 Quantitative per-source bounds

The classical Baker–Harman–Pintz theorem supplies a prime in
\([x-x^{0.525},x]\) for all sufficiently large \(x\). Since all sufficiently large primes belong to \(\mathcal Q\),
\[
G_{\mathcal Q}(Z)\ll Z^{0.525}.
\tag{41}
\]
See [Baker–Harman–Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf).

The cumulative inverse bounds give output bounds
\[
Z_6,Z_9,Z_{3q}\ll uL(u),
\]
uniformly for large prime \(q\).

For \(6\) and \(9\), no relevant proper counter changes within the tick. For \(3q\), the counter \(C(q)\) changes at most twice. Therefore
\[
\boxed{
n_6(I_u),\ n_9(I_u),\
\sup_{\substack{q\ge P\\q\ {\rm prime}}}n_{3q}(I_u)
\ll (uL(u))^{0.525}.
}
\tag{42}
\]

For \(8\),
\[
n_8(I_u)
\ll(1+b_u)\bigl(\sqrt u\,L(u)\bigr)^{0.525}.
\tag{43}
\]
In particular, on ticks containing no \(4\),
\[
n_8(I_u)\le u^{0.2625+o(1)}.
\]

However, already for \(12\),
\[
n_{12}(I_u)
\le
(1+b_u+n_6(I_u))G_{\mathcal Q}(Z_{12}),
\qquad
Z_{12}\ll uL(u)^2,
\]
which yields only
\[
n_{12}(I_u)\le u^{1.05+o(1)}.
\tag{44}
\]
This bound does not achieve the required sublinear exponent.

More fundamentally, even (42) cannot be summed over all \(q\) without bounding how many distinct \(3q\) are visited.

### 6.4 Almost every tick contains a high-rank backward supplier

**PROVED.** Apart from the ticks indexed by \(u\) for which \(u+2\) is prime, and finitely many exceptions, the terminating part of a tick is
\[
w\longrightarrow x\longrightarrow3,
\tag{45}
\]
where \(x\) is a fresh odd composite satisfying
\[
x>(u+2)^2,
\qquad
\Omega(w)>\sqrt{\log u}
\tag{46}
\]
for sufficiently large \(u\).

**Proof.** An eventual output \(3\) requires an odd source with
\[
2+j+R=3,
\]
so \(j=1\) and \(R=0\). Thus the source is fresh and all its nontrivial proper divisors are unseen.

If the source is prime, its first visit is A, giving exactly the length-two prime tick.

Otherwise all prime factors of the source exceed the completed A-frontier \(u+2\). The source is composite, proving the first inequality in (46).

For the predecessor \(w\), the uniform rank induction now starts with counters \(O(u)\), rather than \(O(\sqrt p)\). For \(k\le\sqrt{\log u}\),
\[
\log F(w)
\le
\log u+\frac{\log2}{2}k^2+O(k\log\log u)
<2\log u
\]
eventually. This contradicts \(F(w)=x+1>(u+2)^2\). ∎

Consequently, among the first \(H\) ticks, at least
\[
H-\pi(H+2)-O(1)=(1-o(1))H
\]
contain such a high-rank supplier.

This is a necessary structural law, not an upper bound on how many other positions those ticks contain.

### 6.5 Aggregate bounds that do follow

For any fixed finite set \(\mathcal F\),
\[
\sum_{y\in\mathcal F}C_N(y)
=O_{\mathcal F}\bigl(U_N L(U_N)^{K_{\mathcal F}}\bigr)
=o(U_N^2)
\tag{47}
\]
for some fixed exponent \(K_{\mathcal F}\).

There is a related bound for all bounded-rank sources outside \(S\). By (19), their outputs lie in a fixed finite set \([1,K_r]\). Injecting source positions into their successor positions gives
\[
\#\{t\le N:a(t)\notin S,\ \Omega(a(t))\le r\}
\le
\sum_{z\le K_r}C_{N+1}(z)
=
O_r\bigl(U_NL(U_N)^{K'_r}\bigr)
=o(U_N^2).
\tag{48}
\]
The exponent \(K'_r\) is fixed but need not be small.

Thus fixed suppliers and bounded-rank suppliers outside \(S\) cannot fill a positive proportion of a prefix with \(N\gg U_N^2\).

What remains uncontrolled is:

1. the aggregate of the infinitely many bounded-rank sources divisible by \(3\) or \(4\);
2. the aggregate of sources whose rank grows;
3. the lengths of the relatively few ticks containing B-deliveries.

No estimate obtained here implies
\[
\sum_{u\le H}\ell_u=O(H^{2-\delta}).
\tag{49}
\]
The proposed contradiction with \(N\ge2U_N^2(1-o(1))\) is therefore not reached.

## 7. Numerical results through \(N=1{,}000{,}000\)

These are computations on the actual sequence. No \(W_2\) restrictions were imposed.

### 7.1 Generation and verification

An independent C++ implementation generated \(N+1\) terms from (1). A separate Python implementation:

- recomputed the first 2,000 terms directly from the original eligible-index definition;
- checked all 999,999 transitions \(2\le t\le N\), using independently constructed divisor lists;
- checked \(a(t+1)\le t-1\);
- checked every saved tick boundary and occupancy sum.

| Quantity | Value |
|---|---:|
| Maximum through \(N\) | 63,231 |
| \(a(N+1)\) | 8,192 |
| \(C_N(1),C_N(2)\) | \(3,2\) |
| \(U_N,V_N\) | \(3,455,\ 2,805\) |
| \(C_N(5),C_N(6)\) | \(2,546,\ 2,419\) |
| \(C_N(8),C_N(9),C_N(12)\) | \(2,217,\ 2,126,\ 1,932\) |

These reproduce the corresponding previously reported prefix statistics.

### 7.2 Tick lengths

The 3,454 complete ticks run from \(\tau_1=8\) to \(\tau_{3455}=999262\). Their total length is 999,254.

| Statistic | Tick length |
|---|---:|
| Mean | 289.3034 |
| Minimum | 1 |
| Median | 193 |
| 90th percentile | 684 |
| 95th percentile | 890 |
| 99th percentile | 1,394 |
| Maximum | 2,705 |

Quantiles use the nearest-rank convention.

| Tick-index range | Number of ticks | Mean length | Maximum |
|---|---:|---:|---:|
| \(1\)–\(863\) | 863 | 161.9606 | 1,478 |
| \(864\)–\(1727\) | 864 | 280.9375 | 2,077 |
| \(1728\)–\(2590\) | 863 | 330.5319 | 2,705 |
| \(2591\)–\(3454\) | 864 | 383.6840 | 2,426 |

The longest tick is
\[
u=1946,\qquad I_u=[445981,448686),
\]
with ten occurrences of \(4\).

There are 1,886 complete ticks containing no \(4\). The incomplete final tick begins at 999,262 and has observed length 739 through \(N\); it is excluded from the complete-tick statistics.

### 7.3 What fills the ticks

The following table counts **interior positions**, excluding the initial \(3\) of each complete tick. There are 995,800 such positions.

The three membership classes are disjoint: “4-only” means divisible by \(4\) but not by \(3\).

| \(\Omega(a(t))\) | Divisible by \(3\) | 4-only | Outside \(S\) | Total |
|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 143,369 | 143,369 |
| 2 | 58,641 | 2,801 | 216,387 | 277,829 |
| 3 | 96,239 | 43,795 | 110,018 | 250,052 |
| 4 | 81,231 | 55,205 | 24,807 | 161,243 |
| 5 | 48,796 | 34,844 | 2,811 | 86,451 |
| 6 | 25,327 | 16,920 | 129 | 42,376 |
| 7 | 11,926 | 7,658 | 2 | 19,586 |
| 8–15 | 8,904 | 5,990 | 0 | 14,894 |
| **Total** | **331,064** | **167,213** | **497,523** | **995,800** |

The proportions are \(33.2460\%\), \(16.7918\%\), and \(49.9621\%\), respectively.

For outgoing edges from the complete ticks, the exact delivery counts are
\[
A=3454,\qquad B=2801,\qquad E=992999.
\]
Thus E-deliveries dominate this prefix even though approximately half of the interior values lie outside \(S\). Delivery type and \(S\)-membership are different statistics.

### 7.4 Observed early first visits to \(3p\)

For primes \(p\ge5\), the prefix contains 1,295 first visits to \(3p\) with \(U_t<3p-2\). All are E-arrivals.

| Supplier class | Count |
|---|---:|
| Divisible by \(3\) | 1,184 |
| Divisible by \(4\), not \(3\) | 109 |
| Outside \(S\) | 2 |

The supplier ranks range from two through eleven. These finite-prefix events are not restricted to the theoretical Chen-selected primes.

One observed first visit occurs while \(p\) is unseen:
\[
p=16843,\quad t=811382,\quad U_t=2979,
\]
with supplier \(12600\), of rank eight. The successor is
\[
2979+3=2982.
\]
This is an actual-sequence example of the unseen-prime formula. It is not a proof of asymptotic feasibility under \(W_2\).

### 7.5 Reproducible artifacts

The artifacts are not included here.

| Artifact | Contents |
|---|---|
| `ticks.cpp` | Independent sequence generator |
| `sequence_u32.bin` | \(1{,}000{,}001\) terms, unsigned 32-bit representation |
| `analyze.py` | Independent recurrence verification and tick census |
| `ticks.csv` | All 3,454 complete ticks, including rank and membership counts |
| `early_first_3p.csv` | All 1,295 observed early first-visit records |
| `summary.json` | Numerical summary |
| `verify_lemma.py` | Exhaustive scalar verification of (3)–(4) |
| `temporal_lemma_verified.json` | The two verified scalar words |
| `closed_2rs.py`, `closed_2rs_results.json` | Exploratory larger local relaxation; not a global realization theorem |

The sequence binary has SHA-256
```text
9f4471d29cfea10faad01a3ad5154decfb9c5dfa4dac9f04f1c0cc778ef2f95c
```

## 8. Line-by-line assessment of the proposed route

| Request passage | Verdict |
|---|---|
| Lines 18–19: “B(4p), first visit impossible?” | **CORRECT eventually.** A precedes B. The baseline needing exclusion is B at visit two. Section 3 proves a Chen-sized family requiring visit three or later. |
| Line 19: “closed iff \(2p+3\) prime — Chen-type again” | **GAP.** Primality is sufficient; the converse is not established. Chen permits a semiprime core. Section 2 repairs the argument through temporal exclusion, without requiring that every doubled semiprime be closed. |
| Lines 24–26: the three supplier classes | **CORRECT as an exhaustive partition**, with equations (19), (21), and (24). Class C also requires growing rank, by (27). |
| Lines 30–31: combine all bounded-rank suppliers into an \(XL^r\) visit budget | **GAP.** A per-source bound does not sum over infinitely many source values. Equation (23) is valid for a fixed finite supplier set. |
| Lines 33–34: eliminate the unseen-\(p\) phase as for \(2p\) | **UNRESOLVED.** The fixed forbidden output \(5\) is replaced by \(u+3\). Sections 5.4–5.5 give the available phase and output exclusions. |
| Line 38: \(U+C(q)+C(3q)+2=3p+1\) | **WRONG by one.** The left side is the successor, so it equals \(3p\). Equivalently \(F(3q)=3+U+C(q)+C(3q)=3p+1\). Also \(C(q)=0\) must be allowed. |
| Lines 39–42: bounded \(\Omega\) gives a bounded-width clock window | **GAP.** The width includes \(C(3q)\), or \(C(6)\), etc. Bounded rank does not bound these counters. |
| Lines 43–44: infer large tick length from the time bound | **CORRECT as an asymptotic cumulative-average statement at clock boundaries.** It does not provide a lower bound for every individual tick. |
| Lines 44–45: each tick has only \(O(1)\) non-E deliveries | **GAP.** The exact number is \(1+b_u\). Only its cumulative B-contribution is controlled by (38). |
| Lines 45–46: “3-multiples’ counters frozen” | **WRONG.** Only \(C(3)\) is frozen. For example, the actual tick \([13,32)\) contains visits to \(6\) at positions 20 and 25, changing \(C(6)\) while \(U=3\). |
| Lines 47–49: consecutive-output runs between proper-divisor changes | **CORRECT**, with the precise bound (40) and the quantitative consequences (42)–(44). |
| Lines 49–50: remaining high-rank visits are bounded by (17) | **GAP.** ANS-029B (17) has fixed-rank quantifiers; it provides no aggregate estimate for growing ranks. |
| Lines 50–51: average tick upper bound \(u^{1-\delta}\) | **NOT PROVED.** The missing aggregate estimate is explicitly (49). |

## 9. Scope, searches, and remaining gap

The final verification audit was performed at **2026-12-06 10:57:32 JST**, read from `TZ=Asia/Tokyo date`.

The prior-work search used:

- `"A384336" infinitely`;
- `site:arxiv.org "A384336"`;
- `site:github.com/the-omega-institute/trureturing "A384336"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`.

The returned [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the full recurrence assertion as conjectural. The targeted searches did not surface a resolving proof. This was a limited indexed search, not an exhaustive repository audit; no priority claim is made.

The additional forced family \(4p\), the doubled-semiprime temporal theorem, and the strengthened supplier exclusions are proved above. The remaining obstacle is an aggregate one: neither the number of bounded-rank suppliers active in a tick nor the total contribution of growing-rank suppliers is controlled strongly enough to bound average tick length below order \(u\).
