> **Public-export note.** This referee report was written by an independent AI model (OpenAI Codex, model
> gpt-6-astra as reported by its CLI), not a human. It was asked to referee Lemmas E1–E6, Theorem E5 and §6 of notes/06_a384336_H2.md. It refers to the
> **first versions** of the notes; its line numbers refer to those versions, which have since been corrected (each
> correction in `notes/` is marked "corrected after an independent referee report"). The mathematics of the report
> is unchanged; only local file links and remarks about the computing environment were replaced or removed.

# Referee report: emitter lemmas and Theorem E5 for A384336

**Theorem E5 is CORRECT under H1.** The main results in §6 also survive scrutiny. There are initial-index errors in E2 and the displayed identity in Corollary 6.4, and several auxiliary claims need repairs. None invalidates Theorem E5 or the qualitative implication in Theorem 6.6.

All line references below refer to the first version of `notes/06_a384336_H2.md`. **CORRECT** means that an argument is supplied below, using the machine-checked results that the review request allowed. **GAP** identifies an unsupported step, with a repair where available. **WRONG** identifies a false statement as written.

## 1. Conventions and accepted inputs

The note uses zero-based indexing:
\[
a(0)=1,\qquad a(1)=2,\qquad
a(i+1)=\#\{j<i:a(j)\mid a(i)\}\quad(i\ge1).
\]
I use this convention in the proofs. The verification program instead uses the requested one-based convention \(A(n)=a(n-1)\).

The initial terms are
\[
1,2,1,1,2,4,5,3,3,4,6,7,3,5,4,7,4,8,9,6.
\]

I read the requested reduction using `git show upstream/main:reductions/oeis-a384336.R1.lean`; the inspected `upstream/main` commit was `e49b333098e13e030562f10232bcdb2367e9a9f8`. I accept H1 and the specified machine-checked results, including `prime_successor`, `square_successor`, `ranked_successor`, and `three_and_four_recur`.

Write
\[
c_i(d)=\#\{j<i:a(j)=d\}.
\]
Every occurrence of a value \(x\ge3\) follows all three occurrences of \(1\) and both occurrences of \(2\). Consequently,
\[
a(i)=x\ge3
\quad\Longrightarrow\quad
a(i+1)=3+2\mathbf1_{2\mid x}
       +\sum_{\substack{d\mid x\\d\ge3}}c_i(d).
\tag{1}
\]
The restriction \(x\ge3\), or an equivalent late-index restriction, matters.

## 2. Lemma E1: CORRECT; its unrestricted concluding sentence is WRONG

**L38:**
> “If a(i) = a(i′) = v with 2 ≤ i < i′, then a(i′+1) ≥ a(i+1) + 1.”

For any \(1\le i<i'\) with \(a(i)=a(i')=v\), subtracting the defining counts gives
\[
a(i'+1)-a(i+1)
=\#\{j:i\le j<i',\ a(j)\mid v\}.
\tag{2}
\]
The index \(j=i\) contributes, so the difference is at least one. This proves E1, with the slightly stronger hypothesis \(i\ge1\).

However, **L39** says:
> “So every value outputs every integer at most once.”

This is false if the prescribed seed transition is included. The value \(1\) outputs \(2\) twice:
\[
(a(0),a(1))=(1,2),\qquad (a(3),a(4))=(1,2).
\]

**Repair:** restrict the assertion to transitions with predecessor index \(i\ge1\), or to predecessor values \(v\ge3\). All emitter arguments satisfy the latter restriction.

## 3. Lemma E2: WRONG as written; repaired by excluding the seed transition

**L43–44:**
> “If a(i) = a(i′) = v with i < i′ consecutive visits of v, then”  
> \[
> a(i'+1)-a(i+1)-1
> =\#\{j:i<j<i',\ a(j)\text{ is a proper divisor of }v\}.
> \]

There is no lower bound on \(i\). Take consecutive occurrences of \(1\) at \(i=0\) and \(i'=2\). Then
\[
a(3)-a(1)-1=1-2-1=-2,
\]
whereas the right side is zero. Interpreting subtraction as truncated natural subtraction does not rescue the statement: its intended difference-of-counts derivation is an integer identity.

**Repair:** require \(i\ge1\), or simply \(v\ge3\) for the applications here.

Under that restriction, (2) applies. The term \(j=i\) contributes one. No intermediate term equals \(v\), because the visits are consecutive. Thus every remaining divisor contribution is from a proper divisor, proving the repaired identity.

## 4. Corollary E3: CORRECT

### E3(a): emitters eventually output consecutive integers

**L49–51:**
> “After the last visit of a proper divisor … consecutive visits of e output consecutive integers. So e outputs every sufficiently large integer exactly once.”

An emitter \(e\) has finitely many proper divisors, and each has finite total multiplicity. Choose a time after all their occurrences. At consecutive visits of \(e\) beyond that time, the right side of the repaired E2 is zero. Hence successive outputs differ by exactly one.

There are infinitely many such visits. Their outputs therefore form an infinite consecutive tail. E1 prevents repetitions among all outputs of \(e\), so every sufficiently large integer is output exactly once.

### E3(b): recurring non-emitters skip infinitely many integers

**L52–55:**
> “A recurring v ∉ E has a recurring proper divisor d ≥ 3 … So v skips infinitely many integers.”

Let the visits of \(v\) be
\[
t_1<t_2<\cdots.
\]
Every occurrence of \(d\) after \(t_1\) lies in exactly one open interval \((t_j,t_{j+1})\). There are infinitely many such occurrences in total. E2 shows that each contributes one to the number of integers skipped between the corresponding outputs of \(v\).

These output gaps are disjoint because E1 makes the outputs strictly increasing. Thus infinitely many distinct integers are skipped.

The wording at L54 must be understood **across all consecutive-visit intervals**, not as infinitely many visits inside one fixed finite interval.

### The exact finite identity behind the numerical examples

For the visits \(t_1<\cdots<t_h\) of \(v\ge3\) through a finite horizon,
\[
\begin{aligned}
& a(t_h+1)-a(t_1+1)-(h-1)\\
&\qquad=
\sum_{\substack{d\mid v\\3\le d<v}}
\#\{j:t_1<j<t_h,\ a(j)=d\}.
\end{aligned}
\tag{3}
\]
This follows by summing E2. Divisors \(1,2\) contribute nothing between these visits.

Accordingly, **L65–66**:
> “For 6 and 9 the skips equal the number of visits of 3”

needs an interval qualification. The skips equal the visits of \(3\) **strictly between the first and last counted visits of the relevant value**, not all visits of \(3\) through the observation horizon.

The independent computation gives a concrete distinction at 200,000 terms: there are 1,100 visits of \(3\), but 1,098 skips for \(6\) and 1,097 for \(9\).

## 5. Proposition E4: CORRECT

**L68–69:**
> “For every finite F ⊆ E there is x₀ such that m(x) ≥ |F| for every x ≥ x₀.”

For each \(e\in F\), E3(a) supplies a threshold \(x_e\) beyond which \(e\) outputs every integer. Take
\[
x_0=\max_{e\in F}x_e
\]
when \(F\ne\varnothing\); the empty case is immediate.

For each \(x\ge x_0\), every \(e\in F\) supplies an occurrence of \(x\). These occurrences have distinct predecessor times, because the predecessor values are distinct. Thus \(m(x)\ge |F|\).

## 6. Proposition E6: CORRECT under the standing assumption H1

**L92–97:**
> “Suppose |E| = c < ∞.”

H1 implies that \(3\) and \(4\) recur. Both are emitters, so \(c\ge2\).

### E6(a)

> “All but finitely many x have m(x) ≥ c.”

Apply E4 with \(F=E\).

### E6(b)

> “{3, 4, …, c+2} ⊆ R.”

For each \(0\le j<c\), E6(a) implies that infinitely many odd primes have at least \(c\ge j+1\) visits. By `ranked_successor`, \(j+3\) recurs. This gives precisely the stated interval.

### E6(c)

> “E ∩ [3,c+2] = {4} ∪ {odd primes ≤ c+2}, so c ≥ π(c+2).”

Every value in this interval recurs by E6(b). An odd prime has no proper divisor at least \(3\), and \(4\) has only \(1,2\) as proper divisors, so these values are emitters.

Every other composite \(v\) in the interval has a proper divisor \(d\ge3\): an odd prime factor if one exists, or \(4\) if \(v\) is a power of two at least \(8\). Since \(d<v\le c+2\), E6(b) makes \(d\) recurrent. Therefore \(v\) is not an emitter.

The displayed set has \(\pi(c+2)\) elements: it replaces the prime \(2\) by \(4\). Hence the cardinality inequality follows.

### E6(d)

> “Each large prime p has exactly c visits from emitters…”

For sufficiently large \(p\), E3(a) gives one output of \(p\) from each emitter. E1 gives at most one output from each emitter. Thus the total is exactly \(c\).

Any additional occurrence has a predecessor outside \(E\), which is either recurrent and not an emitter, or non-recurring.

The proof citation at **L104**, “E1 for each emitter,” supplies only the upper bound. E3(a) supplies the lower bound. This is an immediate completion of the proof.

## 7. The world \(W_r\): CORRECT

**L202–206:**
> “W_r: all but finitely many odd primes satisfy m(p) ≤ r.”

If the root fails, choose \(m\ge3\) of finite multiplicity and put \(r=m-3\). Were infinitely many odd primes to have more than \(r\) visits, `ranked_successor` would make \(m\) recur. Hence \(W_r\) holds.

Conversely, \(W_r\) is incompatible with every odd prime recurring, so it implies failure of the root.

Under H1, \(3,4\) recur, so a failing value can be chosen only with \(m\ge5\), giving \(r\ge2\).

The additional conclusion
\[
|E|=c\le r
\]
also follows directly from E4. If \(E\) contained \(r+1\) distinct emitters, all sufficiently large primes would have at least \(r+1\) visits, contradicting \(W_r\).

Thus the equivalence between failure of the root and the existence of a world \(W_r\), and the stated consequences of E6 within that world, are correct.

## 8. The comparison table in §6.1: GAP in some explanations; its main diagnosis is correct

I compared the table with `08b_scope.md` §1–2 and the lag-one adaptation in `03_theorem.md`.

- **L218, basic counter properties:** correct after excluding the seed transition from pair injectivity. The unrestricted pair \((1,2)\) repeats, as shown above. The lag-one adaptation already accounts for exceptional seed pairs.
- **L219, recurrence implies a cofinite range:** correct by E3(a), using a least recurring value. Here H1 gives the stronger fact that \(3\) recurs and outputs every integer at least \(3\).
- **L220, infinitely many minimal values:** the conclusion is correct, since every odd prime occurs and has no non-unit proper divisor.

However, L220 also says:
> “First visits of minimal values output 3 or 5, both in R.”

**GAP:** the stated inputs establish \(3,4\in R\), not \(5\in R\). The argument does not need recurrence of \(5\).

**Repair:** say that first visits of odd primes output \(3\), and \(3\in R\). This already explains why the original finite-minimal-values argument cannot be used.

- **L221, absence of eventual residue-class confinement:** correct. Cofiniteness of the range proves this for every fixed modulus. “Every odd prime is minimal” alone is not a proof about every residue class.
- **L222, failure of a uniform run bound for emitters:** correct, since an emitter has an infinite tail of consecutive outputs.
- **L223–225, replacement multiplicity and successor bounds, but only \(o(N)\) small-value counts:** correct with the qualifications in the following sections.
- **L226–227, the remaining counting obstruction:** correct. The cited lag-one adaptation retains the polynomial lower count of low-\(\Omega\) times after seed corrections. Such a lower bound does not contradict an \(o(N)\) upper bound, and it does not supply avoidance of an arbitrary finite divisor set.

Thus the proposed replacement chain is valid, but the table should not claim recurrence of \(5\).

## 9. Slot Lemma 6.2: CORRECT

**L234–235:**
> “Let x ≥ 3 and B ≥ Π_N(x). Let p₁ < … < p_{B+1} be any B+1 integers > B+5…”

At the first visit of \(x\), equation (1) gives
\[
y_1(x)\le5+\Pi_N(x)\le B+5.
\]
Between its first and last relevant visits, equation (3) shows that at most \(B\) integers are missing from its output interval.

If its last output reaches \(p_{B+1}\), all \(B+1\) specified targets lie in that interval. At least one is therefore output.

I also inspected the statement of `slot_lemma` in `LA384336.lean`. It allows any \(B+1\) distinct targets in \([5,\text{current output}]\), which is stronger than the note’s version. Its horizon is expressed in terms of predecessor times, with their successors evaluated at the next index. That convention avoids an observation-boundary ambiguity.

## 10. Corollary 6.2′: CORRECT, including infinite multiplicities

**L243–244:**
> “Then #{x ≥ 3 : Π(x) ≤ B and m(x) ≥ Z_B − 2} ≤ r(B+1).”

The selected primes exist because \(W_r\) leaves only finitely many odd primes with multiplicity greater than \(r\).

For any qualifying \(x\), take its first \(Z_B-2\) visits. Every output of \(x\ge3\) is at least \(3\), and successive outputs increase by at least one. Therefore the last of these outputs is at least
\[
3+(Z_B-2)-1=Z_B.
\]
At a finite horizon containing these visits, \(\Pi_N(x)\le\Pi(x)\le B\). The Slot Lemma forces \(x\) to output one of the selected primes.

For each selected prime \(p_i\), distinct predecessor values producing it give distinct occurrences of \(p_i\). There are at most \(m(p_i)\le r\) such values. Taking the union over \(B+1\) primes gives the bound.

**Proof clarification:** L245 should not use a lifetime “last output” when \(m(x)=\infty\). The finite collection of visits above resolves this completely.

## 11. Theorem 6.3, \(A_k\): CORRECT

**L253–254:**
> “For every k ≥ 1 there are a finite set X_k … and a constant C_k such that … m(x) ≤ C_k.”

Choose integer constants throughout.

For \(k=1\), every \(x\ge3\) with \(\Omega(x)\le1\) is an odd prime. Set
\[
X_1=\{p:\ p\text{ odd prime},\ m(p)>r\},\qquad C_1=r.
\]
The set is finite by \(W_r\).

Suppose the result is established for \(k-1\). Let \(x\) have \(\Omega(x)=k\) and no divisor in \(X_{k-1}\). Every proper divisor \(d\ge3\) has \(\Omega(d)\le k-1\) and also avoids \(X_{k-1}\). Thus
\[
m(d)\le C_{k-1}.
\]
Since \(\tau(x)\le2^k\),
\[
\Pi(x)\le B_k:=2^kC_{k-1}.
\]
Corollary 6.2′ shows that only finitely many such \(x\) can satisfy
\[
m(x)\ge Z_{B_k}-2.
\]
Adjoin those values themselves to \(X_{k-1}\), forming \(X_k\), and take
\[
C_k=\max(C_{k-1},Z_{B_k}).
\]
The remaining values of level \(k\) satisfy the bound; lower levels remain covered by induction.

### Auxiliary assertion at L264: GAP, readily repairable

> “Every recurring value with Ω ≤ k has a divisor in X_k; in particular E ∩ {Ω ≤ k} ⊆ X_k.”

The first clause is correct by contraposition of Theorem 6.3.

The “in particular” does not follow. An emitter can have a **non-recurring** proper divisor belonging to \(X_k\): the construction puts sufficiently high finite-multiplicity exceptions into \(X_k\) as well. Thus having a divisor in \(X_k\) need not mean belonging to \(X_k\).

**Repair:** enlarge \(X_k\) by \(E\cap\{\Omega\le k\}\). This set is finite in \(W_r\), and enlarging \(X_k\) preserves the theorem. Alternatively, delete the second clause.

## 12. Corollary 6.4 and its examples

### The displayed equality: WRONG at the initial indices

**L266–267:**
> “If Ω(a(n)) ≤ k and no divisor of a(n) lies in X_k, then  
> a(n+1) = 3 + 2[2 | a(n)] + Σ …”

At \(n=0\), \(a(0)=1\), so the hypotheses hold for every \(k\ge1\), since \(X_k\subseteq\mathbb Z_{\ge3}\). The claimed right side is \(3\), while \(a(1)=2\).

**Repair:** require \(a(n)\ge3\), or \(n\ge5\). Also define the otherwise unspecified \(c_n(d)\) to count occurrences strictly before \(n\).

Under this repair, equation (1) applies. Every divisor \(d\ge3\) of \(a(n)\) satisfies the hypotheses of Theorem 6.3, giving
\[
c_n(d)\le m(d)\le C_k.
\]
There are at most \(2^k\) divisors, so
\[
a(n+1)\le5+2^kC_k=V_k.
\]
The upper bound alone also covers the exceptional initial indices, whose successors are at most \(4\).

### Prime-square consequence: CORRECT

**L270:**
> “All but finitely many prime squares p² have m(p²) < Z_r.”

Apart from finitely many exceptional primes, \(m(p)\le r\). For odd primes,
\[
\Pi(p^2)=m(p)\le r.
\]
Corollary 6.2′ gives the stronger conclusion
\[
m(p^2)<Z_r-2
\]
apart from finitely many squares. The square \(4\) is one additional harmless exception.

### Semiprime consequence: GAP

**L271:**
> “All but finitely many semiprimes pq (p, q ∉ Q) have m(pq) < Z_{2r}.”

Being outside \(Q\) means finite multiplicity, not multiplicity at most \(r\). There may be finitely many non-recurring exceptional primes \(p_0\) with \(m(p_0)>r\). Their products \(p_0q\) form infinitely many semiprimes, so they cannot simply be discarded as finitely many exceptions. The bound \(\Pi(pq)\le2r\) has not been established for this family.

Two valid repairs are available:

1. Restrict to primes satisfying \(m(p),m(q)\le r\). Then Corollary 6.2′ applies with \(B=2r\).
2. Retain \(p,q\notin Q\), but choose a finite constant \(M\ge2,r\) bounding the multiplicities of all non-recurring primes. Such an \(M\) exists because only finitely many primes exceed \(r\). Then use \(B=2M\) and conclude
   \[
   m(pq)<Z_{2M}-2
   \]
   apart from finitely many semiprimes.

This is a gap in the stated derivation, not a demonstrated counterexample in A384336.

## 13. Lemma 6.5: CORRECT

**L275–276:**
> “Σ_{3 ≤ y ≤ V} m_N(y) ≤ 5 + (V−2)·P_N(V) … Given H1, P_N(V)=o(N).”

### The finite inequality

Consider an occurrence of \(y\in[3,V]\) and its predecessor \(x\).

There are only five occurrences altogether of predecessor values \(1,2\), accounting for at most five exceptional successor occurrences.

For \(x\ge3\), E1 implies that \(x\) outputs each integer at most once. If it outputs some \(y\le V\), its first output is also at most \(V\). Hence \(x\) is counted by \(P_N(V)\), and contributes at most \(V-2\) outputs in \([3,V]\). This proves the inequality.

### The density-zero conclusion

Fix \(Y\), and let \(\mathcal P_Y\) be the primes in \((K_0,Y]\), with \(K_0\) enlarged to at least \(2\). Under H1, every sufficiently large integer occurs, so all primes in \(\mathcal P_Y\) have occurred by some finite time \(T_Y\).

If \(x\) first occurs after \(T_Y\), every \(p\in\mathcal P_Y\) dividing \(x\) supplies an earlier divisor occurrence. Therefore
\[
\text{first output of }x
\ge3+\#\{p\in\mathcal P_Y:p\mid x\}.
\]
A first output at most \(V\) forces at most \(h=V-3\) such prime divisors.

Sequence values first seen by time \(N\) are at most \(N+2\). Thus
\[
P_N(V)\le T_Y+1+
\#\{x\le N+2:\#\{p\in\mathcal P_Y:p\mid x\}\le h\}.
\tag{4}
\]

The integer set on the right is periodic modulo
\[
M_Y=\prod_{p\in\mathcal P_Y}p.
\]
Its density is
\[
\rho_Y=
\prod_{p\in\mathcal P_Y}\left(1-\frac1p\right)
\sum_{\substack{S\subseteq\mathcal P_Y\\|S|\le h}}
\prod_{p\in S}\frac1{p-1}.
\]
Writing \(u_Y=\sum_{p\in\mathcal P_Y}1/(p-1)\), the sum is at most \((1+u_Y)^h\). Since
\[
\sum_{p\in\mathcal P_Y}\frac1p\longrightarrow\infty,
\qquad
u_Y=\sum_{p\in\mathcal P_Y}\frac1p+O(1),
\]
the product times this fixed-degree polynomial tends to zero.

For fixed \(Y\), periodic counting in (4) gives
\[
\limsup_{N\to\infty}\frac{P_N(V)}N\le\rho_Y.
\]
Now let \(Y\to\infty\). This proves \(P_N(V)=o(N)\), and consequently
\[
\sum_{3\le y\le V}m_N(y)=o(N).
\]

The order of limits is essential: fix \(Y\), let \(N\) grow, and only then increase \(Y\). No quantitative frontier rate is needed.

The rate paragraph at **L286–288** is separate and explicitly conditional on R3. Its admitted missing transfer must not be treated as a proof of R3 for A384336.

## 14. Theorem 6.6: CORRECT as an implication

**L292–295:**
> “Assume H1. If the root fails, then for every k ≥ 1 there is a finite S_k … with G_{S_k}^k(N)=o(N).”

If the root fails, §6.0 supplies \(W_r\). For each fixed \(k\), choose \(S_k=X_k\) from Theorem 6.3.

Every counted index whose value is at least \(3\) has successor at most \(V_k\), by the repaired Corollary 6.4. Distinct indices have distinct successor indices. The five occurrences of \(1,2\) contribute only a constant. Hence
\[
G_{X_k}^k(N)
\le5+\sum_{3\le y\le V_k}m_{N+1}(y)
=o(N)
\]
by Lemma 6.5.

The stated reformulation is the contrapositive. Since \(G_S^k(N)/N\) is nonnegative and bounded, failure of convergence to zero is equivalent to positive limsup. Thus
\[
\exists k\ \forall\text{ finite }S,\quad
\limsup_N\frac{G_S^k(N)}N>0
\]
implies the root, and therefore H2.

The later numerical evidence against this density premise does not invalidate the implication. It means the proposed premise lacks support as a route to H2. Finite numerical evidence alone is not a proof of the asserted asymptotic falsity or mathematical vacuity.

## 15. Independent numerical attack

The program is `programs/referee/check_emitters.py`. The main recorded output is `programs/referee/check_results.json`, with the initial-index counterexamples additionally recorded in `programs/referee/early_counterexamples.json`.

The implementation imports no project sequence code. It generates terms from the recurrence by grouping earlier indices according to their values. A separate literal implementation scans every earlier index directly and agrees through the first **3,000 terms**.

The main run generated \(A(1),\ldots,A(200001)\), examining predecessor visits through **\(N=200000\)** with their successors available.

| Check | Range or count | Result |
|---|---:|---|
| Literal versus grouped recurrence | First 3,000 terms | Exact agreement |
| Definitional successor count | 199,999 transitions | Passed |
| Repaired E1 and E2 | 191,045 consecutive-visit pairs | Passed |
| Identity (1), predecessor value at least \(3\) | 199,995 transitions | Passed |
| Odd-prime successor identity | 33,853 visits | Passed |
| Prime-square successor identity | 3,203 visits | Passed |
| Four-successor identity | 905 visits | Passed |
| Cumulative skip identity (3) | 8,952 distinct values at least \(3\) | Passed |
| Zero skips for odd primes and \(4\) | 1,101 distinct values | Passed |

Checking consecutive pairs suffices to imply strict increase for arbitrary ordered pairs in the tested prefix.

The unrestricted statements produced exactly the following initial exceptions:

- E2 fails for consecutive occurrences of \(1\) at one-based indices \(1,3\): left side \(-2\), right side \(0\).
- The pair \((1,2)\) repeats at predecessor indices \(1,4\).
- The unrestricted equality in Corollary 6.4 fails at all five initial indices with predecessor value \(1\) or \(2\).

Selected finite skip counts were:

| Value | Visits through \(200000\) | Skipped integers between first and last outputs |
|---:|---:|---:|
| 3 | 1,100 | 0 |
| 4 | 905 | 0 |
| 5 | 804 | 0 |
| 6 | 778 | 1,098 |
| 8 | 717 | 899 |
| 9 | 696 | 1,097 |
| 12 | 611 | 2,764 |
| 24 | 466 | 4,070 |
| 36 | 402 | 4,569 |

Additional checks:

- Slot Lemma at horizons \(100,1000,10000,200000\), for every \(B=0,\ldots,12\), using the first \(B+1\) primes greater than \(B+5\): **4,606 qualifying cases**, all passed.
- Lemma 6.5’s finite inequality at the same horizons, for every \(V=3,\ldots,40\): **152 inequalities**, all passed.

These are **numerical finite-prefix results**. They do not establish infinite recurrence, membership in \(E\) beyond the accepted theoretical results, \(W_r\), or a density asymptotic.

No Lean compilation was run.

## 16. Final verdict on Theorem E5: CORRECT

**L73–77:**
> “Given H1, the following are equivalent: H2; every m ≥ 3 occurs infinitely often; E is infinite; infinitely many odd primes occur infinitely often.”

Here is a complete argument.

1. **H2 implies the root.**  
   Under H1, \(3\) recurs and infinitely many odd primes have at least two visits. Let
   \[
   P_j=\{p:\ p\text{ is an odd prime and }m(p)\ge j\}.
   \]
   Thus \(P_2\) is infinite. For each \(j\ge2\),
   \[
   P_j\setminus P_{j+1}
   =\{p:\ p\text{ is an odd prime and }m(p)=j\},
   \]
   which is finite by H2. Induction gives infinitely many primes in every \(P_j\), \(j\ge2\). Applying `ranked_successor` gives recurrence of every value at least \(4\); recurrence of \(3\) was already supplied by H1. This is also the machine-checked implication `R1.main`.

2. **The root implies infinitely many recurring odd primes.**  
   Every odd prime is at least \(3\), and there are infinitely many odd primes.

3. **Infinitely many recurring odd primes imply infinitely many emitters.**  
   An odd prime’s only proper positive divisor is \(1\), which has finite multiplicity. Hence every recurring odd prime is an emitter.

4. **Infinitely many emitters imply H2.**  
   Fix \(r\ge2\), and select \(r+1\) distinct emitters. E4 gives a threshold beyond which every integer, and hence every odd prime, has at least \(r+1\) occurrences. Therefore primes of total multiplicity exactly \(r\) all lie below that threshold and form a finite set.

The initial-index corrections to E1–E2 do not affect these arguments, because every emitter is at least \(3\). The auxiliary gaps in §6 are likewise absent from this proof.

**Theorem E5 is proved under H1. It establishes the requested equivalence; it does not establish H2 itself.**