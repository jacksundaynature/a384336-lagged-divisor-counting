> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the corrected proof that 7 or 12 occurs infinitely often in A384336, the proof for 7, 10, 11 or 13, and a draft of note 16. Line references refer to unpublished versions; the published text is `notes/16_seven_disjunctions.md`. After the report the two clarifications of its §3 were made in note 16, the review status was updated, and the names of the Lean files, a paragraph on the checks in `LSevenCtl`, a paragraph on related work and instructions for the program were added; these additions were not reviewed. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. Of the programs named in the report only `check_note16.py` is included.

# Referee report

**Theorem B v2: PROVED. Corollary C: PROVED. The tables and numerical counts are CORRECT.** The new proofs require no exhaustive computation. Note 16 correctly distinguishes the Lean theorem, the paper proofs, and the numerical checks, subject to the small scope clarification below.

References:

- **B**: the corrected proof of Theorem B (second version of the manuscript, unpublished).
- **N**: a draft of note 16.
- **Old C**: the first version of Corollary C (unpublished).

## 1. Theorem B v2

| Step | References | Verdict |
|---|---|---|
| Recurrence, emitter reduction, and output formulas | B:17–38; N:23–72 | **CORRECT** |
| Three-emitter case | B:40–45; N:111–117 | **CORRECT** |
| Fourth emitter other than 13 or 14 | B:47–53; N:119–125 | **CORRECT** |
| Hand proof of properties (i), (ii) | B:57–74; N:131–151 | **CORRECT** |
| Corrected history table | B:78–81; N:155–158 | **CORRECT** |
| Pair bound using \(\ell_N\) | B:83–95; N:160–178 | **CORRECT** |
| Core-emitter lower bounds | B:97–102; N:180–187 | **CORRECT** |
| Final contradiction at the delivery source time | B:104–108; N:189–196 | **CORRECT** |

### The two corrections are applied correctly

**Counter list.** At the sixth visit in the \(e=14\) case, the counter must be \(c_6=4\), giving \(4+4+6=14\). The corrected histories are exactly

\[
\begin{array}{c|c|c}
e&C(q)&\text{outputs}\\ \hline
13&(0,0,1,1,1,3,4,4)&(5,6,8,9,10,13,15,16)\\
14&(0,0,1,1,1,4,4,4)&(5,6,8,9,10,14,15,16).
\end{array}
\]

The uniqueness assertion uses the additional prohibition of 17. Properties (i) and (ii) are proved without that additional prohibition.

**Horizon.** The replacement
\[
\ell_N=\min_{d\in E}C_N(d)
\]
repairs the earlier argument. For every sufficiently large \(x\le\ell_N\), each emitter has delivered \(x\) by position \(N-1\): its visits through \(N-2\) number at least \(C_N(d)-2\), and its eventual output shift is at least 2.

Thus both prime lifetimes are complete by \(N-1\) for sufficiently large primes \(p<q\le\ell_N\). The first visit of \(pq\) must precede their joint completion, because otherwise it outputs 11. Its successor is therefore counted by horizon \(N\), and belongs to
\[
\{3,4,5,6,8,9,10\}.
\]
Distinct prime pairs give distinct successor positions. This proves the displayed pair inequality at **every sufficiently large horizon**.

Using the stated proper-divisor counts and (K2), (K3), its right side is \(O(U\log^2U)\). Consequently,
\[
\ell_N=O(\sqrt U\log^2U).
\]

### The hand proof correctly replaces enumeration

For \(e=13\), the first output at least 11 must occur at rank 6 with \(c_6=3\). The preceding counters are at most 1; avoiding 7 forces \(c_2=c_1=0\). The third and fourth deliveries occur at ranks at least 7, where avoiding 14 forces \(c=4\).

For \(e=14\), the corresponding rank is 6 with \(c_6=4\). Again \(c_1=0\), and the second, third and fourth deliveries occur with \(c=4\).

These arguments establish precisely the two properties needed later, without assuming a bound on history length.

### The citation correction is right

**CORRECT:** B:24 and N:42–43 cite the inequality inside the paper proof of note 13 §3.2.

In the public copy of `13_five_infinite.md`, lines 110–115 establish, unconditionally,
\[
\pi(F_N(x)-1)\le U_N+3+P_N(x).
\]
The proof allows outputs through \(N+1\), counts their distinct prime values using subsequent visits of 3 through \(N+2\), and absorbs the two extra positions into the constant.

Prime inversion therefore gives
\[
C_N(x)\ll
\bigl(U_N+3+P_N(x)\bigr)
\log\bigl(U_N+3+P_N(x)\bigr).
\]

By contrast, `Landing/LCross2.lean:43–44`, `Cross.inv_uncond`, exports an estimate with \(R_N=O(\log N)\). That exported conclusion alone does not supply the required logarithm in \(U\). The revised citation accurately identifies the stronger input actually used.

### The final times are compatible

At a sufficiently late source position \(t\) with
\[
a(t)=e,\qquad a(t+1)=q,
\]
the estimates apply with \(N=t\). They show that each core frontier exceeds \(q=f_e(t)\), so the landing at \(t+1\) is the fourth and last visit of \(q\).

Property (ii) then forces a core emitter \(M\) to deliver \(2q\) later, implying \(f_M(t)<2q\). Together with the upper and lower bounds, this gives
\[
c\,\frac{U_t}{\log^2U_t}
<
2q
=
O(\sqrt{U_t}\log^2U_t),
\]
which is impossible as \(U_t\to\infty\).

There is no remaining horizon gap.

## 2. Corollary C

**PROVED:** N:200–253 gives a complete paper proof that at least one of \(7,10,11,13\) occurs infinitely often.

Assuming all four values finite leaves three emitters, or a fourth emitter \(e=14\), or \(e\ge17\). This exhausts the possibilities because \(e\) cannot be divisible by 3, 4 or 5.

### Three emitters — CORRECT

**Infinitely many primes with four visits, N:205–216.** Choose a sufficiently large such \(p_0\). For \(p_0q\),
\[
y_j=6+c_j+j.
\]
The first table and monotonicity force any history with at least three visits to begin
\[
c=(1,1,3).
\]
A fourth visit is impossible. Thus only one visit has \(c\ge2\), whereas three deliveries require two distinct such visits. Contradiction.

**Only finitely many primes with four visits, N:218–230.** Sufficiently large primes have exactly three visits. Now
\[
y_j=5+c_j+j,\qquad c_j\le3.
\]
The second table forces a history with at least three visits to begin \((0,1,1)\); its only possible extension is \((0,1,1,3)\). Again, \(c\ge2\) holds at most once, contradicting three deliveries.

Both table arguments are complete.

### Fourth emitter — CORRECT

N:234–247 repairs the omissions in the old \(e=14\) case split.

Four deliveries require four visits and at least two distinct visits with \(c\ge3\). The table gives \(1\le c_3\le2\).

- If \(c_4=4\), a fifth visit is impossible because its allowed counter is at most 3. There is only one visit with \(c\ge3\), insufficient for four deliveries.
- The remaining possibility is \(c_4=1\), forcing
  \[
  (c_1,c_2,c_3,c_4)=(0,0,1,1).
  \]
- Two visits with \(c\ge3\) then require a fifth visit with \(c_5=3\) and a sixth with \(c_6=4\).

This excludes the previously omitted history
\[
(0,2,2,4),
\]
as well as \((0,0,2,4)\) and \((0,0,1,4)\): each stops after four visits and has only one counter at least 3.

**Old C:35 contains a GAP:** the assertion that the canonical history follows after the preceding exclusions omitted these branches. **N:243–247 repairs that gap.**

For \(e\ge17\), 14 is forbidden, so \(c_6=4\) would produce the forbidden output 14. This eliminates the entire unbounded range \(e\ge17\) by a hand proof.

For \(e=14\), the forced prefix is
\[
(0,0,1,1,3,4).
\]
It establishes (i). Since counters at least 2 begin only at rank 5, the third and fourth deliveries occur at ranks at least 6, where \(c=4\); hence (ii).

The reuse of §4(b)–(d) at N:251–253 is valid. That argument uses the common inputs, four emitters, properties (i), (ii), finiteness of 7, and the prohibition of 11. It does not require finiteness of 12.

## 3. Note 16 as a public text

**CORRECT overall.**

- N:8–13 correctly identifies Theorem A as formalized, Theorem B and Corollary C as paper results, and the logical relations among them.
- N:37–49 correctly identifies their mathematical inputs.
- N:153 and N:269–274 correctly separate illustrative enumeration and sequence checks from the proofs.
- N:261–264 correctly limits the surviving local histories to necessary conditions; it does not claim their realizability.
- The text does not claim that 7 itself, or “7 or 10,” has been proved.

Two small clarifications would improve precision:

1. **N:66–67 needs an explicit scope qualifier.** The sentence beginning “For a fixed source…” should say:
   > For the source \(2q\), and for \(p_0q\) after the last visit of \(p_0\), let \(c_j=C(q)\).

   For an unrestricted source \(pq\), the increment also contains \(\Delta C(p)\). Every actual use in the proofs has the required scope, so this is an introductory wording issue rather than a substantive proof gap.

2. **N:255–257 should acknowledge the completed \(e=14\) exclusions**, alongside replacement of the computational \(e\ge17\) branch. The earlier \(e=14\) hand argument had the omission identified above.

The “not refereed” labels at N:10,198,255 and in the draft of the README rows (lines 7 and 12) accurately describe the submitted draft before this review. They can now cite this report as a completed AI review. B and C remain paper proofs, not Lean formalizations.

## 4. Computations and verification limits

### Supplied programs — NUMERICAL, CORRECT

I ran both submitted programs successfully. Running `check_note16.py` with the note path produced:

```text
table 4 rows: True
table 5 rows: True
table 6 rows: True
last column: True ; tables: 3
```

For a public-repository invocation, use:

```sh
python3 programs/check_note16.py notes/16_seven_disjunctions.md
```

The argument matters: lines 47–59 perform the table comparisons only when a path is supplied. The program prints comparison results; it does not make a failed comparison produce a nonzero exit status.

### Independent history audit — NUMERICAL

My separate implementation generated nondecreasing profiles using combinations with replacement and checked delivery assignments by explicit combinations of distinct visit indices.

It examined lengths **1 through 14**, using:

- **11,627** candidate profiles with counter cap 4;
- **3,059** candidate profiles with counter cap 3;
- **53** parameter cases;
- all **21** numerical table cells, including the additional column.

It reproduced the supplied program’s histories and the claimed exclusions. With 17 forbidden, the \(e=14\) Corollary C histories are exactly
\[
(0,0,1,1,3,4,4),\qquad
(0,0,1,1,3,4,4,4).
\]

These are finite checks. The hand arguments above establish the unrestricted conclusions.

### Independent sequence audit — NUMERICAL

I regenerated **1,000,001 terms**, checking source positions through **1,000,000**:

| Check | Comparisons | Violations |
|---|---:|---:|
| Direct count of earlier positions | 999 | 0 |
| Prime successor formula, primes \(\ge7\) | 140,919 | 0 |
| \(2q\) formula, \(q\ge7\) | 75,070 | 0 |
| \(pq\) formula, distinct primes \(p,q\ge7\) | 101,446 | 0 |

The \(2q\) and \(pq\) counts are unchanged when requiring the successor to lie within the first million terms. Thus N:273–274 is accurate.

Programs and outputs are retained as `independent_audit.py`, `independent_audit.json`, `independent_sequence.py`, `independent_sequence.json`, and the supplied-program logs.

**Verification limits.** I did not rerun Lean. The prior statement-fidelity report remains the context for Theorem A. I did not repeat the earlier external priority searches and make no novelty claim.
