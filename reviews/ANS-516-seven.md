> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the hand proof of note 16 §4(a), which replaces a computation in the proof that 7 or 12 occurs infinitely often in A384336. Line references refer to unpublished first versions; the published text is `notes/16_seven_disjunctions.md`. “S” and “B” are the unpublished supplement and the unpublished first version of the proof; both are merged into note 16 §§3–4. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

# Referee report

**Verdict: PROVED.** The supplement correctly proves (i) and (ii) for both \(e=13\) and \(e=14\). These statements suffice for the remaining argument; enumeration is unnecessary. There is one counter-list typo in the original §4(a), corrected by the supplement.

References below use **S** for the supplement and **B** for the first version of the proof.

## 1. Hand derivation

### Setup — CORRECT

S, line 7 supplies
\[
y_j=4+c_j+j,\qquad 0\le c_j\le4,
\]
with \(c_j\) nondecreasing, and four distinct delivery ranks
\[
j_1<j_2<j_3<j_4,\qquad c_{j_k}\ge k.
\]
Consequently \(y_j\) increases strictly, by at most \(5\) per step. Since \(y_1\le9\) and \(y_{j_4}\ge12\), the first rank \(r\) with \(y_r\ge11\) exists and satisfies \(r\ge2\).

### Case \(e=13\) — CORRECT

S, lines 9–17 are valid.

If \(y_r\ge15\), then \(y_{r-1}\le10\) and the increment bound force
\[
y_{r-1}=10,\qquad c_{r-1}=0,\qquad c_r=4.
\]
Thus \(r-1=6\), and monotonicity gives \(c_3=0\), producing the forbidden output \(y_3=7\).

Therefore \(y_r=13\), so
\[
c_r=9-r,\qquad c_{r-1}\le7-r.
\]
The possibilities are:

- \(r\le4\): \(c_r\ge5\), impossible.
- \(r\ge7\): nonnegativity of \(c_{r-1}\) forces \(r=7\) and \(c_6=0\), again producing \(y_3=7\).
- \(r=5\): \(c_5=4\), so a sixth visit would output the forbidden value \(14\). All four deliveries must therefore occur by rank \(5\). In particular \(j_3\le4\), contradicting \(c_4\le2\) and \(c_{j_3}\ge3\).

Hence
\[
r=6,\qquad c_6=3.
\]
Since \(y_5\le10\), we have \(c_1,\ldots,c_5\le1\). Avoiding \(y_3=7\) forces \(c_3=1\), while avoiding \(y_2=7\) forces \(c_2=0\). Thus **\(c_1=0\)**.

The second delivery has \(j_2\ge6\), so \(j_3,j_4\ge7\). Rank \(7\) exists, and
\[
y_7=11+c_7,\qquad c_7\ge3.
\]
Because \(14\) is forbidden, \(c_7=4\). Monotonicity then gives \(c_{j_3}=c_{j_4}=4\). This proves **at least two deliveries at \(C(q)=4\)**.

### Case \(e=14\) — CORRECT

S, lines 19–23 are valid. The compressed exclusion in line 22 can be written explicitly as follows.

The first output at least \(11\) is \(14\) or at least \(15\). An output above \(15\) cannot follow an output at most \(10\). An output equal to \(15\) forces the same \(0\)-to-\(4\) jump as above and hence the forbidden \(y_3=7\).

Thus
\[
y_r=14,\qquad c_r=10-r,\qquad 0\le c_{r-1}\le7-r.
\]
The bound \(c_r\le4\) gives \(r\ge6\), while the predecessor inequality gives \(r\le7\). If \(r=7\), then \(c_6=0\), again forcing \(y_3=7\). Therefore
\[
r=6,\qquad c_6=4.
\]
Here the negative quantity for \(r\ge8\) in line 22 is the **upper bound on \(c_{r-1}\)**.

As before, \(c_1,\ldots,c_5\le1\), and avoiding \(7\) gives **\(c_1=0\)**. Moreover \(j_2,j_3,j_4\ge6\), where the counter is already \(4\). Thus **at least three deliveries occur at \(C(q)=4\)**.

No substantive gap remains in either case.

## 2. Sufficiency for §4(c)–(d)

**CORRECT.** Statement (i) feeds §4(c); statement (ii) feeds §4(d). The complete visit history and the exact ranks \(7,8\) are unnecessary.

By (i), the first visit of \(2q\) occurs before the first visit of \(q\), and its successor is \(5\). Counting these distinct successor positions gives
\[
Z_N\ge\pi(U_N)-O(1).
\]
Together with `Six.clock_UZ` and elementary prime estimates, this yields
\[
\min(f_3,f_4,f_5)\gg \frac{U}{\log^2U}.
\]
The pair argument in §4(b) gives, at every sufficiently large horizon,
\[
L=\min(f_3,f_4,f_5,f_e)
   =O(\sqrt U\,\log^2U).
\]
Consequently \(f_e=L\) eventually, and \(e\) delivers every sufficiently large prime last.

For precise timing, let \(t\) be the **source position** at which \(e\) outputs \(q\); thus \(a(t+1)=q\) and \(f_e(t)=q\). Every visit of \(2q\) with \(C(q)=4\) occurs after this last delivery of \(q\).

By (ii), at least two distinct emitters deliver \(2q\) at such visits. At least one of them, say \(M\), belongs to \(\{3,4,5\}\). At time \(t\), this emitter has not yet delivered \(2q\). Its increasing stream therefore satisfies
\[
\min(f_3,f_4,f_5)(t)\le f_M(t)<2q=2f_e(t)=2L_t.
\]
Combining the bounds gives
\[
\frac{U_t}{\log^2U_t}\ll \sqrt{U_t}\,\log^2U_t,
\]
which is impossible as \(U_t\to\infty\). The relevant delivery times tend to infinity with \(q\), so the eventual bounds apply.

Thus the supplement removes the enumeration dependency. Theorem B can be presented as a hand proof using the cited existing Lean results, the unconditional prime-passage argument of note 13 §3.2, and standard elementary prime estimates. This does **not** assert that Theorem B itself has been formalized in Lean.

## 3. Original typo and independent numerical comparison

**WRONG, minor and repaired:** B, line 34 gives the counter list
\[
(0,0,1,1,1,3,4,4)
\]
without distinguishing the two cases. For \(e=14\), the sixth counter must instead be \(4\):
\[
\begin{array}{c|c|c}
e&\text{counter history}&\text{output history}\\ \hline
13&(0,0,1,1,1,3,4,4)&(5,6,8,9,10,13,15,16)\\
14&(0,0,1,1,1,4,4,4)&(5,6,8,9,10,14,15,16)
\end{array}
\]
S correctly distinguishes them.

**Numerical check:** An independent program, `check_history.py`, enumerated all nondecreasing counter prefixes through length \(9\), testing every possible assignment of four delivery ranks. With \(17\) also forbidden—as follows from \(17\notin S_E\)—it found exactly the histories above. In each case the possible delivery ranks were
\[
(3,6,7,8),\quad(4,6,7,8),\quad(5,6,7,8).
\]
These give respectively two and three deliveries at counter \(4\), agreeing with the hand proof. The computation is supplementary evidence, not a premise of the proof.
