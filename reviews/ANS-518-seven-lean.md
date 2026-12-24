> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the Lean theorem `FactorCounting.Seven.seven_ten_or_twelve` (note 16 §2). The referee did not run Lean. The files `A7Hist`, `A7Base`, `A7` and `A7Ctl` are published as `LSevenHist`, `LSevenBase`, `LSeven` and `LSevenCtl` in `lean/Landing/`, with changed import lines and one changed file name in a comment, and without the lines that print the axioms; the line numbers refer to the old files. The accompanying note is not published; note 16 §2 replaces it. Line references to other reports refer to their first versions. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

**Verdict: CORRECT.** The theorem states exactly the requested unconditional assertion for the same sequence used by `five_infinite` and `six_infinite`. Both descriptions of the changed proof routes are accurate. The controls are correct, but establish necessity only within their stated abstract model.

Line references below use the reviewed Lean files, except where the accompanying note (unpublished) is specified.

1. **Statement fidelity — CORRECT**

   `A7.lean:15,20–21` expands to:

   ```lean
   theorem seven_ten_or_twelve :
       {i : ℕ | OMA.S_oeis_a384336.a i = 7}.Infinite ∨
       {i : ℕ | OMA.S_oeis_a384336.a i = 10}.Infinite ∨
       {i : ℕ | OMA.S_oeis_a384336.a i = 12}.Infinite
   ```

   There are no explicit or implicit mathematical hypotheses, sequence parameters, or typeclass assumptions in this declaration. The finiteness hypotheses introduced at `A7.lean:23–25` are internal assumptions for contradiction.

   The sequence identifier is exactly the one used in the published `Landing/LFinal.lean:458–464` for `FactorCounting.five_infinite` and `Landing/LSix.lean:47–52` for `FactorCounting.six_infinite`.

   The definition in `OMAStatements/S_oeis_a384336.lean:25–33` starts with `[1,2]` and appends the number of entries other than the last that divide the last. Consequently, writing \(A(i)=\texttt{OMA.S\_oeis\_a384336.a}\ i\),

   \[
   A(0)=1,\qquad A(1)=2,\qquad
   A(i+1)=\#\{j<i:A(j)\mid A(i)\}\quad(i\ge1).
   \]

   Thus \(A(i)\) is OEIS \(a(i+1)\). This shift preserves infinite occurrence, so the indexing explanation in the accompanying note, lines 16–17, is **CORRECT**.

2. **Proof infrastructure — CORRECT**

   | Reference | Assessment |
   |---|---|
   | `A7Base.lean:26–42`; `A7.lean:17` | `Emits v` means that visits to \(v\) output every sufficiently large integer. The established recurrence of \(3,4,5\) supplies these three emitters. |
   | `A7Base.lean:45–50,66–100` | Outputs at repeated visits to one value increase strictly. Choosing the latest delivery among a finite emitter set gives both occurrence counts at least the number of emitters. |
   | `A7Base.lean:108–128` | Under finiteness of \(7\), sufficiently large primes have at most four visits; hence any finite emitter set has cardinality at most four. |
   | `A7Base.lean:134–164` | The history construction uses inclusive occurrence counts and obtains \(y_j=4+c_j+j\), without an indexing discrepancy. |
   | `A7Base.lean:166–225` | The cutoff and large-prime choices ensure that **every** history output avoids the specified finite values. `setup` also produces two distinct delivery visits. |
   | `A7Hist.lean:24–89` | The three history lemmas have the stated hypotheses and conclusions. |
   | `A7.lean:26–84` | The emitter exclusions and final case split discharge the internal finiteness assumptions and establish the unconditional disjunction. |

   In particular, the bound \(c_j\le4\) is derived from finiteness of \(7\); it is not an additional hypothesis on the sequence. The `h7` parameter in the `fin7` section of `A7Base.lean` does not become an exported hypothesis of `seven_ten_or_twelve`.

3. **The \(e=13\) route — CORRECT**

   The description in the accompanying note, line 39, accurately distinguishes this proof from the paper’s delivery-capacity argument.

   In `A7.lean:68–77`, the emitter set is
   \[
   E=\{3,4,5,13\}.
   \]
   Finiteness of \(11\) and \(14\) makes those outputs forbidden. Applying `setup` supplies distinct indices \(j,j'\) with
   \[
   j,c_j\ge4,\qquad j',c_{j'}\ge3.
   \]
   Therefore their outputs satisfy
   \[
   y_j\ge12,\qquad y_{j'}\ge10.
   \]

   But `Hist.five`, at `A7Hist.lean:69–71`, says that every output exceeding \(9\) must occur at index \(5\), with counter \(4\). Both indices must therefore equal \(5\), contradicting their distinctness.

   This is a complete argument using two visits with outputs at least \(10\). It neither enumerates histories nor formalizes the paper’s claim that the candidate \((5,6,8,9,13)\) accommodates at most two deliveries. The latter description matches `ANS-513:112–132`.

4. **Merging \(e=14\) with the all-finite case — CORRECT**

   The final branch, `A7.lean:78–84`, assumes only that \(11\) and \(13\) are finite. It makes **no assumption** about whether \(14\) is finite or infinite.

   It uses just \(E=\{3,4,5\}\). Their last delivery gives a visit with \(j,c_j\ge3\), hence \(y_j\ge10\). However, `Hist.le_nine`, at `A7Hist.lean:24–26`, bounds every output by \(9\) when \(11\) and \(13\) are forbidden.

   Thus the single branch covers both possibilities for \(14\), exactly as stated in the accompanying note (first version, lines 24 and 31; second version, lines 31 and 38). A fourth emitter is unnecessary there.

5. **Controls — CORRECT, with a precise scope**

   `A7Ctl.lean:15–17` defines `Model` using only:

   - a nondecreasing counter bounded by \(4\);
   - avoidance of the listed forbidden outputs;
   - one visit with \(j\ge3\) and \(c_j\ge3\).

   `no_model`, at lines 19–25, rules out this model for `[7,10,11,12,13]` for **every** history length.

   The positive controls at lines 28–40 are valid:

   | Allowed value | Counter history | Output history |
   |---|---|---|
   | \(7\) | \(0,0,0,0,0,4\) | \(5,6,7,8,9,14\) |
   | \(10\) | \(3,3,3\) | \(8,9,10\) |
   | \(12\) | \(0,2,2,4\) | \(5,8,9,12\) |

   Accordingly, the accompanying note’s phrase “this argument needs each of the three values” is **CORRECT when referring to this `Model` contradiction**.

   It must not be strengthened into a necessity claim about the entire proof. `Model` omits conditions available in `setup`, including the second distinct delivery visit. For example, `model_without_7` has only one index with counter at least \(2\), so it cannot satisfy even that two-delivery conclusion for a three-emitter set.

   These controls therefore do **not** establish:

   - realizability of their histories in A384336;
   - failure of the full proof after removing a prohibition;
   - falsity of any two-value infinite-occurrence assertion;
   - results of rebuilding deliberately damaged proof files.

   The accompanying note explicitly disclaims the last kind of experiment at line 45.

6. **Verification and limits**

   **Numerical.** I independently implemented prefix generation and sequence computation in `independent_check.py`. The run completed successfully and reproduced:

   - model counts \(0,7,13,12\) for lengths \(1\) through \(12\);
   - all three explicit control histories;
   - no violations of the three history-lemma conclusions through length \(12\);
   - exactly **2,350** applicable \(2q\) successor identities while generating the first **20,000 terms**, with zero violations.

   Both supplied SHA-256 manifests matched their referenced files.

   **Lean verification limit.** I did not rerun Lean. The four successful builds and the axiom list `{propext, Classical.choice, Quot.sound}` are supplied verification evidence, not independently reproduced here. The four reviewed Lean sources contain no `sorry`, `native_decide`, or added axiom declarations.

   The imported official statement file itself contains an unrelated `main` proved with `sorry` (`S_oeis_a384336.lean:35–37`). This does not invalidate the reviewed result: the supplied axiom report excludes `sorryAx`, and the reviewed argument uses separately proved recurrence and emitter results.

   No novelty claim is made.
