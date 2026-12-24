import Landing.P9Choose

/-!
# Consequences of the picture (notes/11_nine.md, §3, consequence (2))

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

`Pic` collects the properties given by `picture`. From them:
* a sub-product `P_{I'}` has at least `|D(s_{I'})|` visits before `A I` (`Pic.count_sub`);
* the first `|D(s_I)|` visits of `P_I` lie in `[A I, B I)` and output the consecutive numbers
  `3 + S + t`, where `S` is the sum of the counts of the proper sub-products at `A I`; those that
  are `≤ 400` are fast at `s_I` (`Pic.outputs`);
* the emitter 7 outputs a large prime `q` only after its count has passed `q − K7`
  (`seven_late`).
-/
open Finset Filter

namespace A124056Seven

/-- The properties of the picture. -/
structure Pic {k : ℕ} (b : Fin k → ℝ) (f : Fin k → ℕ) (A B : Finset (Fin k) → ℕ) (N0 : ℕ) :
    Prop where
  prime : ∀ i, (f i).Prime
  inj : Function.Injective f
  first : ∀ I : Finset (Fin k), I.Nonempty → C (A I) (prodI I f) = 0
  deliv : ∀ I : Finset (Fin k), I.Nonempty → ∀ v ∈ Dset (sI b I),
    ∃ n, n+1 < B I ∧ a n = v ∧ a (n+1) = prodI I f
  quiet : ∀ I : Finset (Fin k), I.Nonempty → ∀ I' ⊂ I, I'.Nonempty →
    ∀ n, A I ≤ n → n < B I → a n ≠ prodI I' f
  noslow : ∀ I : Finset (Fin k), I.Nonempty → ∀ v ∈ Slow (sI b I), ∀ n < B I,
    a n = prodI I f → a (n+1) ≠ v
  early : ∀ i, ∀ v ∈ Dset (sI b univ),
    (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b univ) < b i) →
    ∃ n, n+1 < N0 ∧ a n = v ∧ a (n+1) = f i
  order : ∀ I : Finset (Fin k), I.Nonempty → ∀ I' ⊂ I, I'.Nonempty → B I' ≤ A I
  n0 : N0 ≤ A univ

theorem pic_exists (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h9 : {i : ℕ | a i = 9}.Finite)
    {k : ℕ} (hk : 2 ≤ k) (hk3 : k ≤ 3) (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (hgood : ∀ I : Finset (Fin k), I.Nonempty → Good (sI b I))
    (B0 K7 : ℕ) :
    ∃ (f : Fin k → ℕ) (A B : Finset (Fin k) → ℕ) (N0 : ℕ), Pic b f A B N0 ∧
      (∀ i, B0 ≤ f i) ∧ (∀ i, Phi 7 (sI b univ) < b i → C (B univ) 7 + K7 ≤ f i) := by
  obtain ⟨f, A, B, N0, h1, h2, h3, h4, h5, h6, h7, h8, h9', h10⟩ :=
    picture h35 h9 hk hk3 b hb0 hbinj hgood B0 K7
  exact ⟨f, A, B, N0, ⟨fun i => (h1 i).1, h2, h3, h4, h5, h6, h7, h8, h9'⟩,
    fun i => (h1 i).2, h10⟩

lemma count_const {A N Q : ℕ} (h : ∀ n, A ≤ n → n < N → a n ≠ Q) (hAN : A ≤ N) :
    C N Q = C A Q := by
  induction N, hAN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [add_visit hC, if_neg (h N hN (by omega)), ih (fun n h1 h2 => h n h1 (by omega))]
    simp

section
variable {k : ℕ} {b : Fin k → ℝ} {f : Fin k → ℕ} {A B : Finset (Fin k) → ℕ} {N0 : ℕ}

lemma Pic.count_sub (hP : Pic b f A B N0) {I I' : Finset (Fin k)} (hI : I.Nonempty)
    (hI' : I' ⊂ I) (hne : I'.Nonempty) : #(Dset (sI b I')) ≤ C (A I) (prodI I' f) :=
  (visits_lb (hP.deliv I' hne)).trans (C_mono (hP.order I hI I' hI' hne) _)

lemma Pic.A_le_B (hP : Pic b f A B N0) {I : Finset (Fin k)} (hI : I.Nonempty)
    (h3 : 3 ∈ Dset (sI b I)) : A I ≤ B I := by
  obtain ⟨n, hn, -, e⟩ := hP.deliv I hI 3 h3
  by_contra! h
  exact nvis hC (hP.first I hI) (show n+1 < A I by omega) e

lemma Pic.outputs (hP : Pic b f A B N0) (h3f : ∀ i, 3 ≤ f i) {I : Finset (Fin k)}
    (hI : I.Nonempty) (hs0 : 0 ≤ sI b I) (hs4 : sI b I ≤ 4) :
    ∀ t < #(Dset (sI b I)),
      3 + (∑ J ∈ I.ssubsets.filter (·.Nonempty), C (A I) (prodI J f)) + t ∈ Icc 3 400 →
      Fast (3 + (∑ J ∈ I.ssubsets.filter (·.Nonempty), C (A I) (prodI J f)) + t) (sI b I) := by
  intro t ht hmem
  have hcnt := visits_lb (hP.deliv I hI)
  obtain ⟨n, hn, en, cn⟩ := visit hC (show t < C (B I) (prodI I f) by omega)
  have hAn : A I ≤ n := pos_ge hC en (by rw [hP.first I hI]; omega)
  have hout := out_prodI hI (fun i _ => hP.prime i) (fun i _ => h3f i)
    (hP.inj.injOn) en
  have hsum : ∑ J ∈ I.ssubsets.filter (·.Nonempty), C n (prodI J f) =
      ∑ J ∈ I.ssubsets.filter (·.Nonempty), C (A I) (prodI J f) := by
    apply sum_congr rfl
    intro J hJ
    obtain ⟨hJs, hJn⟩ := mem_filter.mp hJ
    exact count_const (fun n' h1 h2 => hP.quiet I hI J (mem_ssubsets.mp hJs) hJn n' h1
      (by omega)) hAn
  rw [hsum, cn] at hout
  rw [← hout] at hmem ⊢
  exact fast_of_not_slow hs0 hs4 hmem (fun h => hP.noslow I hI _ h n hn en rfl)

end

/-- The emitter 7 outputs a large `q` only after its count exceeds `q − K7`. -/
lemma seven_late (h7 : Inf 7) :
    ∃ K7 B7, ∀ q, B7 ≤ q → ∀ N, C N 7 + K7 ≤ q → ∃ i, N ≤ i ∧ a i = 7 ∧ a (i+1) = q := by
  have he : Emitter 7 := prime_emitter (by norm_num) (by norm_num) h7
  obtain ⟨K, N7, hK⟩ := emitter_out hC he
  obtain ⟨Y0, hY⟩ := emitter_delivers hC he
  refine ⟨K + 1, Y0 + (range (N7 + 1)).sup (fun i => a (i+1)) + 1, fun q hq N hN => ?_⟩
  obtain ⟨i, ei, eq⟩ := hY q (by omega)
  have hiN7 : N7 ≤ i := by
    by_contra! h
    have := le_sup (f := fun i => a (i+1)) (mem_range.mpr (show i < N7 + 1 by omega))
    rw [eq] at this
    omega
  have hq' := hK i hiN7 ei
  refine ⟨i, ?_, ei, eq⟩
  by_contra! h
  have := C_mono h.le 7
  omega

end A124056Seven
