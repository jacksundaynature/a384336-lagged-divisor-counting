import Landing.P10Choose
import Landing.P9Conseq

/-!
# Consequences of the picture for a family (notes/12_ten.md, §2)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

`Pic'` collects the properties given by `picture'`. From them, for `I, I' ∈ F`:
* `P_{I'}` has at least `|D(s_{I'})|` visits before `A I` if `s_{I'} < s_I` (`Pic'.count_sub`);
* the first `|D(s_I)|` visits of `P_I` output consecutive numbers, fast at `s_I` (`Pic'.outputs`);
* the counting lemma `outs_card`: values that all output `Q` somewhere are at most the number of
  visits of `Q`.
-/
open Finset Filter

namespace A124056Seven

/-- The properties of the picture for a family. -/
structure Pic' {k : ℕ} (b : Fin k → ℝ) (F : Finset (Finset (Fin k))) (f : Fin k → ℕ)
    (A B N0 : Finset (Fin k) → ℕ) : Prop where
  prime : ∀ i, (f i).Prime
  inj : Function.Injective f
  first : ∀ I ∈ F, C (A I) (prodI I f) = 0
  deliv : ∀ I ∈ F, ∀ v ∈ Dset (sI b I), ∃ n, n+1 < B I ∧ a n = v ∧ a (n+1) = prodI I f
  quiet : ∀ I ∈ F, ∀ I' ⊂ I, I'.Nonempty → ∀ n, A I ≤ n → n < B I → a n ≠ prodI I' f
  noslow : ∀ I ∈ F, ∀ J ∈ F, ∀ v ∈ Slow (sI b J), Phi v (sI b J) < sI b I → ∀ n < B J,
    a n = prodI I f → a (n+1) ≠ v
  early : ∀ J ∈ F, 2 ≤ #J → ∀ i ∈ J, ∀ v ∈ Dset (sI b J),
    (∀ d ∈ v.divisors, 3 ≤ d → d < v → Phi d (sI b J) < b i) →
    ∃ n, n+1 < N0 J ∧ a n = v ∧ a (n+1) = f i
  order : ∀ I ∈ F, ∀ I' ∈ F, sI b I' < sI b I → B I' ≤ A I
  n0 : ∀ J ∈ F, N0 J ≤ A J

theorem pic_exists' (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h10 : {i : ℕ | a i = 10}.Finite)
    {k : ℕ} (hk : 2 ≤ k) (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (F : Finset (Finset (Fin k)))
    (hFne : ∀ I ∈ F, I.Nonempty) (hF3 : ∀ I ∈ F, #I ≤ 3) (hcov : ∀ i, ∃ I ∈ F, i ∈ I)
    (hgood : ∀ I ∈ F, Good (sI b I)) (B0 K7 : ℕ) :
    ∃ (f : Fin k → ℕ) (A B N0 : Finset (Fin k) → ℕ), Pic' b F f A B N0 ∧
      (∀ i, B0 ≤ f i) ∧
      (∀ J ∈ F, ∀ i, ∀ v ∈ Icc 3 400, Phi v (sI b J) < b i → C (B J) v + K7 ≤ f i) := by
  obtain ⟨f, A, B, N0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10'⟩ :=
    picture' h35 h10 hk b hb0 hbinj F hFne hF3 hcov hgood B0 K7
  exact ⟨f, A, B, N0, ⟨fun i => (h1 i).1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun i => (h1 i).2, h10'⟩

/-- Values that all output `Q` somewhere are at most the number of visits of `Q`. -/
lemma outs_card {S : Finset ℕ} {Q c : ℕ} (hS : ∀ v ∈ S, ∃ n, a n = v ∧ a (n+1) = Q)
    (hQ : ∀ N, C N Q ≤ c) : #S ≤ c := by
  classical
  choose! w hw using hS
  have := visits_lb (D := S) (P := Q) (N := S.sup w + 2) (fun v hv =>
    ⟨w v, by have := le_sup (f := w) hv; omega, (hw v hv).1, (hw v hv).2⟩)
  exact this.trans (hQ _)

section
variable {k : ℕ} {b : Fin k → ℝ} {F : Finset (Finset (Fin k))} {f : Fin k → ℕ}
  {A B N0 : Finset (Fin k) → ℕ}

lemma Pic'.count_sub (hP : Pic' b F f A B N0) {I I' : Finset (Fin k)} (hI : I ∈ F)
    (hI' : I' ∈ F) (hlt : sI b I' < sI b I) : #(Dset (sI b I')) ≤ C (A I) (prodI I' f) :=
  (visits_lb (hP.deliv I' hI')).trans (C_mono (hP.order I hI I' hI' hlt) _)

lemma Pic'.A_le_B (hP : Pic' b F f A B N0) {I : Finset (Fin k)} (hI : I ∈ F)
    (h3 : 3 ∈ Dset (sI b I)) : A I ≤ B I := by
  obtain ⟨n, hn, -, e⟩ := hP.deliv I hI 3 h3
  by_contra! h
  exact nvis hC (hP.first I hI) (show n+1 < A I by omega) e

/-- Every visit of `P_I` is at a position `≥ A I`. -/
lemma Pic'.visit_ge (hP : Pic' b F f A B N0) {I : Finset (Fin k)} (hI : I ∈ F) {n : ℕ}
    (e : a n = prodI I f) : A I ≤ n :=
  pos_ge hC e (by rw [hP.first I hI]; omega)

lemma Pic'.outputs (hP : Pic' b F f A B N0) (h3f : ∀ i, 3 ≤ f i) {I : Finset (Fin k)}
    (hI : I ∈ F) (hIne : I.Nonempty) (hs0 : 0 ≤ sI b I) (hs4 : sI b I ≤ 4) :
    ∀ t < #(Dset (sI b I)),
      3 + (∑ J ∈ I.ssubsets.filter (·.Nonempty), C (A I) (prodI J f)) + t ∈ Icc 3 400 →
      Fast (3 + (∑ J ∈ I.ssubsets.filter (·.Nonempty), C (A I) (prodI J f)) + t) (sI b I) := by
  intro t ht hmem
  have hcnt := visits_lb (hP.deliv I hI)
  obtain ⟨n, hn, en, cn⟩ := visit hC (show t < C (B I) (prodI I f) by omega)
  have hAn : A I ≤ n := hP.visit_ge hI en
  have hout := out_prodI hIne (fun i _ => hP.prime i) (fun i _ => h3f i)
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
  have hsl : ∀ v ∈ Slow (sI b I), Phi v (sI b I) < sI b I := fun v hv => by
    unfold Slow at hv; exact (mem_filter.mp hv).2
  exact fast_of_not_slow hs0 hs4 hmem (fun h => hP.noslow I hI I hI _ h (hsl _ h) n hn en rfl)

end

end A124056Seven
