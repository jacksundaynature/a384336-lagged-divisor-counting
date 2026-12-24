import Landing.P10Triple

/-!
# Three primes, case `D(s) = A₅` (notes/12_ten.md, §4, with the changes named in the status of the note)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Six primes: `p₁, p₂, p₃` (indices 0, 1, 2) with `b₁ + b₂ + b₃ = s`, and `q₁, q₂, q₃`
(indices 3, 4, 5) with `b(q_i) = s + Δ − b_i`. The family `F6` consists of the nonempty subsets of
`{0, 1, 2}`, the singletons `{3}, {4}, {5}` and the pairs `{0,3}, {1,4}, {2,5}`. At `n = A {0,1,2}`:
* `C(p_i) ∈ {5, 6}`: the pair `p_i q_i` sits at `s + Δ` where `D = A₅`, so its `σ` is 11, and its
  window comes after `n`;
* the near pairs `p₁p₂`, `p₁p₃` have at most 7 visits (their outputs up to `n` are fast at `s`);
* the small pair `p₂p₃` has at most 12 visits (its first output is fast at `β = b₂ + b₃`, where
  `D ⊆ A₆`, so it is not 13);
so the run of five fast outputs at `s` starts in `[33, 47]`, which is impossible.
-/
open Finset Filter

namespace A124056Seven

/-- The family of sub-products in case `A₅`. -/
def F6 : Finset (Finset (Fin 6)) :=
  {{0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}, {3}, {4}, {5}, {0,3}, {1,4}, {2,5}}

set_option maxHeartbeats 1000000 in
theorem triple_A5 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h10 : {i : ℕ | a i = 10}.Finite) {b : Fin 6 → ℝ} (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (hgood : ∀ I ∈ F6, Good (sI b I))
    (h5 : ∀ I ∈ F6, 5 ≤ #(Dset (sI b I)))
    (hDs : Dset (sI b {0,1,2}) = {3,4,5,7,17})
    (hDa0 : Dset (sI b {0,3}) = {3,4,5,7,17}) (hDa1 : Dset (sI b {1,4}) = {3,4,5,7,17})
    (hDa2 : Dset (sI b {2,5}) = {3,4,5,7,17})
    (hord0 : sI b {0,1,2} < sI b {0,3}) (hord1 : sI b {0,1,2} < sI b {1,4})
    (hord2 : sI b {0,1,2} < sI b {2,5})
    (hnear1 : ∀ v ∈ Slow (sI b {0,1,2}), Phi v (sI b {0,1,2}) < sI b {0,1})
    (hnear2 : ∀ v ∈ Slow (sI b {0,1,2}), Phi v (sI b {0,1,2}) < sI b {0,2})
    (h23 : Dset (sI b {1,2}) ⊆ {3,4,5,7,17,19}) : False := by
  classical
  have hFne : ∀ I ∈ F6, I.Nonempty := by decide
  have hF3 : ∀ I ∈ F6, #I ≤ 3 := by decide
  have hcov : ∀ i, ∃ I ∈ F6, i ∈ I := by decide
  set P : Finset (Fin 6) := {0,1,2} with hPdef
  have hPF : P ∈ F6 := by decide
  have hsP := hgood P hPF
  have hs0 : 0 ≤ sI b P := hsP.1.le
  have hs4 : sI b P ≤ 4 := hsP.2.1.le
  -- the five values of `A₅` are emitters
  have hinfD : ∀ e ∈ ({3,4,5,7,17} : Finset ℕ), Inf e := fun e he => by
    rw [← hDs] at he; exact fast_inf hsP.1 (Dset_mem he).2.1
  have hE : ∀ e ∈ ({3,4,5,7,17} : Finset ℕ), Emitter e := by
    intro e he
    have hi := hinfD e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    · exact prime_emitter (by norm_num) le_rfl hi
    · exact emit4 h35
    all_goals exact prime_emitter (by norm_num) (by norm_num) hi
  -- at least two of 19, 22, 23, 26 are finite
  set W : Finset ℕ := {19, 22, 23, 26} with hWdef
  have hic := inf_count h10 hE (W := W) (by decide) (by decide) (by decide)
  have hEc : #({3,4,5,7,17} : Finset ℕ) = 5 := by decide
  set FinW := W.filter (fun w => ¬ Inf w) with hFinW
  have hFW : 2 ≤ #FinW := by
    have := card_filter_add_card_filter_not (s := W) Inf
    have hW4 : #W = 4 := by decide
    have e : #FinW = #(W.filter (fun a => ¬ Inf a)) := by rw [hFinW]
    omega
  have hFWsub : FinW ⊆ Icc 14 27 := fun w hw => by
    have := (mem_filter.mp hw).1; simp only [hWdef, mem_insert, mem_singleton] at this
    simp only [mem_Icc]; omega
  obtain ⟨B1, hB1⟩ := notfin_out FinW (fun w hw => fin_of_not_inf (mem_filter.mp hw).2)
  obtain ⟨B7, hB7⟩ := prime_le7 h10
  obtain ⟨B99, hB99⟩ := pair99' h35 h10
  obtain ⟨f, A, B, N0, hP, hbig, -⟩ :=
    pic_exists' h35 h10 (by norm_num) b hb0 hbinj F6 hFne hF3 hcov hgood (B1 + B7 + B99 + 3) 0
  have h3f : ∀ i, 3 ≤ f i := fun i => by have := hbig i; omega
  have hc7 : ∀ i N, C N (f i) ≤ 7 := fun i N => hB7 _ (by have := hbig i; omega) (hP.prime i) N
  have hc99 : ∀ i j : Fin 6, i ≠ j → ∀ N, C N (f i * f j) ≤ 99 := fun i j hij N =>
    hB99 _ _ (hP.prime i) (hP.prime j) (fun e => hij (hP.inj e)) (by have := hbig i; omega)
      (by have := hbig j; omega) N
  have hpout : ∀ i j : Fin 6, i ≠ j → ∀ m, a m = f i * f j →
      a (m+1) = 3 + C m (f i) + C m (f j) + C m (f i * f j) := fun i j hij m e =>
    pair_out hC (hP.prime i) (hP.prime j) (fun e => hij (hP.inj e)) e
  set n := A P with hndef
  have h3P : 3 ∈ Dset (sI b P) := by rw [hDs]; decide
  have hAB : n ≤ B P := hP.A_le_B hPF h3P
  have hcnt1 : ∀ x : Fin 6, ∀ y : Fin 6, x ≠ y → ({x, y} : Finset (Fin 6)) ∈ F6 →
      ({x} : Finset (Fin 6)) ∈ F6 → 5 ≤ C (A {x, y}) (f x) := by
    intro x y hxy hI hx
    have := (h5 {x} hx).trans (hP.count_sub hI hx (sI_lt hb0 (single_ssub_pair hxy)))
    simpa [prodI] using this
  have hcnt2 : ∀ x : Fin 6, ∀ y : Fin 6, x ≠ y → ({x, y} : Finset (Fin 6)) ∈ F6 →
      ({y} : Finset (Fin 6)) ∈ F6 → 5 ≤ C (A {x, y}) (f y) := by
    intro x y hxy hI hy
    have := (h5 {y} hy).trans (hP.count_sub hI hy
      (sI_lt hb0 (by rw [pair_comm]; exact single_ssub_pair (Ne.symm hxy))))
    simpa [prodI] using this
  -- the primes: at most 6 visits at `n`
  have hprime6 : ∀ x y : Fin 6, x ≠ y → ({x, y} : Finset (Fin 6)) ∈ F6 →
      ({x} : Finset (Fin 6)) ∈ F6 → ({y} : Finset (Fin 6)) ∈ F6 →
      ({x, y} : Finset (Fin 6)).ssubsets.filter (·.Nonempty) = {{x}, {y}} →
      Dset (sI b {x, y}) = {3,4,5,7,17} → sI b P < sI b {x, y} → C n (f x) ≤ 6 := by
    intro x y hxy hI hx hy hss hD hlt
    have hcx := hcnt1 x y hxy hI hx
    have hcy := hcnt2 x y hxy hI hy
    have hcx7 := hc7 x (A {x, y})
    have hcy7 := hc7 y (A {x, y})
    have hgI := hgood _ hI
    have hrun := hP.pair_run h3f hxy hI hss hgI.1.le hgI.2.1.le
    have hr5 : #(Dset (sI b {x, y})) = 5 := by rw [hD]; decide
    have hruns : ∀ y ∈ Icc 13 17, y ≠ 14 → ∃ t ∈ range 5,
        ∀ d ∈ ({3,4,5,7,17} : Finset ℕ), ¬ d ∣ y + t := by decide
    have hσ : 3 + C (A {x, y}) (f x) + C (A {x, y}) (f y) = 14 := by
      by_contra hne
      obtain ⟨t, ht, hno⟩ := hruns (3 + C (A {x, y}) (f x) + C (A {x, y}) (f y))
        (mem_Icc.mpr ⟨by omega, by omega⟩) hne
      have ht5 := mem_range.mp ht
      exact not_fast_of hD (mem_Icc.mpr ⟨by omega, by omega⟩) hno
        (hrun t (by rw [hr5]; exact ht5) (by omega))
    have hnm : n ≤ A {x, y} := hAB.trans (hP.order _ hI P hPF hlt)
    have := C_mono hnm (f x)
    omega
  have hp0 : C n (f 0) ≤ 6 := hprime6 0 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) hDa0 hord0
  have hp1 : C n (f 1) ≤ 6 := hprime6 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) hDa1 hord1
  have hp2 : C n (f 2) ≤ 6 := hprime6 2 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) hDa2 hord2
  -- the near pairs: at most 7 visits by `n`
  have hnear7 : ∀ x : Fin 6, (0:Fin 6) ≠ x → ({0, x} : Finset (Fin 6)) ∈ F6 →
      ({0} : Finset (Fin 6)) ∈ F6 → ({x} : Finset (Fin 6)) ∈ F6 →
      (∀ v ∈ Slow (sI b P), Phi v (sI b P) < sI b {0, x}) → C n (f x) ≤ 6 →
      C n (f 0 * f x) ≤ 7 := by
    intro x hx0 hI h0F hxF hnr hcxn
    have hc0 := hcnt1 0 x hx0 hI h0F
    have hcx := hcnt2 0 x hx0 hI hxF
    have hpq : prodI {0, x} f = f 0 * f x := by simp [prodI, prod_pair hx0]
    have := pair_bound (n := n) (r := 8) (lo := 10) (hi := 12) (S := {13, 19, 22})
      (hP.prime 0) (hP.prime x) (fun e => hx0 (hP.inj e)) (fun i hi ei => by
        have hA := hP.visit_ge hI (show a i = prodI {0, x} f by rw [hpq]; exact ei)
        have h1 := C_mono hA (f 0)
        have h2 := C_mono hA (f x)
        have h3 := C_mono hi.le (f 0)
        have h4 := C_mono hi.le (f x)
        refine ⟨by omega, by omega, ?_⟩
        have ho := hpout 0 x hx0 i ei
        have h99 := hc99 0 x hx0 i
        have hmem : a (i+1) ∈ Icc 3 400 := mem_Icc.mpr ⟨by omega, by omega⟩
        have hfast : Fast (a (i+1)) (sI b P) := fast_of_not_slow hs0 hs4 hmem (fun h =>
          hP.noslow {0, x} hI P hPF _ h (hnr _ h) i (by omega) (by rw [hpq]; exact ei) rfl)
        intro hS
        have hno : ∀ d ∈ ({3,4,5,7,17} : Finset ℕ), ¬ d ∣ a (i+1) := by
          simp only [mem_insert, mem_singleton] at hS
          rcases hS with h|h|h <;> rw [h] <;> decide
        exact not_fast_of hDs hmem hno hfast)
      (by decide)
    omega
  have hq1 := hnear7 1 (by decide) (by decide) (by decide) (by decide) hnear1 hp1
  have hq2 := hnear7 2 (by decide) (by decide) (by decide) (by decide) hnear2 hp2
  -- the small pair: at most 12 visits by `n`
  have hI12 : ({1, 2} : Finset (Fin 6)) ∈ F6 := by decide
  have hpq12 : prodI {1, 2} f = f 1 * f 2 := by simp [prodI, prod_pair (show (1:Fin 6) ≠ 2 by decide)]
  have hq3 : C n (f 1 * f 2) ≤ 12 := by
    have hgβ := hgood _ hI12
    have hc1 := hcnt1 1 2 (by decide) hI12 (by decide)
    have hc2 := hcnt2 1 2 (by decide) hI12 (by decide)
    have h3β : 3 ∈ Dset (sI b {1, 2}) := (small_mem10 h35 h7 h10 hgβ.1.le hgβ.2.1.le).1
    obtain ⟨n1, hn1, -, e1⟩ := hP.deliv _ hI12 3 h3β
    have hvis0 : 0 < C (B {1, 2}) (f 1 * f 2) := by
      have := after_visit hC (show a (n1+1) = f 1 * f 2 by rw [e1, hpq12]) (show n1 + 1 < B {1, 2} by omega)
      omega
    obtain ⟨i0, hi0, ei0, ci0⟩ := visit hC hvis0
    have hA0 := hP.visit_ge hI12 (show a i0 = prodI {1, 2} f by rw [hpq12]; exact ei0)
    have hσ0 : 11 ≤ C i0 (f 1) + C i0 (f 2) := by
      have h1 := C_mono hA0 (f 1)
      have h2 := C_mono hA0 (f 2)
      by_contra hlt
      have ho := hpout 1 2 (by decide) i0 ei0
      rw [ci0] at ho
      have h13 : a (i0+1) = 13 := by omega
      have hfast : Fast 13 (sI b {1, 2}) := by
        rw [← h13]
        refine fast_of_not_slow hgβ.1.le hgβ.2.1.le (by rw [h13]; decide) (fun h => ?_)
        have hlt' : Phi (a (i0+1)) (sI b {1, 2}) < sI b {1, 2} := by
          unfold Slow at h; exact (mem_filter.mp h).2
        exact hP.noslow _ hI12 _ hI12 _ h hlt' i0 hi0 (by rw [hpq12]; exact ei0) rfl
      have := h23 (prime_fast_mem (by norm_num) (by norm_num) (by norm_num) hfast)
      simp at this
    have := pair_bound (n := n) (r := 13) (lo := 11) (hi := 12) (S := FinW)
      (hP.prime 1) (hP.prime 2) (fun e => absurd (hP.inj e) (by decide)) (fun i hi ei => by
        have hge : i0 ≤ i := pos_ge hC ei (by rw [ci0]; omega)
        have h1 := C_mono hge (f 1)
        have h2 := C_mono hge (f 2)
        have h3 := C_mono hi.le (f 1)
        have h4 := C_mono hi.le (f 2)
        refine ⟨by omega, by omega, hB1 i ?_⟩
        rw [ei]; have := hbig 2; have := (hP.prime 1).two_le; nlinarith)
      (by
        have e1 : Icc (3+11) (2+12+13) = Icc 14 27 := rfl
        rw [e1, card_sdiff_of_subset hFWsub, Nat.card_Icc]; omega)
    omega
  -- the run at `s`
  have hss : P.ssubsets.filter (·.Nonempty) = {{0}, {1}, {2}, {0,1}, {0,2}, {1,2}} := by decide
  have hsum : ∑ J ∈ P.ssubsets.filter (·.Nonempty), C n (prodI J f) =
      C n (f 0) + (C n (f 1) + (C n (f 2) + (C n (f 0 * f 1) + (C n (f 0 * f 2) +
        C n (f 1 * f 2))))) := by
    rw [hss]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    simp [prodI]
  have hlow : ∀ J ∈ P.ssubsets.filter (·.Nonempty), 5 ≤ C n (prodI J f) := by
    intro J hJ
    obtain ⟨hJs, hJn⟩ := mem_filter.mp hJ
    have hJF : J ∈ F6 := by
      rw [hss] at hJ
      simp only [mem_insert, mem_singleton] at hJ
      rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (h5 J hJF).trans (hP.count_sub hPF hJF (sI_lt hb0 (mem_ssubsets.mp hJs)))
  have hlow' := hlow
  rw [hss] at hlow'
  have l0 := hlow' {0} (by simp)
  have l1 := hlow' {1} (by simp)
  have l2 := hlow' {2} (by simp)
  have l01 := hlow' {0,1} (by simp)
  have l02 := hlow' {0,2} (by simp)
  have l12 := hlow' {1,2} (by simp)
  simp only [prodI, prod_singleton] at l0 l1 l2
  rw [show prodI ({0,1} : Finset (Fin 6)) f = f 0 * f 1 by simp [prodI]] at l01
  rw [show prodI ({0,2} : Finset (Fin 6)) f = f 0 * f 2 by simp [prodI]] at l02
  rw [show prodI ({1,2} : Finset (Fin 6)) f = f 1 * f 2 by simp [prodI]] at l12
  have hr5 : #(Dset (sI b P)) = 5 := by rw [hDs]; decide
  have hbad : ∀ y ∈ Icc 33 47, ∃ t ∈ range 5, ∀ d ∈ ({3,4,5,7,17} : Finset ℕ), ¬ d ∣ y + t := by
    decide
  obtain ⟨t, ht, hno⟩ := hbad (3 + ∑ J ∈ P.ssubsets.filter (·.Nonempty), C n (prodI J f))
    (mem_Icc.mpr ⟨by rw [hsum]; omega, by rw [hsum]; omega⟩)
  have ht5 := mem_range.mp ht
  have hfast := hP.outputs h3f hPF ⟨0, by simp [hPdef]⟩ hs0 hs4 t (by rw [hr5]; exact ht5)
    (mem_Icc.mpr ⟨by omega, by rw [hsum]; omega⟩)
  exact not_fast_of hDs (mem_Icc.mpr ⟨by omega, by rw [hsum]; omega⟩) hno hfast

end A124056Seven
