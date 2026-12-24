import Landing.P10Pair

/-!
# Three primes (notes/12_ten.md, §4)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

* `inf_count`: values in a set `W`, none divisible by a given set `E` of emitters and no two with
  a common divisor `≥ 3`, are infinite at most `7 − |E|` times (if 10 is finite).
* `pair_bound`: if every visit of a pair `pq` up to `n` has `σ = C(p) + C(q) ∈ [lo, hi]` and an
  output outside `S`, then the pair has fewer than `r` visits by `n` when `[3 + lo, 2 + hi + r] \ S`
  has fewer than `r` elements.
* `triple_A6`: case `D(s) = A₆` (pairs have at most 20 visits; the start of the run lies in
  `[33, 84]`).
* `triple_A5`: case `D(s) = A₅`, with three further primes `q_i` whose pairs `p_i q_i` sit at a
  good point slightly larger than `s` where `D = A₅` (so `C(p_i) ≤ 6`); the near pairs have at most
  7 visits, the small pair at most 12; the start of the run lies in `[33, 47]`.
-/
open Finset Filter

namespace A124056Seven

lemma sI_lt {k : ℕ} {b : Fin k → ℝ} (hb0 : ∀ i, 0 < b i) {I J : Finset (Fin k)} (h : I ⊂ J) :
    sI b I < sI b J := by
  have e : sI b (J \ I) + sI b I = sI b J := sum_sdiff h.subset
  have hne : (J \ I).Nonempty := sdiff_nonempty.mpr (not_subset_of_ssubset h)
  have : 0 < sI b (J \ I) := sum_pos (fun i _ => hb0 i) hne
  linarith

open scoped Classical in
/-- Few infinite values in `W`. -/
lemma inf_count (h10 : {i : ℕ | a i = 10}.Finite) {E W : Finset ℕ} (hE : ∀ e ∈ E, Emitter e)
    (hW3 : ∀ w ∈ W, 3 ≤ w) (hWE : ∀ w ∈ W, ∀ e ∈ E, ¬ e ∣ w)
    (hWd : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ d ∈ Icc 3 w, d ∣ w → ¬ d ∣ w') :
    #(W.filter Inf) + #E ≤ 7 := by
  classical
  have h : ∀ w ∈ W.filter Inf, ∃ e, Emitter e ∧ e ∣ w := fun w hw =>
    emitter_dvd (hW3 w (mem_filter.mp hw).1) (mem_filter.mp hw).2
  choose! g hg using h
  have hinj : Set.InjOn g (W.filter Inf) := by
    intro w hw w' hw' e
    by_contra hne
    have h1 := hg w hw
    have h2 := hg w' hw'
    rw [e] at h1
    have hw0 : 0 < w := by have := hW3 w (mem_filter.mp hw).1; omega
    exact hWd w (mem_filter.mp hw).1 w' (mem_filter.mp hw').1 hne (g w')
      (mem_Icc.mpr ⟨h2.1.1, Nat.le_of_dvd hw0 h1.2⟩) h1.2 h2.2
  have hdisj : Disjoint ((W.filter Inf).image g) E := by
    rw [disjoint_left]
    intro x hx hxE
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact hWE w (mem_filter.mp hw).1 _ hxE (hg w hw).2
  have hall : ∀ e ∈ (W.filter Inf).image g ∪ E, Emitter e := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      exact (hg w hw).1
    · exact hE e he
  have := emitters_le hC hall (r := 7) h10
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at this
  exact this

/-- A bound for the visits of a pair. -/
lemma pair_bound {p q n r lo hi : ℕ} {S : Finset ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hvis : ∀ i < n, a i = p*q → lo ≤ C i p + C i q ∧ C i p + C i q ≤ hi ∧ a (i+1) ∉ S)
    (hc : #(Icc (3+lo) (2+hi+r) \ S) < r) : C n (p*q) < r := by
  by_contra! hN
  obtain ⟨o, hinj, ho⟩ := pair_visits hp hq hne hN
  have hsub : (range r).image o ⊆ Icc (3+lo) (2+hi+r) \ S := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hj' := mem_range.mp hj
    obtain ⟨i, hi, ei, -, eo, eout⟩ := ho j hj'
    obtain ⟨h1, h2, h3⟩ := hvis i hi ei
    rw [eo]
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h3⟩
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

section
variable {k : ℕ} {b : Fin k → ℝ} {F : Finset (Finset (Fin k))} {f : Fin k → ℕ}
  {A B N0 : Finset (Fin k) → ℕ}

/-- The consecutive outputs of a pair at its own point. -/
lemma Pic'.pair_run (hP : Pic' b F f A B N0) (h3f : ∀ i, 3 ≤ f i) {x y : Fin k} (hxy : x ≠ y)
    (hIF : ({x, y} : Finset (Fin k)) ∈ F)
    (hss : ({x, y} : Finset (Fin k)).ssubsets.filter (·.Nonempty) = {{x}, {y}})
    (hs0 : 0 ≤ sI b {x, y}) (hs4 : sI b {x, y} ≤ 4) :
    ∀ t < #(Dset (sI b {x, y})),
      3 + C (A {x, y}) (f x) + C (A {x, y}) (f y) + t ≤ 400 →
      Fast (3 + C (A {x, y}) (f x) + C (A {x, y}) (f y) + t) (sI b {x, y}) := by
  intro t ht hle
  have hout := hP.outputs h3f hIF ⟨x, by simp⟩ hs0 hs4 t ht
  have hxy' : ({x} : Finset (Fin k)) ≠ {y} := by
    intro e; exact hxy (singleton_injective e)
  rw [hss, sum_pair hxy', show prodI {x} f = f x by simp [prodI],
    show prodI {y} f = f y by simp [prodI]] at hout
  have := hout (mem_Icc.mpr ⟨by omega, by omega⟩)
  rwa [show 3 + (C (A {x, y}) (f x) + C (A {x, y}) (f y)) + t =
    3 + C (A {x, y}) (f x) + C (A {x, y}) (f y) + t by ring] at this

end

/-- No fast value at a point where `D = A` divides any of the values `W`. -/
lemma not_fast_of {s : ℝ} {D : Finset ℕ} (hD : Dset s = D) {u : ℕ} (hu : u ∈ Icc 3 400)
    (hno : ∀ d ∈ D, ¬ d ∣ u) : ¬ Fast u s := by
  intro hf
  obtain ⟨d, hd, hdu⟩ := fast_dvd hu hf
  rw [hD] at hd
  exact hno d hd hdu

/-- The case `D(s) = A₆`. -/
theorem triple_A6 (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h10 : {i : ℕ | a i = 10}.Finite) {b : Fin 3 → ℝ} (hb0 : ∀ i, 0 < b i)
    (hbinj : Function.Injective b) (hgood : ∀ I : Finset (Fin 3), I.Nonempty → Good (sI b I))
    (h5 : ∀ I : Finset (Fin 3), I.Nonempty → 5 ≤ #(Dset (sI b I)))
    (hD : Dset (sI b univ) = {3,4,5,7,17,19}) : False := by
  classical
  set F : Finset (Finset (Fin 3)) := univ.filter (·.Nonempty) with hFdef
  have hFne : ∀ I ∈ F, I.Nonempty := fun I hI => (mem_filter.mp hI).2
  have hF3 : ∀ I ∈ F, #I ≤ 3 := fun I _ => by simpa using card_le_univ I
  have hcov : ∀ i, ∃ I ∈ F, i ∈ I := fun i => ⟨{i}, by simp [hFdef], by simp⟩
  have hmem : ∀ I : Finset (Fin 3), I.Nonempty → I ∈ F := fun I hI => by simp [hFdef, hI]
  have hgoodF : ∀ I ∈ F, Good (sI b I) := fun I hI => hgood I (hFne I hI)
  have huniv : (univ : Finset (Fin 3)).Nonempty := ⟨0, mem_univ _⟩
  have hs := hgood univ huniv
  -- the six values of `A₆` are emitters
  have hinfD : ∀ e ∈ ({3,4,5,7,17,19} : Finset ℕ), Inf e := fun e he => by
    rw [← hD] at he; exact fast_inf hs.1 (Dset_mem he).2.1
  have hE : ∀ e ∈ ({3,4,5,7,17,19} : Finset ℕ), Emitter e := by
    intro e he
    have hi := hinfD e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_emitter (by norm_num) le_rfl hi
    · exact emit4 h35
    all_goals exact prime_emitter (by norm_num) (by norm_num) hi
  -- at least five of 22, 23, 26, 29, 31, 37 are finite
  set W : Finset ℕ := {22, 23, 26, 29, 31, 37} with hWdef
  have hic := inf_count h10 hE (W := W) (by decide) (by decide) (by decide)
  have hEc : #({3,4,5,7,17,19} : Finset ℕ) = 6 := by decide
  set FinW := W.filter (fun w => ¬ Inf w) with hFinW
  have hFW : 5 ≤ #FinW := by
    have := card_filter_add_card_filter_not (s := W) Inf
    have hW6 : #W = 6 := by decide
    have e : #FinW = #(W.filter (fun a => ¬ Inf a)) := by rw [hFinW]
    have e' : #(W.filter Inf) = #(W.filter (fun a => Inf a)) := rfl
    omega
  have hFWsub : FinW ⊆ Icc 13 37 := fun w hw => by
    have := (mem_filter.mp hw).1; simp only [hWdef, mem_insert, mem_singleton] at this
    simp only [mem_Icc]; omega
  obtain ⟨B1, hB1⟩ := notfin_out FinW (fun w hw => fin_of_not_inf (mem_filter.mp hw).2)
  obtain ⟨B7, hB7⟩ := prime_le7 h10
  obtain ⟨f, A, B, N0, hP, hbig, -⟩ :=
    pic_exists' h35 h10 (by norm_num) b hb0 hbinj F hFne hF3 hcov hgoodF (B1 + B7 + 3) 0
  have h3f : ∀ i, 3 ≤ f i := fun i => by have := hbig i; omega
  have hc7 : ∀ i N, C N (f i) ≤ 7 := fun i N => hB7 _ (by have := hbig i; omega) (hP.prime i) N
  have huF := hmem univ huniv
  -- pairs have at most 20 visits
  have hpair : ∀ i j : Fin 3, i ≠ j → ∀ N, C N (f i * f j) ≤ 20 := by
    intro i j hij N
    have hIF := hmem {i, j} ⟨i, by simp⟩
    have hci : 5 ≤ C (A {i, j}) (f i) := by
      have := (h5 {i} ⟨i, by simp⟩).trans
        (hP.count_sub hIF (hmem {i} ⟨i, by simp⟩) (sI_lt hb0 (single_ssub_pair hij)))
      simpa [prodI] using this
    have hcj : 5 ≤ C (A {i, j}) (f j) := by
      have := (h5 {j} ⟨j, by simp⟩).trans
        (hP.count_sub hIF (hmem {j} ⟨j, by simp⟩)
          (by rw [pair_comm]; exact sI_lt hb0 (single_ssub_pair (Ne.symm hij))))
      simpa [prodI] using this
    have hpq : prodI {i, j} f = f i * f j := by simp [prodI, prod_pair hij]
    have := pair_bound (n := N) (r := 21) (lo := 10) (hi := 14) (S := FinW) (hP.prime i)
      (hP.prime j) (fun e => hij (hP.inj e)) (fun n _ en => by
        have hA := hP.visit_ge hIF (show a n = prodI {i, j} f by rw [hpq]; exact en)
        have h1 := C_mono hA (f i)
        have h2 := C_mono hA (f j)
        have h3 := hc7 i n
        have h4 := hc7 j n
        refine ⟨by omega, by omega, hB1 n ?_⟩
        rw [en]; have := hbig j; have := (hP.prime i).two_le; nlinarith)
      (by
        have e1 : Icc (3+10) (2+14+21) = Icc 13 37 := rfl
        rw [e1, card_sdiff_of_subset hFWsub, Nat.card_Icc]; omega)
    omega
  -- the counts of the proper sub-products at `A univ`
  have hFc : #((univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty)) = 6 := by decide
  have hFcard : ∀ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty), #J = 1 ∨ #J = 2 := by
    decide
  have hF81 : ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      (if #J = 1 then 7 else 20) = 81 := by decide
  have hlow : ∀ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      5 ≤ C (A univ) (prodI J f) := by
    intro J hJ
    obtain ⟨hJs, hJn⟩ := mem_filter.mp hJ
    exact (h5 J hJn).trans (hP.count_sub huF (hmem J hJn) (sI_lt hb0 (mem_ssubsets.mp hJs)))
  have hup : ∀ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f) ≤ if #J = 1 then 7 else 20 := by
    intro J hJ
    rcases hFcard J hJ with h1 | h2
    · rw [if_pos h1]
      obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp only [prodI, prod_singleton]
      exact hc7 i _
    · rw [if_neg (by omega)]
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h2
      rw [show prodI {i, j} f = f i * f j by simp [prodI, prod_pair hij]]
      exact hpair i j hij _
  have hS30 : 30 ≤ ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f) := by
    calc 30 = ∑ _J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty), 5 := by
          rw [sum_const, hFc]; rfl
      _ ≤ _ := sum_le_sum hlow
  have hS81 : ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f) ≤ 81 := (sum_le_sum hup).trans hF81.le
  have hr6 : #(Dset (sI b univ)) = 6 := by rw [hD]; decide
  have hfast : ∀ t < 6, Fast (3 + (∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f)) + t) (sI b univ) := fun t ht =>
    hP.outputs h3f huF huniv hs.1.le hs.2.1.le t (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hbad : ∀ y ∈ Icc 33 84, ∃ t ∈ range 6, ∀ d ∈ ({3,4,5,7,17,19} : Finset ℕ), ¬ d ∣ y + t := by
    decide
  obtain ⟨t, ht, hno⟩ := hbad (3 + ∑ J ∈ (univ : Finset (Fin 3)).ssubsets.filter (·.Nonempty),
      C (A univ) (prodI J f)) (mem_Icc.mpr ⟨by omega, by omega⟩)
  exact not_fast_of hD (mem_Icc.mpr ⟨by omega, by have := mem_range.mp ht; omega⟩) hno
    (hfast t (mem_range.mp ht))

end A124056Seven
