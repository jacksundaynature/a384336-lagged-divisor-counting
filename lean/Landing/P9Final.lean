import Landing.P9Stages
import FactorCounting.Bridge

/-!
# 9 occurs infinitely often in A124056 (notes/11_nine.md, Theorem 5)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Assume that 9 is finite.
* §4: let `r₀` be the least value that `r(t) = |D(t)|` takes on a set of positive (outer) measure
  in `(0, 4)`. At a good `s` with `r(s) = r₀`, a pair `b₁ + b₂ = s` chosen outside a null set gives
  `r₀ ≥ 5` (`pair_comb`, first part). So `r ≥ 5` almost everywhere.
* §5: at every good `s` with `r(s) ≥ 5`, `D(s) ⊆ {3, 4, 5, 7, 14, 17, 19}` and `17 ∈ D(s)`
  (`pair_comb`, second part). So 17 is infinite.
* §6: a triple chosen outside a null set gives a contradiction (`triple_stage`).

The choices outside null sets use only that Lebesgue measure is invariant under `x ↦ c ± x`.
-/
open Finset Filter MeasureTheory Set

namespace A124056Seven

lemma null_pre_sub (c : ℝ) {N : Set ℝ} (hN : volume N = 0) :
    volume ((fun x => c - x) ⁻¹' N) = 0 :=
  (Measure.measurePreserving_sub_left volume c).quasiMeasurePreserving.preimage_null hN

lemma null_pre_add (c : ℝ) {N : Set ℝ} (hN : volume N = 0) :
    volume ((fun x => c + x) ⁻¹' N) = 0 :=
  (measurePreserving_add_left volume c).quasiMeasurePreserving.preimage_null hN

lemma pick_in {lo hi : ℝ} (h : lo < hi) {M : Set ℝ} (hM : volume M = 0) :
    ∃ x ∈ Set.Ioo lo hi, x ∉ M := by
  by_contra! hc
  have : volume (Set.Ioo lo hi) = 0 := measure_mono_null hc hM
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

lemma pick_pair (s : ℝ) {c : ℝ} (hc : 0 < c) {N : Set ℝ} (hN : volume N = 0) :
    ∃ b ∈ Set.Ioo 0 c, b ∉ N ∧ s - b ∉ N := by
  obtain ⟨b, hb, hbM⟩ := pick_in hc (M := N ∪ (fun x => s - x) ⁻¹' N)
    (measure_union_null hN (null_pre_sub s hN))
  exact ⟨b, hb, fun h => hbM (Or.inl h), fun h => hbM (Or.inr h)⟩

lemma pick_point {E N : Set ℝ} (hE : volume E ≠ 0) (hN : volume N = 0) : ∃ t ∈ E, t ∉ N := by
  by_contra! h
  exact hE (measure_mono_null h hN)

lemma exists_r0 : ∃ r0 : ℕ, volume {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) = r0} ≠ 0 ∧
    ∀ r < r0, volume {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) = r} = 0 := by
  have hex : ∃ r : ℕ, volume {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) = r} ≠ 0 := by
    by_contra! h
    have h1 : volume (⋃ r : ℕ, {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) = r}) = 0 := measure_iUnion_null h
    have h2 : Set.Ioo (0:ℝ) 4 ⊆ ⋃ r : ℕ, {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) = r} := fun t ht =>
      mem_iUnion.mpr ⟨_, ht, rfl⟩
    have h3 := measure_mono_null h2 h1
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    linarith
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr => by
    by_contra h; exact Nat.find_min hex hr h⟩

lemma slow_gap {s : ℝ} (hs : 0 < s) : ∃ c < s, ∀ d ∈ Slow s, Phi d s ≤ c := by
  classical
  set T := insert 0 ((Slow s).image (fun d => Phi d s))
  have hT : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨T.max' hT, ?_, fun d hd => T.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))⟩
  rcases Finset.mem_insert.mp (T.max'_mem hT) with h|h
  · rw [h]; exact hs
  · obtain ⟨d, hd, e⟩ := Finset.mem_image.mp h
    rw [← e]
    unfold Slow at hd
    exact (Finset.mem_filter.mp hd).2

/-- `pair_comb` at a good point, with a pair chosen outside a null set. -/
lemma pair_result (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7)
    (h9 : {i : ℕ | a i = 9}.Finite) {s : ℝ} (hs : Good s) {N : Set ℝ} (hN : volume N = 0)
    (hNg : ∀ t ∈ Set.Ioo (0:ℝ) 4, t ∉ N → Good t) :
    ∃ b1, b1 ∈ Set.Ioo 0 4 ∧ b1 ∉ N ∧
      (#(Dset s) ≤ #(Dset b1) → 5 ≤ #(Dset s)) ∧
      (5 ≤ #(Dset b1) → Dset s ⊆ {3,4,5,7,14,17,19} ∧ 17 ∈ Dset s) := by
  obtain ⟨c, hcs, hc⟩ := slow_gap hs.1
  have hpos : 0 < min (s/2) (s - c) := lt_min (by linarith [hs.1]) (by linarith)
  obtain ⟨b1, ⟨hb0, hb1⟩, hb1N, hb2N⟩ := pick_pair s hpos hN
  have hb12 : b1 < s/2 := lt_of_lt_of_le hb1 (min_le_left _ _)
  have hb1c : b1 < s - c := lt_of_lt_of_le hb1 (min_le_right _ _)
  have hs4 := hs.2.1
  have hg1 : Good b1 := hNg b1 ⟨hb0, by linarith⟩ hb1N
  have hg2 : Good (s - b1) := hNg (s - b1) ⟨by linarith, by linarith⟩ hb2N
  have hgap : ∀ d ∈ Slow s, Phi d s < s - b1 := fun d hd => by linarith [hc d hd]
  obtain ⟨cp, cq, hcp, hcq, h1, h2, h7', hseq⟩ := pair_stage h35 h7 h9 hs hb0 hb12 hg1 hg2 hgap
  have hs0 : 0 ≤ s := hs.1.le
  have hsm := small_mem h35 h7 h9 hs0 hs4.le
  have hcomb := pair_comb (D := Dset s) (Fst := fun u => Fast u s)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        exacts [hsm.1, hsm.2.1, hsm.2.2])
    (fun p hp h3 h4 hf => prime_fast_mem hp h3 h4 hf)
    (fun hf => by
      obtain ⟨d, hd, hdu⟩ := fast_dvd (by simp) hf
      have h3 := (Finset.mem_Icc.mp (Dset_mem hd).1).1
      have : d ≤ 14 := Nat.le_of_dvd (by norm_num) hdu
      interval_cases d <;> first | omega | (left; exact hd) | (right; exact hd))
    (fun hf => by
      have := fast_inf hs.1 hf
      exact this h9)
    hcp hcq h2 h7' hseq
  exact ⟨b1, ⟨hb0, by linarith⟩, hb1N, fun h => hcomb.1 (h.trans h1),
    fun h => hcomb.2 (h.trans h1)⟩

/-- **Theorem 5.** 9 occurs infinitely often in A124056. -/
theorem nine_infinite (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7) :
    {i : ℕ | a i = 9}.Infinite := by
  by_contra h9'
  have h9 : {i : ℕ | a i = 9}.Finite := Set.not_infinite.mp h9'
  set G : Set ℝ := {t | t ∈ Set.Ioo 0 4 ∧ ¬ Good t} with hGdef
  have hG : volume G = 0 := by
    have := ae_iff.mp ae_good
    refine measure_mono_null (fun t ht => ?_) this
    simp only [Set.mem_ofPred_eq] at ht ⊢
    exact fun h => ht.2 (h ht.1)
  -- §4
  obtain ⟨r0, hpos, hlow⟩ := exists_r0
  have hlowN : volume {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) < r0} = 0 := by
    have h1 : volume (⋃ r : Fin r0, {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) = (r : ℕ)}) = 0 :=
      measure_iUnion_null fun r => hlow r r.2
    refine measure_mono_null (fun t ht => ?_) h1
    exact mem_iUnion.mpr ⟨⟨_, ht.2⟩, ht.1, rfl⟩
  obtain ⟨s, ⟨hsI, hsr⟩, hsG⟩ := pick_point hpos hG
  have hs : Good s := by
    by_contra h; exact hsG ⟨hsI, h⟩
  set N0 : Set ℝ := G ∪ {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) < r0}
  have hN0 : volume N0 = 0 := measure_union_null hG hlowN
  have hN0g : ∀ t ∈ Set.Ioo (0:ℝ) 4, t ∉ N0 → Good t := fun t ht hn => by
    by_contra h; exact hn (Or.inl ⟨ht, h⟩)
  obtain ⟨b1, hb1I, hb1N, hr, -⟩ := pair_result h35 h7 h9 hs hN0 hN0g
  have hb1r : r0 ≤ #(Dset b1) := by
    by_contra h; push Not at h; exact hb1N (Or.inr ⟨hb1I, h⟩)
  have hr0 : 5 ≤ r0 := by rw [← hsr]; exact hr (by omega)
  -- r ≥ 5 almost everywhere
  set N : Set ℝ := G ∪ {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) < 5}
  have hN : volume N = 0 := measure_union_null hG
    (measure_mono_null (fun t (ht : t ∈ {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) < 5}) =>
      (⟨ht.1, by have := ht.2; omega⟩ : t ∈ {t : ℝ | t ∈ Set.Ioo 0 4 ∧ #(Dset t) < r0})) hlowN)
  have hNg : ∀ t ∈ Set.Ioo (0:ℝ) 4, t ∉ N → Good t := fun t ht hn => by
    by_contra h; exact hn (Or.inl ⟨ht, h⟩)
  have hN5 : ∀ t ∈ Set.Ioo (0:ℝ) 4, t ∉ N → 5 ≤ #(Dset t) := fun t ht hn => by
    by_contra h; push Not at h; exact hn (Or.inr ⟨ht, h⟩)
  -- §5
  have sec5 : ∀ s, Good s → Dset s ⊆ {3,4,5,7,14,17,19} ∧ 17 ∈ Dset s := by
    intro s hs
    obtain ⟨b1, hb1I, hb1N, -, h⟩ := pair_result h35 h7 h9 hs hN hNg
    exact h (hN5 b1 hb1I hb1N)
  -- a point outside `N`
  have hI4 : volume (Set.Ioo (0:ℝ) 4) ≠ 0 := by
    rw [Real.volume_Ioo]; simp
  obtain ⟨s', hs'I, hs'N⟩ := pick_point hI4 hN
  have hs' := hNg s' hs'I hs'N
  have h17 : Inf 17 := fast_inf hs'.1 (Dset_mem (sec5 s' hs').2).2.1
  -- §6: a triple
  have hs0 := hs'I.1
  obtain ⟨b1, ⟨hb10, hb1q⟩, hb1N, hb2N⟩ := pick_pair s' (show 0 < s'/4 by linarith) hN
  set M : Set ℝ := N ∪ (fun x => s' - x) ⁻¹' N ∪ (fun x => b1 + x) ⁻¹' N ∪
    (fun x => (s' - b1) - x) ⁻¹' N ∪ {(s' - b1)/2}
  have hM : volume M = 0 := measure_union_null (measure_union_null (measure_union_null
    (measure_union_null hN (null_pre_sub s' hN)) (null_pre_add b1 hN)) (null_pre_sub _ hN))
    (measure_singleton _)
  obtain ⟨b2, ⟨hb2l, hb2h⟩, hb2M⟩ := pick_in (show s'/4 < s'/2 by linarith) hM
  simp only [M, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, not_or] at hb2M
  obtain ⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩, hm5⟩ := hb2M
  set b : Fin 3 → ℝ := ![b1, b2, s' - b1 - b2] with hbdef
  have hb0 : ∀ i, 0 < b i := by
    intro i; fin_cases i <;> simp [hbdef] <;> linarith
  have hbinj : Function.Injective b := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [hbdef] at e ⊢ <;>
      first | linarith | (exact hm5 (by linarith))
  have hcases : ∀ I : Finset (Fin 3), I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {2} ∨ I = {0,1} ∨
      I = {0,2} ∨ I = {1,2} ∨ I = Finset.univ := by decide
  have hsums : ∀ I : Finset (Fin 3), I.Nonempty → sI b I ∈ Set.Ioo (0:ℝ) 4 ∧ sI b I ∉ N := by
    intro I hI
    have hs4 := hs'I.2
    rcases hcases I with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp at hI
    · simp only [sI, Finset.sum_singleton, hbdef]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hb1N⟩
    · simp only [sI, Finset.sum_singleton, hbdef]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hm1⟩
    · simp only [sI, Finset.sum_singleton, hbdef]
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ?_⟩
      simpa [sub_sub] using hm4
    · rw [show sI b {0,1} = b1 + b2 by simp [sI, hbdef]]
      exact ⟨⟨by linarith, by linarith⟩, hm3⟩
    · rw [show sI b {0,2} = s' - b2 by simp [sI, hbdef]; try ring]
      exact ⟨⟨by linarith, by linarith⟩, hm2⟩
    · rw [show sI b {1,2} = s' - b1 by simp [sI, hbdef]; try ring]
      exact ⟨⟨by linarith, by linarith⟩, hb2N⟩
    · rw [show sI b Finset.univ = s' by simp [sI, hbdef, Fin.sum_univ_three]; try ring]
      exact ⟨hs'I, hs'N⟩
  have hgood : ∀ I : Finset (Fin 3), I.Nonempty → Good (sI b I) := fun I hI =>
    hNg _ (hsums I hI).1 (hsums I hI).2
  have h5 : ∀ I : Finset (Fin 3), I.Nonempty → 5 ≤ #(Dset (sI b I)) := fun I hI =>
    hN5 _ (hsums I hI).1 (hsums I hI).2
  exact triple_stage h35 h7 h9 h17 hb0 hbinj hgood h5 (sec5 _ (hgood _ ⟨0, Finset.mem_univ _⟩)).1

end A124056Seven

/-- **9 occurs infinitely often in OEIS A124056** (notes/11_nine.md, Theorem 5). -/
theorem FactorCounting.Parent.nine_infinite : {n : ℕ | FactorCounting.F n = 9}.Infinite :=
  A124056Seven.nine_infinite A124056Seven.three_to_five FactorCounting.Parent.seven_infinite

/-! The same statement for the official definition `OMA.S_mo_376929.F` (A124056 with offset 0). -/

theorem FactorCounting.Parent.nine_infinite_official :
    {n : ℕ | OMA.S_mo_376929.F n = 9}.Infinite := by
  rw [← FactorCounting.F_eq_official]
  exact FactorCounting.Parent.nine_infinite
