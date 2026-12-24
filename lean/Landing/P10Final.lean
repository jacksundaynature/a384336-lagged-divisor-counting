import Landing.P10Triple5
import FactorCounting.Bridge

/-!
# 10 occurs infinitely often in A124056 (notes/12_ten.md, Theorem 6)

Part of the Lean proof that 10 occurs infinitely often in A124056 (modules P10Fast to P10Final): notes/12_ten.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P9Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

Assume that 10 is finite.
* Proposition 1 (`prop1`): `D(t) ∈ {A₅, A₆}` at every good `t`.
* Take a good `s ∈ (0, 2)`.
  - If `D(s) = A₆`, a triple chosen outside a null set gives a contradiction (`triple_A6`).
  - If `D(s) = A₅`, then 19 is slow at `s`, hence (upper semicontinuity of `φ_19` at the good point
    `s`) slow on `(s, s + δ]`, so `D = A₅` at good points there. Sizes `b₂, b₃` (small, below
    `s − max φ_slow(s)`) and `Δ ∈ (0, δ)` chosen outside null sets give the six primes of
    `triple_A5`, which is a contradiction.

The choices outside null sets use only that Lebesgue measure is invariant under `x ↦ c ± x`.
-/
open Finset Filter MeasureTheory Set

namespace A124056Seven

/-- **Theorem 6.** 10 occurs infinitely often in A124056. -/
theorem ten_infinite (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) (h7 : Inf 7) :
    {i : ℕ | a i = 10}.Infinite := by
  classical
  by_contra h10'
  have h10 : {i : ℕ | a i = 10}.Finite := Set.not_infinite.mp h10'
  set G : Set ℝ := {t | t ∈ Set.Ioo 0 4 ∧ ¬ Good t} with hGdef
  have hG : volume G = 0 := by
    have := ae_iff.mp ae_good
    refine measure_mono_null (fun t ht => ?_) this
    simp only [Set.mem_ofPred_eq] at ht ⊢
    exact fun h => ht.2 (h ht.1)
  have hNg : ∀ t ∈ Set.Ioo (0:ℝ) 4, t ∉ G → Good t := fun t ht hn => by
    by_contra h; exact hn ⟨ht, h⟩
  have P1 : ∀ t, Good t → Dset t = {3,4,5,7,17} ∨ Dset t = {3,4,5,7,17,19} :=
    fun t ht => prop1 h35 h7 h10 ht hG hNg
  have h5 : ∀ t, Good t → 5 ≤ #(Dset t) := fun t ht => by
    rcases P1 t ht with h|h <;> rw [h] <;> decide
  have hsub6 : ∀ t, Good t → Dset t ⊆ {3,4,5,7,17,19} := fun t ht => by
    rcases P1 t ht with h|h <;> rw [h]
    · decide
  have hI2 : volume (Set.Ioo (0:ℝ) 2) ≠ 0 := by
    rw [Real.volume_Ioo]; simp
  obtain ⟨s, hsI, hsG⟩ := pick_point hI2 hG
  have hs4 : s < 4 := by linarith [hsI.2]
  have hs : Good s := hNg s ⟨hsI.1, hs4⟩ hsG
  have hs0 := hsI.1
  have hs2 : s < 2 := hsI.2
  rcases P1 s hs with hA5 | hA6
  · -- case `A₅`
    -- 19 is slow at `s`, hence near `s`
    have h19s : Phi 19 s < s := by
      have hle := Phi_le (v := 19) (by norm_num) (by norm_num) hs0.le hs4.le
      refine lt_of_le_of_ne hle (fun e => ?_)
      have := prime_fast_mem (s := s) (by norm_num) (by norm_num) (by norm_num) e
      rw [hA5] at this; simp at this
    obtain ⟨δ, hδ, hnearδ⟩ := near_all hs (κ := 1) (ε := (s - Phi 19 s)/2) one_pos
      (by linarith)
    have hD5 : ∀ u, s < u → u ≤ s + δ → Good u → Dset u = {3,4,5,7,17} := by
      intro u hu1 hu2 hgu
      rcases P1 u hgu with h|h
      · exact h
      · exfalso
        have h19 : (19:ℕ) ∈ Dset u := by rw [h]; decide
        have hf := (Dset_mem h19).2.1
        have := (hnearδ u (by rw [abs_le]; constructor <;> linarith) 19 (by simp)).1
        unfold Fast at hf
        linarith
    obtain ⟨c, hcs, hc⟩ := slow_gap hs0
    set m : ℝ := min (s/8) (min (s - c) δ) with hmdef
    have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith) hδ)
    have hm1 : m ≤ s/8 := min_le_left _ _
    have hm2 : m ≤ s - c := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨b2, ⟨hb20, hb2m⟩, hb2G, hsb2G⟩ := pick_pair s hm hG
    set M3 : Set ℝ := G ∪ (fun x => s - x) ⁻¹' G ∪ (fun x => b2 + x) ⁻¹' G ∪
      (fun x => (s - b2) - x) ⁻¹' G
    have hM3 : volume M3 = 0 := measure_union_null (measure_union_null (measure_union_null hG
      (null_pre_sub s hG)) (null_pre_add b2 hG)) (null_pre_sub _ hG)
    obtain ⟨b3, ⟨hb30, hb3b2⟩, hb3M⟩ := pick_in hb20 hM3
    simp only [M3, Set.mem_union, Set.mem_preimage, not_or] at hb3M
    obtain ⟨⟨⟨g3, g3'⟩, g23⟩, g1⟩ := hb3M
    set MΔ : Set ℝ := (fun x => s + x) ⁻¹' G ∪ (fun x => (b2 + b3) + x) ⁻¹' G ∪
      (fun x => (s - b2) + x) ⁻¹' G ∪ (fun x => (s - b3) + x) ⁻¹' G
    have hMΔ : volume MΔ = 0 := measure_union_null (measure_union_null (measure_union_null
      (null_pre_add s hG) (null_pre_add _ hG)) (null_pre_add _ hG)) (null_pre_add _ hG)
    obtain ⟨Δ, ⟨hΔ0, hΔm⟩, hΔM⟩ := pick_in hm hMΔ
    simp only [MΔ, Set.mem_union, Set.mem_preimage, not_or] at hΔM
    obtain ⟨⟨⟨gsΔ, gq1⟩, gq2⟩, gq3⟩ := hΔM
    set b : Fin 6 → ℝ := ![s - b2 - b3, b2, b3, b2 + b3 + Δ, s + Δ - b2, s + Δ - b3] with hbdef
    have hb0 : ∀ i, 0 < b i := by
      intro i; fin_cases i <;> simp [hbdef] <;> linarith
    have hbinj : Function.Injective b := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [hbdef] at e ⊢ <;> linarith
    have hgood' : ∀ x, x ∈ Set.Ioo (0:ℝ) 4 → x ∉ G → Good x := hNg
    have e0 : sI b {0} = s - b2 - b3 := by simp [sI, hbdef]
    have e1 : sI b {1} = b2 := by simp [sI, hbdef]
    have e2 : sI b {2} = b3 := by simp [sI, hbdef]
    have e3 : sI b {3} = b2 + b3 + Δ := by simp [sI, hbdef]
    have e4 : sI b {4} = s + Δ - b2 := by simp [sI, hbdef]
    have e5 : sI b {5} = s + Δ - b3 := by simp [sI, hbdef]
    have e01 : sI b {0,1} = s - b3 := by simp [sI, hbdef]; try ring
    have e02 : sI b {0,2} = s - b2 := by simp [sI, hbdef]; try ring
    have e12 : sI b {1,2} = b2 + b3 := by simp [sI, hbdef]
    have e012 : sI b {0,1,2} = s := by simp [sI, hbdef]; try ring
    have e03 : sI b {0,3} = s + Δ := by simp [sI, hbdef]; try ring
    have e14 : sI b {1,4} = s + Δ := by simp [sI, hbdef]; try ring
    have e25 : sI b {2,5} = s + Δ := by simp [sI, hbdef]; try ring
    have gsΔ' : Good (s + Δ) := hgood' _ ⟨by linarith, by linarith⟩ gsΔ
    have hgood : ∀ I ∈ F6, Good (sI b I) := by
      intro I hI
      simp only [F6, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [e0]; exact hgood' _ ⟨by linarith, by linarith⟩ (by simpa [sub_sub] using g1)
      · rw [e1]; exact hgood' _ ⟨by linarith, by linarith⟩ hb2G
      · rw [e2]; exact hgood' _ ⟨by linarith, by linarith⟩ g3
      · rw [e01]; exact hgood' _ ⟨by linarith, by linarith⟩ g3'
      · rw [e02]; exact hgood' _ ⟨by linarith, by linarith⟩ hsb2G
      · rw [e12]; exact hgood' _ ⟨by linarith, by linarith⟩ g23
      · rw [e012]; exact hs
      · rw [e3]; exact hgood' _ ⟨by linarith, by linarith⟩ gq1
      · rw [e4]; exact hgood' _ ⟨by linarith, by linarith⟩ (by simpa [add_sub_right_comm] using gq2)
      · rw [e5]; exact hgood' _ ⟨by linarith, by linarith⟩ (by simpa [add_sub_right_comm] using gq3)
      · rw [e03]; exact gsΔ'
      · rw [e14]; exact gsΔ'
      · rw [e25]; exact gsΔ'
    have hDa : Dset (s + Δ) = {3,4,5,7,17} := hD5 _ (by linarith) (by linarith) gsΔ'
    have hnear : ∀ v ∈ Slow s, Phi v s < s - b2 := fun v hv => by linarith [hc v hv]
    exact triple_A5 h35 h7 h10 hb0 hbinj hgood (fun I hI => h5 _ (hgood I hI))
      (by rw [e012]; exact hA5) (by rw [e03]; exact hDa) (by rw [e14]; exact hDa)
      (by rw [e25]; exact hDa) (by rw [e012, e03]; linarith) (by rw [e012, e14]; linarith)
      (by rw [e012, e25]; linarith)
      (fun v hv => by rw [e012] at hv ⊢; rw [e01]; linarith [hnear v hv])
      (fun v hv => by rw [e012] at hv ⊢; rw [e02]; exact hnear v hv)
      (by rw [e12]; exact hsub6 _ (by have := hgood {1,2} (by decide); rwa [e12] at this))
  · -- case `A₆`: a triple
    obtain ⟨b1, ⟨hb10, hb1q⟩, hb1N, hb2N⟩ := pick_pair s (show 0 < s/4 by linarith) hG
    set M : Set ℝ := G ∪ (fun x => s - x) ⁻¹' G ∪ (fun x => b1 + x) ⁻¹' G ∪
      (fun x => (s - b1) - x) ⁻¹' G ∪ {(s - b1)/2}
    have hM : volume M = 0 := measure_union_null (measure_union_null (measure_union_null
      (measure_union_null hG (null_pre_sub s hG)) (null_pre_add b1 hG)) (null_pre_sub _ hG))
      (measure_singleton _)
    obtain ⟨b2, ⟨hb2l, hb2h⟩, hb2M⟩ := pick_in (show s/4 < s/2 by linarith) hM
    simp only [M, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, not_or] at hb2M
    obtain ⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩, hm5⟩ := hb2M
    set b : Fin 3 → ℝ := ![b1, b2, s - b1 - b2] with hbdef
    have hb0 : ∀ i, 0 < b i := by
      intro i; fin_cases i <;> simp [hbdef] <;> linarith
    have hbinj : Function.Injective b := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [hbdef] at e ⊢ <;>
        first | linarith | (exact hm5 (by linarith))
    have hcases : ∀ I : Finset (Fin 3), I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {2} ∨ I = {0,1} ∨
        I = {0,2} ∨ I = {1,2} ∨ I = Finset.univ := by decide
    have hsums : ∀ I : Finset (Fin 3), I.Nonempty → sI b I ∈ Set.Ioo (0:ℝ) 4 ∧ sI b I ∉ G := by
      intro I hI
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
      · rw [show sI b {0,2} = s - b2 by simp [sI, hbdef]; try ring]
        exact ⟨⟨by linarith, by linarith⟩, hm2⟩
      · rw [show sI b {1,2} = s - b1 by simp [sI, hbdef]; try ring]
        exact ⟨⟨by linarith, by linarith⟩, hb2N⟩
      · rw [show sI b Finset.univ = s by simp [sI, hbdef, Fin.sum_univ_three]; try ring]
        exact ⟨⟨hs0, hs4⟩, hsG⟩
    have hgood : ∀ I : Finset (Fin 3), I.Nonempty → Good (sI b I) := fun I hI =>
      hNg _ (hsums I hI).1 (hsums I hI).2
    have hsu : sI b Finset.univ = s := by simp [sI, hbdef, Fin.sum_univ_three]; try ring
    exact triple_A6 h35 h10 hb0 hbinj hgood (fun I hI => h5 _ (hgood I hI))
      (by rw [hsu]; exact hA6)

end A124056Seven

/-- **10 occurs infinitely often in OEIS A124056** (notes/12_ten.md, Theorem 6). -/
theorem FactorCounting.Parent.ten_infinite : {n : ℕ | FactorCounting.F n = 10}.Infinite :=
  A124056Seven.ten_infinite A124056Seven.three_to_five FactorCounting.Parent.seven_infinite

/-! The same statement for the official definition `OMA.S_mo_376929.F` (A124056 with offset 0). -/

theorem FactorCounting.Parent.ten_infinite_official :
    {n : ℕ | OMA.S_mo_376929.F n = 10}.Infinite := by
  rw [← FactorCounting.F_eq_official]
  exact FactorCounting.Parent.ten_infinite
