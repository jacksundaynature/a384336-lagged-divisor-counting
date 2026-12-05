import Landing.PBasic

/-!
# A124056: the harmonic-weight pair inequality (ANS-018, Lemma 1, finite form)

For the first `N` transitions `F 0 → F 1 → … → F N`, let `h(d) = #{t < N : F t = d}`,
`H = ∑_{d ≤ M} h(d)/d`, `M ≥ max_{t ≤ N} F t` and `T ≥ max_{t < N} τ(F t)` (`T ≥ 1`). Then for every real `R > 0`:

    N − 3 ≤ 2 R H + (M T H / R)².

Proof (ANS-018): a value `> R` is preceded by a multiple of a heavy divisor `d` (`h(d) > R/T`); the multiples of
heavy divisors up to `M` number at most `M T H / R`; at most `R H + 1` positions carry values `≤ R`; and the pairs
`(F t, F (t+1))` are distinct.
-/

namespace FactorCounting.Parent

open FactorCounting

/-- `h(d)` for the first `N` sources. -/
def hc (N d : ℕ) : ℕ := ((Finset.range N).filter (fun t => F t = d)).card

/-- The harmonic weight `H = ∑_{d ≤ M} h(d)/d`. -/
noncomputable def Hs (N M : ℕ) : ℝ := ∑ d ∈ Finset.range (M + 1), (hc N d : ℝ) / d

theorem Hs_nonneg (N M : ℕ) : 0 ≤ Hs N M := by
  unfold Hs; exact Finset.sum_nonneg fun d _ => by positivity

/-- Pair injectivity of the parent sequence. -/
theorem pair_inj {a b : ℕ} (h1 : F a = F b) (h2 : F (a + 1) = F (b + 1)) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := succ_lt_succ h rfl h1.symm; omega
  · have := succ_lt_succ h rfl h1; omega

/-- Few positions carry small values. -/
theorem low_count (N M : ℕ) {R : ℝ} (hR : 0 < R) (hM : ∀ t < N, F t ≤ M) :
    (((Finset.range N).filter (fun t => (F t : ℝ) ≤ R)).card : ℝ) ≤ R * Hs N M := by
  classical
  set D := (Finset.range (M + 1)).filter (fun d : ℕ => (d : ℝ) ≤ R)
  have hfib : ((Finset.range N).filter (fun t => (F t : ℝ) ≤ R)).card = ∑ d ∈ D, hc N d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := D)]
    · apply Finset.sum_congr rfl
      intro d hd
      unfold hc
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rw [h3]; exact (Finset.mem_filter.mp hd).2
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht
      simp only [D, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨Nat.lt_succ_of_le (hM t ht.1), ht.2⟩
  rw [hfib]
  push_cast
  unfold Hs
  rw [Finset.mul_sum]
  calc ∑ d ∈ D, (hc N d : ℝ) ≤ ∑ d ∈ D, R * ((hc N d : ℝ) / d) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdR := (Finset.mem_filter.mp hd).2
        rcases Nat.eq_zero_or_pos d with h0 | hpos
        · subst h0
          have : hc N 0 = 0 := by
            unfold hc; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t _; exact (F_pos t).ne'
          simp [this]
        · have hd0 : (0 : ℝ) < d := by exact_mod_cast hpos
          rw [mul_div_assoc', le_div_iff₀ hd0]
          have : (0 : ℝ) ≤ hc N d := by positivity
          nlinarith
    _ ≤ ∑ d ∈ Finset.range (M + 1), R * ((hc N d : ℝ) / d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro d _ _; positivity

/-- Multiples of `d` in `[1, M]`. -/
theorem card_multiples (d M : ℕ) (hd : 1 ≤ d) :
    ((Finset.range (M + 1)).filter (fun n => 1 ≤ n ∧ d ∣ n)).card ≤ M / d := by
  classical
  have hsub : (Finset.range (M + 1)).filter (fun n => 1 ≤ n ∧ d ∣ n) ⊆
      (Finset.Icc 1 (M / d)).image (fun k => k * d) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnM, hn1, k, rfl⟩ := hn
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨k, ⟨?_, ?_⟩, by ring⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hn1
      · exact h
    · rw [Nat.le_div_iff_mul_le hd]; rw [mul_comm]; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- **ANS-018, Lemma 1 (finite form).** -/
theorem harmonic_pairs (N M T : ℕ) {R : ℝ} (hR : 0 < R) (hM : ∀ t ≤ N, F t ≤ M)
    (hT : ∀ t < N, (F t).divisors.card ≤ T) (hT1 : 1 ≤ T) :
    (N : ℝ) - 3 ≤ 2 * R * Hs N M + ((M : ℝ) * T * Hs N M / R) ^ 2 := by
  classical
  set H := Hs N M with hH
  have hH0 : 0 ≤ H := Hs_nonneg N M
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  -- heavy divisors and their multiples
  set Hv := (Finset.range (M + 1)).filter (fun d => 1 ≤ d ∧ R / T < (hc N d : ℝ)) with hHv
  set B := (Finset.range (M + 1)).filter (fun n => 1 ≤ n ∧ ∃ d ∈ Hv, d ∣ n) with hB
  have hBcard : (B.card : ℝ) ≤ (M : ℝ) * T * H / R := by
    have hsub : B ⊆ Hv.biUnion (fun d => (Finset.range (M + 1)).filter (fun n => 1 ≤ n ∧ d ∣ n)) := by
      intro n hn
      simp only [hB, Finset.mem_filter] at hn
      obtain ⟨hnr, hn1, d, hd, hdn⟩ := hn
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨d, hd, hnr, hn1, hdn⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((∑ d ∈ Hv, ((Finset.range (M + 1)).filter (fun n => 1 ≤ n ∧ d ∣ n)).card : ℕ) : ℝ) ≤
        ∑ d ∈ Hv, (M : ℝ) / d := by
      push_cast
      apply Finset.sum_le_sum
      intro d hd
      have hd1 := (Finset.mem_filter.mp hd).2.1
      have hc := card_multiples d M hd1
      calc (((Finset.range (M + 1)).filter (fun n => 1 ≤ n ∧ d ∣ n)).card : ℝ)
          ≤ ((M / d : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ (M : ℝ) / d := Nat.cast_div_le
    have h3 : ∑ d ∈ Hv, (M : ℝ) / d ≤ (M : ℝ) * T / R * H := by
      calc ∑ d ∈ Hv, (M : ℝ) / d ≤ ∑ d ∈ Hv, (M : ℝ) * T / R * ((hc N d : ℝ) / d) := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨-, hd1, hheavy⟩ := Finset.mem_filter.mp hd
            have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
            rw [div_lt_iff₀ hT0] at hheavy
            have hM0 : (0 : ℝ) ≤ M := by positivity
            rw [div_le_iff₀ hd0]
            have e : (M : ℝ) * T / R * ((hc N d : ℝ) / d) * d = M * (T * hc N d) / R := by
              field_simp
            rw [e, le_div_iff₀ hR]
            nlinarith
        _ = (M : ℝ) * T / R * ∑ d ∈ Hv, (hc N d : ℝ) / d := by rw [Finset.mul_sum]
        _ ≤ (M : ℝ) * T / R * H := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hH]; unfold Hs
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro d _ _; positivity
    have := (Nat.cast_le (α := ℝ)).mpr h1
    calc (B.card : ℝ) ≤ _ := this
      _ ≤ _ := h2
      _ ≤ (M : ℝ) * T / R * H := h3
      _ = (M : ℝ) * T * H / R := by ring
  -- a value > R is preceded by an element of B
  have hpred : ∀ t, t < N → R < (F (t + 1) : ℝ) → F t ∈ B := by
    intro t ht hlarge
    have hFt := F_pos t
    have hMt := hM t ht.le
    simp only [hB, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    by_contra hno
    push Not at hno
    have hsum : (F (t + 1) : ℝ) ≤ R := by
      rw [F_succ_sum]
      push_cast
      calc ∑ d ∈ (F t).divisors, (occ t d : ℝ) ≤ ∑ _d ∈ (F t).divisors, R / T := by
            apply Finset.sum_le_sum
            intro d hd
            have hdF := Nat.dvd_of_mem_divisors hd
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdF hFt
            have hdM : d ≤ M := (Nat.le_of_dvd hFt hdF).trans hMt
            have hle : occ t d ≤ hc N d := by
              unfold occ hc
              apply Finset.card_le_card
              intro j
              simp only [Finset.mem_filter, Finset.mem_range]
              rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            have hnh : ¬ R / T < (hc N d : ℝ) := by
              intro hlt
              exact hno d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd1, hlt⟩) hdF
            push Not at hnh
            calc (occ t d : ℝ) ≤ hc N d := by exact_mod_cast hle
              _ ≤ R / T := hnh
        _ = ((F t).divisors.card : ℝ) * (R / T) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T : ℝ) * (R / T) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hT t ht
        _ = R := by field_simp
    linarith
  -- good times
  set G := (Finset.range (N - 1)).filter (fun t => R < (F (t + 1) : ℝ) ∧ R < (F (t + 2) : ℝ)) with hG
  have hGB : G.card ≤ B.card * B.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => (F t, F (t + 1)))
    · intro t ht
      obtain ⟨htr, h1, h2⟩ := by simpa [hG] using ht
      simp only [Finset.mem_coe, Finset.mem_product]
      exact ⟨hpred t (by omega) h1, hpred (t + 1) (by omega) h2⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact pair_inj hab.1 hab.2
  -- bad times
  set Lo := (Finset.range N).filter (fun t => (F t : ℝ) ≤ R) with hLo
  have hLo := low_count N M hR (fun t ht => hM t ht.le)
  have hbad : (Finset.range (N - 1)).card ≤ G.card + 2 * (Lo.card + 1) := by
    have hsub : Finset.range (N - 1) ⊆ G ∪ ((Lo.image (fun s => s - 1)) ∪ (Lo.image (fun s => s - 2)) ∪
        {N - 2, N - 3}) := by
      intro t ht
      have htN := Finset.mem_range.mp ht
      by_cases hg : R < (F (t + 1) : ℝ) ∧ R < (F (t + 2) : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hg⟩)
      · apply Finset.mem_union_right
        rw [not_and_or] at hg
        rcases hg with h | h
        · push Not at h
          by_cases hN : t + 1 < N
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, h⟩, by omega⟩
          · apply Finset.mem_union_right; simp; omega
        · push Not at h
          by_cases hN : t + 2 < N
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨t + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, h⟩, by omega⟩
          · apply Finset.mem_union_right; simp; omega
    have := Finset.card_le_card hsub
    have := Finset.card_union_le G ((Lo.image (fun s => s - 1)) ∪ (Lo.image (fun s => s - 2)) ∪ {N - 2, N - 3})
    have := Finset.card_union_le ((Lo.image (fun s => s - 1)) ∪ (Lo.image (fun s => s - 2))) {N - 2, N - 3}
    have := Finset.card_union_le (Lo.image (fun s => s - 1)) (Lo.image (fun s => s - 2))
    have := Finset.card_image_le (s := Lo) (f := fun s => s - 1)
    have := Finset.card_image_le (s := Lo) (f := fun s => s - 2)
    have := Finset.card_le_two (a := N - 2) (b := N - 3)
    omega
  rw [Finset.card_range] at hbad
  have hbadR : (N : ℝ) - 1 ≤ (G.card : ℝ) + 2 * ((Lo.card : ℝ) + 1) := by
    have : ((N - 1 : ℕ) : ℝ) ≥ (N : ℝ) - 1 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · rw [Nat.cast_sub h]; simp
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ (G.card : ℝ) + 2 * ((Lo.card : ℝ) + 1) := by exact_mod_cast hbad
    linarith
  have hGR : (G.card : ℝ) ≤ (B.card : ℝ) * B.card := by exact_mod_cast hGB
  have hB0 : (0 : ℝ) ≤ B.card := by positivity
  have hBsq : (B.card : ℝ) * B.card ≤ ((M : ℝ) * T * H / R) ^ 2 := by
    rw [sq]; exact mul_le_mul hBcard hBcard hB0 (le_trans hB0 hBcard)
  nlinarith

end FactorCounting.Parent
