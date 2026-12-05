import Landing.LFiveSix

/-!
# A384336: the general emitter lemma

A value `v ≥ 3` that recurs, and whose proper divisors `≥ 3` all occur only finitely often, outputs every
sufficiently large integer (notes/06 Corollary E3(a); the "granted theorem" of reviews/ANS-005).
This is step 1 of the Lean design for Theorem 7 of ANS-005 (see reviews/ANS-006).
-/

namespace FactorCounting.Lag

open OMA.R_oeis_a384336_R1

local notation3 "A" => OMA.S_oeis_a384336.a

theorem emitter_general {v : ℕ} (hv3 : 3 ≤ v) (hrec : {i : ℕ | A i = v}.Infinite)
    (hmin : ∀ d, d ∣ v → 3 ≤ d → d ≠ v → {i : ℕ | A i = d}.Finite) :
    ∃ M, ∀ x, M ≤ x → ∃ i, A i = v ∧ A (i + 1) = x := by
  classical
  -- after time T, no proper divisor ≥ 3 of v occurs
  have hfin : (⋃ d ∈ (v.divisors.filter (fun d => 3 ≤ d ∧ d ≠ v)), {i : ℕ | A i = d}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun d hd => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      exact hmin d hd.1.1 hd.2.1 hd.2.2
  obtain ⟨T₀, hT₀⟩ := hfin.bddAbove
  set T := max T₀ 5 with hT
  have hcv : ∀ t, T < t → c id t ∣ v → c id t = v := by
    intro t ht hd
    rw [← a_eq_c_at] at hd ⊢
    by_contra hne
    have h3 : 3 ≤ A t := A_ge_three (by omega)
    have hmem : t ∈ (⋃ d ∈ (v.divisors.filter (fun d => 3 ≤ d ∧ d ≠ v)), {i : ℕ | A i = d}) := by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter, Nat.mem_divisors, exists_prop]
      exact ⟨A t, ⟨⟨hd, by omega⟩, h3, hne⟩, rfl⟩
    have := hT₀ hmem
    omega
  have hs : ∀ N, ∃ n > N, c id n = v := by
    intro N
    obtain ⟨n, hn, hnN⟩ := hrec.exists_gt N
    exact ⟨n, hnN, by rw [← a_eq_c_at]; exact hn⟩
  have hunb : ∀ k, ∃ N, k ≤ Dg id N v := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, hns⟩ := hs N
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨m + 1, ?_⟩
      rw [Dg_succ, if_pos (by simp [hns])]
      have := Dg_mono (g := id) v (show N ≤ m by omega)
      omega
  refine ⟨Dg id (T + 1) v, fun x hx => ?_⟩
  obtain ⟨N, hN⟩ := hunb (x + 1)
  have hTN : T + 1 ≤ N := by
    by_contra h
    have := Dg_mono (g := id) v (show N ≤ T + 1 by omega)
    omega
  obtain ⟨t, ht1, ht2, htd, htv⟩ :=
    gen_counter_hit_exists hTN (show Dg id (T + 1) v < x + 1 by omega) hN
  have hts : c id t = v := hcv t (by omega) htd
  refine ⟨t, by rw [a_eq_c_at]; exact hts, ?_⟩
  rw [a_eq_c_at, c_succ (by omega)]
  change Dg id t (c id t) - 1 = x
  rw [hts, htv]
  omega

end FactorCounting.Lag
