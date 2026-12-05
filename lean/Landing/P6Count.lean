import Landing.P6W3
import Landing.PFive

/-!
# A124056 under "6 occurs finitely often": the counting inequalities (ANS-011 (10), (11), (12), (17), (18))

With `P = T6 + T7 + T11 + 20` and `G P x` the number of primes `p ≤ x` with `P < p`:
* `c_first3`: an emitter `v` (successor `k + occ n v`) with count `occ N v` gives `G P (k + occ N v) ≤ occ (N+2) 3`.
* `c_two_p`: the same emitter gives `G P ((k + occ N v) / 2) ≤ occ (N+2) 5` (Lemma 2 of ANS-011).
* `c_second4`: `G P (min (2 + occ N 3) (2 + occ N 5)) ≤ occ (N+2) 4`.
* `c_pairs`: `(G P L).choose 2 ≤ occ (N+1) 3 + occ (N+1) 4 + occ (N+1) 5 + occ (N+1) 8`.
* `c_eight`: `G P (occ N 8) ≤ occ N 4`.
-/

namespace FactorCounting.Parent

open FactorCounting

theorem D_three_eight : D 3 8 = 3 := by decide

section C6

variable {T6 T7 T11 : ℕ} (hT6 : ∀ n, F n = 6 → n ≤ T6) (hT7 : ∀ n, F n = 7 → n ≤ T7)
  (hT11 : ∀ n, F n = 11 → n ≤ T11)
include hT6 hT7 hT11

theorem c_first3 {v k : ℕ} (hform : ∀ n, F n = v → F (n + 1) = k + occ n v) (hk : k ≤ 3) (N : ℕ) :
    G (T6 + T7 + T11 + 20) (k + occ N v) ≤ occ (N + 2) 3 := by
  classical
  set S := (Finset.range (k + occ N v + 1)).filter (fun p => p.Prime ∧ T6 + T7 + T11 + 20 < p)
  have hex : ∀ y ∈ S, ∃ t, F t = y ∧ (∀ j < t, F j ≠ y) := by
    intro y hy
    obtain ⟨-, hyp, -⟩ := by simpa [S] using hy
    exact first_occ (by have := hyp.two_le; omega)
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y + 1 ∈ (Finset.range (N + 2 + 1)).filter (fun j => F j = 3) := by
    intro y hy
    have hy' : y < k + occ N v + 1 ∧ y.Prime ∧ T6 + T7 + T11 + 20 < y := by simpa [S] using hy
    obtain ⟨ht, hfirst⟩ := hτ y hy
    obtain ⟨n, hnN, -, hny⟩ := emits_by hform (show k + 1 ≤ y by omega) (show y ≤ k + occ N v by omega)
    have hle : τ y ≤ n + 1 := by
      by_contra hlt; push Not at hlt; exact hfirst (n + 1) hlt hny
    have hs := prime_succ hy'.2.1 ht (by have := F_le (τ y); omega)
    rw [occ_first ht hfirst] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun y => τ y + 1) (S : Set ℕ) := by
    intro y hy z hz hyz
    simp only at hyz
    have e : τ y = τ z := by omega
    have h1 := (hτ y hy).1
    have h2 := (hτ z hz).1
    rw [e, h2] at h1
    exact h1.symm
  exact Finset.card_le_card_of_injOn _ hmaps hinj

theorem c_two_p {v k : ℕ} (hform : ∀ n, F n = v → F (n + 1) = k + occ n v) (hk : k ≤ 3) (N : ℕ) :
    G (T6 + T7 + T11 + 20) ((k + occ N v) / 2) ≤ occ (N + 2) 5 := by
  classical
  set S := (Finset.range ((k + occ N v) / 2 + 1)).filter (fun p => p.Prime ∧ T6 + T7 + T11 + 20 < p)
  have hex : ∀ y ∈ S, ∃ u, u ≤ N + 1 ∧ (F u = y ∨ F u = 2 * y) ∧ F (u + 1) = 5 := by
    intro y hy
    have hy' : y < (k + occ N v) / 2 + 1 ∧ y.Prime ∧ T6 + T7 + T11 + 20 < y := by simpa [S] using hy
    have h2y : 2 * y ≤ k + occ N v := by omega
    obtain ⟨n1, hn1N, hn1, hocc1⟩ := rank_le (v := v) (r := y - k) (N := N) (by omega) (by omega)
    obtain ⟨n2, hn2N, hn2, hocc2⟩ := rank_le (v := v) (r := 2 * y - k) (N := N) (by omega) (by omega)
    have hy1 : F (n1 + 1) = y := by rw [hform n1 hn1, hocc1]; omega
    have hy2 : F (n2 + 1) = 2 * y := by rw [hform n2 hn2, hocc2]; omega
    have h12 : n1 < n2 := by
      by_contra hle; push Not at hle
      have := occ_mono' v hle; omega
    have hpt : 1 ≤ occ (n2 + 1) y := by
      unfold occ
      exact Finset.card_pos.mpr ⟨n1 + 1, by
        simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hy1⟩⟩
    obtain ⟨u, hu, hFu, hu5⟩ := two_p_five hT6 hT7 hT11 hy'.2.1 hy'.2.2 hy2 hpt
    exact ⟨u, by omega, hFu, hu5⟩
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y + 1 ∈ (Finset.range (N + 2 + 1)).filter (fun j => F j = 5) := by
    intro y hy
    obtain ⟨h1, -, h3⟩ := hτ y hy
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h3⟩
  have hinj : Set.InjOn (fun y => τ y + 1) (S : Set ℕ) := by
    intro y hy z hz hyz
    simp only at hyz
    have e : τ y = τ z := by omega
    have hy' : y < (k + occ N v) / 2 + 1 ∧ y.Prime ∧ T6 + T7 + T11 + 20 < y := by simpa [S] using hy
    have hz' : z < (k + occ N v) / 2 + 1 ∧ z.Prime ∧ T6 + T7 + T11 + 20 < z := by simpa [S] using hz
    have hyodd := hy'.2.1.eq_one_or_self_of_dvd 2
    have hzodd := hz'.2.1.eq_one_or_self_of_dvd 2
    obtain ⟨-, hFy, -⟩ := hτ y hy
    obtain ⟨-, hFz, -⟩ := hτ z hz
    rw [e] at hFy
    rcases hFy with h1 | h1 <;> rcases hFz with h2 | h2
    · omega
    · exfalso; have := hyodd ⟨z, by omega⟩; omega
    · exfalso; have := hzodd ⟨y, by omega⟩; omega
    · omega
  exact Finset.card_le_card_of_injOn _ hmaps hinj

theorem c_second4 (N : ℕ) :
    G (T6 + T7 + T11 + 20) (min (2 + occ N 3) (2 + occ N 5)) ≤ occ (N + 2) 4 := by
  classical
  set S := (Finset.range (min (2 + occ N 3) (2 + occ N 5) + 1)).filter
    (fun p => p.Prime ∧ T6 + T7 + T11 + 20 < p)
  have hex : ∀ y ∈ S, ∃ m, m ≤ N + 1 ∧ F m = y ∧ F (m + 1) = 4 := by
    intro y hy
    have hy' : y < min (2 + occ N 3) (2 + occ N 5) + 1 ∧ y.Prime ∧ T6 + T7 + T11 + 20 < y := by
      simpa [S] using hy
    obtain ⟨a, haN, ha, hay⟩ := emits_by form3 (show 2 + 1 ≤ y by omega) (show y ≤ 2 + occ N 3 by omega)
    obtain ⟨c, hcN, hc, hcy⟩ := emits_by form5 (show 2 + 1 ≤ y by omega) (show y ≤ 2 + occ N 5 by omega)
    have hac : a + 1 ≠ c + 1 := by intro e; have : a = c := by omega
                                   subst this; omega
    have h2 := two_le_occ hac (M := N + 1) (by omega) (by omega) hay hcy
    obtain ⟨m, hmN, hm, hocc⟩ := rank_le (v := y) (r := 2) (N := N + 1) (by omega) h2
    have hs := prime_succ hy'.2.1 hm (by have := hy'.2.1.two_le; have := F_le m; omega)
    rw [hocc] at hs
    exact ⟨m, hmN, hm, by omega⟩
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y + 1 ∈ (Finset.range (N + 2 + 1)).filter (fun j => F j = 4) := by
    intro y hy
    obtain ⟨h1, -, h3⟩ := hτ y hy
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h3⟩
  have hinj : Set.InjOn (fun y => τ y + 1) (S : Set ℕ) := by
    intro y hy z hz hyz
    simp only at hyz
    have e : τ y = τ z := by omega
    have h1 := (hτ y hy).2.1
    have h2 := (hτ z hz).2.1
    rw [e, h2] at h1
    exact h1.symm
  exact Finset.card_le_card_of_injOn _ hmaps hinj

theorem c_pairs (N : ℕ) :
    (G (T6 + T7 + T11 + 20) (min (min (2 + occ N 3) (3 + occ N 4)) (2 + occ N 5))).choose 2 ≤
      occ (N + 1) 3 + occ (N + 1) 4 + occ (N + 1) 5 + occ (N + 1) 8 := by
  classical
  set L := min (min (2 + occ N 3) (3 + occ N 4)) (2 + occ N 5)
  set S := (Finset.range (L + 1)).filter (fun p => p.Prime ∧ T6 + T7 + T11 + 20 < p) with hS
  have hprime : ∀ p ∈ S, p.Prime ∧ T6 + T7 + T11 + 20 < p := fun p hp => by
    have hp' : p < L + 1 ∧ p.Prime ∧ T6 + T7 + T11 + 20 < p := by simpa [S] using hp
    exact hp'.2
  have hthree : ∀ p ∈ S, 3 ≤ occ (N + 1) p := by
    intro p hp
    have hp' : p < L + 1 ∧ p.Prime ∧ T6 + T7 + T11 + 20 < p := by simpa [S] using hp
    obtain ⟨a, haN, ha, hap⟩ := emits_by form3 (show 2 + 1 ≤ p by omega) (show p ≤ 2 + occ N 3 by omega)
    obtain ⟨b, hbN, hb, hbp⟩ := emits_by form4 (show 3 + 1 ≤ p by omega) (show p ≤ 3 + occ N 4 by omega)
    obtain ⟨c, hcN, hc, hcp⟩ := emits_by form5 (show 2 + 1 ≤ p by omega) (show p ≤ 2 + occ N 5 by omega)
    have d : ∀ {i j : ℕ}, F i ≠ F j → i + 1 ≠ j + 1 := fun h e => h (by rw [show _ = _ from Nat.succ_injective e])
    exact three_le_occ (d (by rw [ha, hb]; norm_num)) (d (by rw [ha, hc]; norm_num))
      (d (by rw [hb, hc]; norm_num)) (by omega) (by omega) (by omega) hap hbp hcp
  have hex : ∀ s ∈ S.powersetCard 2, ∃ t, F t = ∏ p ∈ s, p ∧ (∀ j < t, F j ≠ ∏ p ∈ s, p) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hp := hprime p (hs.1 (by simp))
    have hq := hprime q (hs.1 (by simp))
    rw [Finset.prod_pair hpq]
    exact first_occ (by have := hp.1.two_le; have := hq.1.two_le; nlinarith)
  choose! τ hτ using hex
  have hmaps : ∀ s ∈ S.powersetCard 2, τ s + 1 ∈
      (Finset.range (N + 1 + 1)).filter (fun j => F j = 3 ∨ F j = 4 ∨ F j = 5 ∨ F j = 8) := by
    intro s hs
    obtain ⟨ht, hfirst⟩ := hτ s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hp := hprime p (hs.1 (by simp))
    have hq := hprime q (hs.1 (by simp))
    rw [Finset.prod_pair hpq] at ht hfirst
    obtain ⟨hlt, hval⟩ := pq_first6 hT6 hT7 hT11 hp.1 hq.1 hp.2 hq.2 hpq
      (hthree p (hs.1 (by simp))) (hthree q (hs.1 (by simp))) ht hfirst
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hval⟩
  have hinj : Set.InjOn (fun s => τ s + 1) (S.powersetCard 2 : Set (Finset ℕ)) := by
    intro s hs t ht hst
    simp only at hst
    have e : τ s = τ t := by omega
    have h1 := (hτ s hs).1
    have h2 := (hτ t ht).1
    rw [e, h2] at h1
    have hsp : ∀ p ∈ s, p.Prime := fun p hp =>
      (hprime p ((Finset.mem_powersetCard.mp hs).1 hp)).1
    have htp : ∀ p ∈ t, p.Prime := fun p hp =>
      (hprime p ((Finset.mem_powersetCard.mp ht).1 hp)).1
    rw [← Nat.primeFactors_prod hsp, ← Nat.primeFactors_prod htp, h1]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_powersetCard] at hcard
  set R := Finset.range (N + 1 + 1) with hR
  have hsplit : R.filter (fun j => F j = 3 ∨ F j = 4 ∨ F j = 5 ∨ F j = 8) ⊆
      ((R.filter (fun j => F j = 3) ∪ R.filter (fun j => F j = 4)) ∪ R.filter (fun j => F j = 5)) ∪
        R.filter (fun j => F j = 8) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
    rcases hj with ⟨h1, h | h | h | h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h⟩))
    · exact Or.inl (Or.inr ⟨h1, h⟩)
    · exact Or.inr ⟨h1, h⟩
  have := Finset.card_le_card hsplit
  have := Finset.card_union_le ((R.filter (fun j => F j = 3) ∪ R.filter (fun j => F j = 4)) ∪
    R.filter (fun j => F j = 5)) (R.filter (fun j => F j = 8))
  have := Finset.card_union_le (R.filter (fun j => F j = 3) ∪ R.filter (fun j => F j = 4))
    (R.filter (fun j => F j = 5))
  have := Finset.card_union_le (R.filter (fun j => F j = 3)) (R.filter (fun j => F j = 4))
  unfold occ
  rw [← hR]
  change S.card.choose 2 ≤ _
  omega

theorem c_eight {N : ℕ} (hN : 3 ≤ N) : G (T6 + T7 + T11 + 20) (occ N 8) ≤ occ N 4 := by
  classical
  set S := (Finset.range (occ N 8 + 1)).filter (fun p => p.Prime ∧ T6 + T7 + T11 + 20 < p)
  have hex : ∀ y ∈ S, ∃ t, 3 < t ∧ t ≤ N ∧ F t ∣ 8 ∧ D t 8 = y := by
    intro y hy
    have hy' : y < occ N 8 + 1 ∧ y.Prime ∧ T6 + T7 + T11 + 20 < y := by simpa [S] using hy
    have := occ_le_D N 8
    exact D_hit hN (by rw [D_three_eight]; omega) (by omega)
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y ∈ (Finset.range (N + 1)).filter (fun j => F j = 4) := by
    intro y hy
    have hy' : y < occ N 8 + 1 ∧ y.Prime ∧ T6 + T7 + T11 + 20 < y := by simpa [S] using hy
    obtain ⟨h3, hN', hdv, hD⟩ := hτ y hy
    have hF3 := three_le_F (show 3 ≤ τ y by omega)
    have hmem : F (τ y) ∈ (8 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdv, by norm_num⟩
    rw [show (8 : ℕ).divisors = {1, 2, 4, 8} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rcases hmem with h | h | h | h
    · omega
    · omega
    · exact h
    · exfalso
      have hs : F (τ y + 1) = y := by rw [F_succ, h, hD]
      exact no_fourth_source hT6 hy'.2.1 (by omega) (by rw [h]; norm_num) (by rw [h]; norm_num)
        (by rw [h]; norm_num) hs
  have hinj : Set.InjOn τ (S : Set ℕ) := by
    intro y hy z hz hyz
    rw [← (hτ y hy).2.2.2, ← (hτ z hz).2.2.2, hyz]
  exact Finset.card_le_card_of_injOn _ hmaps hinj

end C6

end FactorCounting.Parent
