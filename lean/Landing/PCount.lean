import Landing.PW2

/-!
# A124056 under "5 occurs finitely often": the four counting inequalities (ANS-008 (25), (26), (27), (29))

`G P x = #{p ≤ x : p prime, P < p}`. With `P = T5 + T7 + 10`, `U = occ N 3`, `V = occ N 4`, `W = occ N 6`:
* `count_A`: `G P (U + 2) ≤ occ (N+1) 4` (the first occurrences of `2p`).
* `count_B`: `G P (V + 3) ≤ occ (N+2) 3` (the first occurrences of primes).
* `count_C`: `G P W ≤ U` (6 skips every large prime; unit steps of `D · 6`).
* `count_D`: `(G P (min (U+2) (V+3))).choose 2 ≤ occ (N+1) 3 + occ (N+1) 4 + occ (N+1) 6`
  (the first occurrences of products `pq`).
-/

namespace FactorCounting.Parent

open FactorCounting

/-- Large primes up to `x`. -/
def G (P x : ℕ) : ℕ := ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ P < p)).card

theorem G_mono (P : ℕ) {x y : ℕ} (h : x ≤ y) : G P x ≤ G P y := by
  unfold G
  apply Finset.card_le_card
  intro p
  simp only [Finset.mem_filter, Finset.mem_range]
  rintro ⟨h1, h2⟩
  exact ⟨by omega, h2⟩

theorem D_three_six : D 3 6 = 4 := by decide

theorem occ_le_D (N v : ℕ) : occ N v ≤ D N v := by
  unfold occ D
  apply Finset.card_le_card
  intro j
  simp only [Finset.mem_filter]
  rintro ⟨h1, h2⟩
  exact ⟨h1, h2 ▸ dvd_rfl⟩

section Count

variable {T5 T7 : ℕ} (hT5 : ∀ n, F n = 5 → n ≤ T5) (hT7 : ∀ n, F n = 7 → n ≤ T7)
include hT5 hT7

theorem count_A (N : ℕ) : G (T5 + T7 + 10) (occ N 3 + 2) ≤ occ (N + 1) 4 := by
  classical
  set S := (Finset.range (occ N 3 + 2 + 1)).filter (fun p => p.Prime ∧ T5 + T7 + 10 < p)
  have hex : ∀ y ∈ S, ∃ t, F t = 2 * y ∧ (∀ j < t, F j ≠ 2 * y) := by
    intro y hy
    obtain ⟨-, hyp, -⟩ := by simpa [S] using hy
    exact first_occ (by have := hyp.two_le; omega)
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y + 1 ∈ (Finset.range (N + 1 + 1)).filter (fun j => F j = 4) := by
    intro y hy
    have hy' : y < occ N 3 + 2 + 1 ∧ y.Prime ∧ T5 + T7 + 10 < y := by simpa [S] using hy
    obtain ⟨ht, hfirst⟩ := hτ y hy
    obtain ⟨h0, h4⟩ := first_two_p hT5 hT7 hy'.2.1 hy'.2.2 ht hfirst
    obtain ⟨n, hnN, hn3, hny⟩ := emits_by form3 (show 2 + 1 ≤ y by omega) (show y ≤ 2 + occ N 3 by omega)
    have hlt : τ y < n + 1 := by
      by_contra hle
      push Not at hle
      have : 1 ≤ occ (τ y) y := by
        unfold occ
        exact Finset.card_pos.mpr ⟨n + 1, by
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hny⟩⟩
      omega
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h4⟩
  have hinj : Set.InjOn (fun y => τ y + 1) (S : Set ℕ) := by
    intro y hy z hz hyz
    simp only at hyz
    have e : τ y = τ z := by omega
    have h1 := (hτ y hy).1
    have h2 := (hτ z hz).1
    rw [e, h2] at h1
    omega
  exact Finset.card_le_card_of_injOn _ hmaps hinj

theorem count_B (N : ℕ) : G (T5 + T7 + 10) (occ N 4 + 3) ≤ occ (N + 2) 3 := by
  classical
  set S := (Finset.range (occ N 4 + 3 + 1)).filter (fun p => p.Prime ∧ T5 + T7 + 10 < p)
  have hex : ∀ y ∈ S, ∃ t, F t = y ∧ (∀ j < t, F j ≠ y) := by
    intro y hy
    obtain ⟨-, hyp, -⟩ := by simpa [S] using hy
    exact first_occ (by have := hyp.two_le; omega)
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y + 1 ∈ (Finset.range (N + 2 + 1)).filter (fun j => F j = 3) := by
    intro y hy
    have hy' : y < occ N 4 + 3 + 1 ∧ y.Prime ∧ T5 + T7 + 10 < y := by simpa [S] using hy
    obtain ⟨ht, hfirst⟩ := hτ y hy
    obtain ⟨n, hnN, hn4, hny⟩ := emits_by form4 (show 3 + 1 ≤ y by omega)
      (show y ≤ 3 + occ N 4 by omega)
    have hle : τ y ≤ n + 1 := by
      by_contra hlt
      push Not at hlt
      exact hfirst (n + 1) hlt hny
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

theorem count_C {N : ℕ} (hN : 3 ≤ N) : G (T5 + T7 + 10) (occ N 6) ≤ occ N 3 := by
  classical
  set S := (Finset.range (occ N 6 + 1)).filter (fun p => p.Prime ∧ T5 + T7 + 10 < p)
  have hex : ∀ y ∈ S, ∃ t, 3 < t ∧ t ≤ N ∧ F t ∣ 6 ∧ D t 6 = y := by
    intro y hy
    have hy' : y < occ N 6 + 1 ∧ y.Prime ∧ T5 + T7 + 10 < y := by simpa [S] using hy
    have := occ_le_D N 6
    exact D_hit hN (by rw [D_three_six]; omega) (by omega)
  choose! τ hτ using hex
  have hmaps : ∀ y ∈ S, τ y ∈ (Finset.range (N + 1)).filter (fun j => F j = 3) := by
    intro y hy
    have hy' : y < occ N 6 + 1 ∧ y.Prime ∧ T5 + T7 + 10 < y := by simpa [S] using hy
    obtain ⟨h3, hN', hdv, hD⟩ := hτ y hy
    have hF3 := three_le_F (show 3 ≤ τ y by omega)
    have hmem : F (τ y) ∈ (6 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdv, by norm_num⟩
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rcases hmem with h | h | h | h
    · omega
    · omega
    · exact h
    · exfalso
      have hs : F (τ y + 1) = y := by rw [F_succ, h, hD]
      exact six_no_prime hT5 hT7 hy'.2.1 hy'.2.2 h hs
  have hinj : Set.InjOn τ (S : Set ℕ) := by
    intro y hy z hz hyz
    rw [← (hτ y hy).2.2.2, ← (hτ z hz).2.2.2, hyz]
  exact Finset.card_le_card_of_injOn _ hmaps hinj

theorem count_D (N : ℕ) :
    (G (T5 + T7 + 10) (min (occ N 3 + 2) (occ N 4 + 3))).choose 2 ≤
      occ (N + 1) 3 + occ (N + 1) 4 + occ (N + 1) 6 := by
  classical
  set L := min (occ N 3 + 2) (occ N 4 + 3)
  set S := (Finset.range (L + 1)).filter (fun p => p.Prime ∧ T5 + T7 + 10 < p) with hS
  -- every prime of S has occurred twice by time N + 1
  have htwice : ∀ p ∈ S, 2 ≤ occ (N + 1) p := by
    intro p hp
    have hp' : p < L + 1 ∧ p.Prime ∧ T5 + T7 + 10 < p := by simpa [S] using hp
    obtain ⟨a, haN, ha3, hap⟩ := emits_by form3 (show 2 + 1 ≤ p by omega)
      (show p ≤ 2 + occ N 3 by omega)
    obtain ⟨b, hbN, hb4, hbp⟩ := emits_by form4 (show 3 + 1 ≤ p by omega)
      (show p ≤ 3 + occ N 4 by omega)
    have hab : a + 1 ≠ b + 1 := by intro e; have : a = b := by omega
                                   subst this; omega
    exact two_le_occ hab (by omega) (by omega) hap hbp
  have hprime : ∀ p ∈ S, p.Prime ∧ T5 + T7 + 10 < p := fun p hp => by
    have hp' : p < L + 1 ∧ p.Prime ∧ T5 + T7 + 10 < p := by simpa [S] using hp
    exact hp'.2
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
      (Finset.range (N + 1 + 1)).filter (fun j => F j = 3 ∨ F j = 4 ∨ F j = 6) := by
    intro s hs
    obtain ⟨ht, hfirst⟩ := hτ s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hp := hprime p (hs.1 (by simp))
    have hq := hprime q (hs.1 (by simp))
    rw [Finset.prod_pair hpq] at ht hfirst
    obtain ⟨hlt, hval⟩ := pq_first hT5 hT7 hp.1 hq.1 hp.2 hq.2 hpq
      (htwice p (hs.1 (by simp))) (htwice q (hs.1 (by simp))) ht hfirst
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
  have hsplit : (Finset.range (N + 1 + 1)).filter (fun j => F j = 3 ∨ F j = 4 ∨ F j = 6) ⊆
      ((Finset.range (N + 1 + 1)).filter (fun j => F j = 3) ∪
        (Finset.range (N + 1 + 1)).filter (fun j => F j = 4)) ∪
        (Finset.range (N + 1 + 1)).filter (fun j => F j = 6) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
    rcases hj with ⟨h1, h | h | h⟩
    · exact Or.inl (Or.inl ⟨h1, h⟩)
    · exact Or.inl (Or.inr ⟨h1, h⟩)
    · exact Or.inr ⟨h1, h⟩
  have := Finset.card_le_card hsplit
  have := Finset.card_union_le (((Finset.range (N + 1 + 1)).filter (fun j => F j = 3) ∪
        (Finset.range (N + 1 + 1)).filter (fun j => F j = 4)))
        ((Finset.range (N + 1 + 1)).filter (fun j => F j = 6))
  have := Finset.card_union_le ((Finset.range (N + 1 + 1)).filter (fun j => F j = 3))
        ((Finset.range (N + 1 + 1)).filter (fun j => F j = 4))
  unfold occ
  change S.card.choose 2 ≤ _
  omega

end Count

end FactorCounting.Parent
