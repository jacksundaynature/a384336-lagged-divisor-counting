import Landing.PFour

/-!
# A124056 under "6 occurs finitely often" (ANS-011 §2–§5, structural part)

Throughout, `hT6 : ∀ n, F n = 6 → n ≤ T6`.
* `occ_le_three`: large primes occur at most three times (the fourth visit outputs 6).
* `three_sources`: 3, 4 and 5 each output every large integer.
* `no_fourth_source`: a large prime is output only after 3, 4 or 5.
* `prime_bound`: a prime `q ∉ {3, 5}` occurs finitely often (it would be a fourth source).
* `two_p_five` (Lemma 2 of ANS-011): an occurrence of `2p` at which `p` has already occurred is preceded by an
  occurrence of 5 whose predecessor is `p` or `2p`.
* `pq_first6` (Lemma 3 of ANS-011): for two large primes complete by `M`, the first `pq` is before `M` and outputs
  3, 4, 5 or 8.
-/

namespace FactorCounting.Parent

open FactorCounting

theorem five_rec : ∀ N, ∃ n > N, F n = 5 := fun N => by
  obtain ⟨n, hn, hNn⟩ := five_infinite.exists_gt N
  exact ⟨n, hNn, hn⟩

theorem four_rec' : ∀ N, ∃ n > N, F n = 4 := fun N => by
  obtain ⟨n, hn, hNn⟩ := four_infinite.exists_gt N
  exact ⟨n, hNn, hn⟩

theorem form5 : ∀ n, F n = 5 → F (n + 1) = 2 + occ n 5 := fun n h =>
  prime_succ (by norm_num) h (by have := index_ge_three (n := n) (by omega); omega)

theorem four_le_occ {i j k l M y : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (hi : i ≤ M) (hj : j ≤ M) (hk : k ≤ M) (hl : l ≤ M)
    (hFi : F i = y) (hFj : F j = y) (hFk : F k = y) (hFl : F l = y) : 4 ≤ occ M y := by
  unfold occ
  have hsub : ({i, j, k, l} : Finset ℕ) ⊆ (Finset.range (M + 1)).filter (fun t => F t = y) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by assumption⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
    Finset.card_insert_of_notMem (by simp [hjk, hjl]), Finset.card_pair hkl] at this
  exact this

theorem three_sources {y : ℕ} (hy : 4 ≤ y) :
    ∃ a b c, F a = 3 ∧ F (a + 1) = y ∧ F b = 4 ∧ F (b + 1) = y ∧ F c = 5 ∧ F (c + 1) = y := by
  obtain ⟨a, ha, ha'⟩ := emits three_rec form3 (show 2 + 1 ≤ y by omega)
  obtain ⟨b, hb, hb'⟩ := emits four_rec' form4 (show 3 + 1 ≤ y by omega)
  obtain ⟨c, hc, hc'⟩ := emits five_rec form5 (show 2 + 1 ≤ y by omega)
  exact ⟨a, b, c, ha, ha', hb, hb', hc, hc'⟩

section Six

variable {T6 : ℕ} (hT6 : ∀ n, F n = 6 → n ≤ T6)
include hT6

theorem occ_le_three {p : ℕ} (hp : p.Prime) (hpl : T6 + 1 < p) (n : ℕ) : occ n p ≤ 3 := by
  by_contra h
  push Not at h
  obtain ⟨m, -, hm, hocc⟩ := rank_le (v := p) (r := 4) (N := n) (by omega) (by omega)
  have hs := prime_succ hp hm (by have := hp.two_le; have := F_le m; omega)
  rw [hocc] at hs
  have := hT6 (m + 1) (by omega)
  have := F_le m
  omega

/-- A large prime is output only after 3, 4 or 5. -/
theorem no_fourth_source {y : ℕ} (hy : y.Prime) (hyl : T6 + 10 < y) {n : ℕ}
    (hn3 : F n ≠ 3) (hn4 : F n ≠ 4) (hn5 : F n ≠ 5) : F (n + 1) ≠ y := by
  intro hny
  obtain ⟨a, b, c, ha, ha', hb, hb', hc, hc'⟩ := three_sources (show 4 ≤ y by omega)
  have d : ∀ {i j : ℕ}, F i ≠ F j → i + 1 ≠ j + 1 := fun h e => h (by rw [show _ = _ from Nat.succ_injective e])
  have := four_le_occ (d (by rw [ha, hb]; norm_num)) (d (by rw [ha, hc]; norm_num))
    (d (by rw [ha]; exact Ne.symm hn3)) (d (by rw [hb, hc]; norm_num)) (d (by rw [hb]; exact Ne.symm hn4))
    (d (by rw [hc]; exact Ne.symm hn5)) (M := a + b + c + n + 4) (by omega) (by omega) (by omega) (by omega)
    ha' hb' hc' hny
  have := occ_le_three hT6 hy (by omega) (a + b + c + n + 4)
  omega

theorem prime_bound {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (hq5 : q ≠ 5) :
    ∃ T, ∀ n, F n = q → n ≤ T := by
  by_contra hno
  push Not at hno
  have hrec : ∀ N, ∃ n > N, F n = q := fun N => by
    obtain ⟨n, hn, hNn⟩ := hno N
    exact ⟨n, hNn, hn⟩
  obtain ⟨y, hyb, hy⟩ := Nat.exists_infinite_primes (T6 + 11)
  obtain ⟨n, hn, hny⟩ := emits hrec (fun n h => prime_succ hq h
    (by have := hq.two_le; have := F_le n; omega)) (show 2 + 1 ≤ y by omega)
  have hq4 : q ≠ 4 := by rintro rfl; norm_num at hq
  exact no_fourth_source hT6 hy (by omega) (by rw [hn]; exact hq3) (by rw [hn]; exact hq4)
    (by rw [hn]; exact hq5) hny

section Bounds

variable {T7 T11 : ℕ} (hT7 : ∀ n, F n = 7 → n ≤ T7) (hT11 : ∀ n, F n = 11 → n ≤ T11)
include hT7 hT11

/-- Lemma 2 of ANS-011. -/
theorem two_p_five {p : ℕ} (hp : p.Prime) (hpl : T6 + T7 + T11 + 20 < p) {t : ℕ} (ht : F t = 2 * p)
    (hpt : 1 ≤ occ t p) : ∃ u ≤ t, (F u = p ∨ F u = 2 * p) ∧ F (u + 1) = 5 := by
  have hp3 : 3 ≤ p := by omega
  have hc3 := occ_le_three hT6 hp (by omega) t
  rcases (show occ t p = 3 ∨ occ t p ≤ 2 by omega) with h3 | h12
  · -- the third visit of p outputs 5
    obtain ⟨m, hmt, hm, hocc⟩ := rank_le (v := p) (r := 3) (N := t) (by omega) (by omega)
    have hs := prime_succ hp hm (by have := hp.two_le; have := F_le m; omega)
    rw [hocc] at hs
    exact ⟨m, hmt, Or.inl hm, by omega⟩
  · obtain ⟨t1, ht1, hfirst⟩ := first_occ (m := 2 * p) (by omega)
    have ht1t : t1 ≤ t := by
      by_contra h; push Not at h; exact hfirst t h ht
    have htl : 2 * p ≤ t1 + 1 := ht1 ▸ F_le t1
    have hs1 := two_p_succ hp hp3 ht1
    rw [occ_first ht1 hfirst] at hs1
    have hc1 := occ_mono' p ht1t
    rcases (show occ t1 p = 0 ∨ occ t1 p = 1 ∨ occ t1 p = 2 by omega) with h0 | h1 | h2
    · -- second occurrence of 2p, no later than t
      have ht1ne : t1 ≠ t := by
        intro e; subst e; omega
      have htwo := two_le_occ ht1ne (M := t) ht1t le_rfl ht1 ht
      obtain ⟨t2, ht2t, ht2, hocc2⟩ := rank_le (v := 2 * p) (r := 2) (N := t) (by omega) htwo
      have ht12 : t1 < t2 := by
        by_contra hle; push Not at hle
        have := occ_mono' (2 * p) hle
        rw [occ_first ht1 hfirst] at this; omega
      have hs2 := two_p_succ hp hp3 ht2
      rw [hocc2] at hs2
      have hc2 := occ_mono' p ht2t
      have h6 : F (t2 + 1) ≠ 6 := fun h => by have := hT6 (t2 + 1) h; omega
      have h7 : F (t2 + 1) ≠ 7 := fun h => by have := hT7 (t2 + 1) h; omega
      exact ⟨t2, ht2t, Or.inr ht2, by omega⟩
    · exact ⟨t1, ht1t, Or.inr ht1, by omega⟩
    · exfalso
      have := hT6 (t1 + 1) (by omega)
      omega

/-- Lemma 3 of ANS-011. -/
theorem pq_first6 {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (hpl : T6 + T7 + T11 + 20 < p)
    (hql : T6 + T7 + T11 + 20 < q) (hpq : p ≠ q) (hpM : 3 ≤ occ M p) (hqM : 3 ≤ occ M q) {t : ℕ}
    (ht : F t = p * q) (hfirst : ∀ j < t, F j ≠ p * q) :
    t < M ∧ (F (t + 1) = 3 ∨ F (t + 1) = 4 ∨ F (t + 1) = 5 ∨ F (t + 1) = 8) := by
  have hq2 := hq.two_le
  have hp2 := hp.two_le
  have htl : p * q ≤ t + 1 := ht ▸ F_le t
  have hpql : 2 * p ≤ p * q := by nlinarith
  -- the third occurrence of pq
  obtain ⟨a, b, c, ha, ha', hb, hb', hc, hc'⟩ := three_sources (y := p * q) (by nlinarith)
  have d : ∀ {i j : ℕ}, F i ≠ F j → i + 1 ≠ j + 1 := fun h e => h (by rw [show _ = _ from Nat.succ_injective e])
  have h3 := three_le_occ (d (by rw [ha, hb]; norm_num)) (d (by rw [ha, hc]; norm_num))
    (d (by rw [hb, hc]; norm_num)) (M := a + b + c + 3) (by omega) (by omega) (by omega) ha' hb' hc'
  obtain ⟨t3, -, ht3, hocc3⟩ := rank_le (v := p * q) (r := 3) (N := a + b + c + 3) (by omega) h3
  have htt3 : t ≤ t3 := by
    by_contra h; push Not at h; exact hfirst t3 h ht3
  have hs3 := pq_succ hp hq hpq ht3 (by omega)
  rw [hocc3] at hs3
  have hp3 := occ_le_three hT6 hp (by omega) t3
  have hq3 := occ_le_three hT6 hq (by omega) t3
  have h11 : F (t3 + 1) ≠ 11 := fun h => by have := hT11 (t3 + 1) h; omega
  have hs := pq_succ hp hq hpq ht (by omega)
  rw [occ_first ht hfirst] at hs
  have hmp := occ_mono' p htt3
  have hmq := occ_mono' q htt3
  have h6 : F (t + 1) ≠ 6 := fun h => by have := hT6 (t + 1) h; omega
  have h7 : F (t + 1) ≠ 7 := fun h => by have := hT7 (t + 1) h; omega
  refine ⟨?_, by omega⟩
  by_contra hle
  push Not at hle
  have := occ_mono' p hle
  have := occ_mono' q hle
  omega

end Bounds

end Six

end FactorCounting.Parent
