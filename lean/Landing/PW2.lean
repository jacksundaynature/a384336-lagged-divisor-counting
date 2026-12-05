import Landing.PBasic

/-!
# A124056: consequences of "5 occurs only finitely often" (ANS-008 §6.1–§6.4, structural part)

Throughout, `hT5 : ∀ n, F n = 5 → n ≤ T5`.
* `occ_le_two`: primes `p > T5 + 1` occur at most twice (their third visit would output 5).
* `four_rec`: 4 recurs.
* `seven_bound`: 7 occurs only finitely often.
* `first_two_p`: for large primes `p`, the first occurrence of `2p` comes before every occurrence of `p`, and
  outputs 4.
* `six_no_prime`: 6 never outputs a large prime.
* `pq_first`: for distinct large primes `p, q` that have both occurred twice by time `M`, the first occurrence `t`
  of `pq` satisfies `t < M` and `F (t+1) ∈ {3, 4, 6}`.
-/

namespace FactorCounting.Parent

open FactorCounting

theorem three_rec : ∀ N, ∃ n > N, F n = 3 := threeRecurs_of_main main_L

theorem form3 : ∀ n, F n = 3 → F (n + 1) = 2 + occ n 3 := fun n h =>
  prime_succ Nat.prime_three h (by have := index_ge_three (n := n) (by omega); omega)

theorem form4 : ∀ n, F n = 4 → F (n + 1) = 3 + occ n 4 := fun _ h => four_succ h

theorem occurs (m : ℕ) (hm : 1 ≤ m) : ∃ n, F n = m := main_L m hm

theorem first_occ {m : ℕ} (hm : 1 ≤ m) : ∃ t, F t = m ∧ ∀ j < t, F j ≠ m := by
  classical
  have hex := occurs m hm
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

section Five

variable {T5 : ℕ} (hT5 : ∀ n, F n = 5 → n ≤ T5)
include hT5

theorem occ_le_two {p : ℕ} (hp : p.Prime) (hpl : T5 + 1 < p) (n : ℕ) : occ n p ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨m, -, hm, hocc⟩ := rank_le (v := p) (r := 3) (N := n) (by omega) (by omega)
  have hs := prime_succ hp hm (by have := hp.two_le; have := F_le m; omega)
  rw [hocc] at hs
  have := hT5 (m + 1) (by omega)
  have := F_le m
  omega

theorem four_rec : ∀ N, ∃ n > N, F n = 4 := by
  classical
  by_cases hA : {p : ℕ | p.Prime ∧ ∃ n, 2 ≤ occ n p}.Infinite
  · intro N
    obtain ⟨p, ⟨hp, n, hn⟩, hpN⟩ := hA.exists_gt (N + 1)
    obtain ⟨m, -, hm, hocc⟩ := rank_le (v := p) (r := 2) (N := n) (by omega) hn
    have hs := prime_succ hp hm (by have := hp.two_le; have := F_le m; omega)
    rw [hocc] at hs
    have := F_le m
    exact ⟨m + 1, by omega, by omega⟩
  · rw [Set.not_infinite] at hA
    obtain ⟨Bq, hBq⟩ := hA.bddAbove
    have hone : ∀ q, q.Prime → Bq < q → ∀ n, occ n q ≤ 1 := by
      intro q hq hqB n
      by_contra h
      push Not at h
      have := hBq ⟨hq, n, h⟩
      omega
    obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (Bq + T5 + 3)
    obtain ⟨s, hs⟩ := occurs p (by have := hp.two_le; omega)
    intro N
    obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (N + s + p + Bq + T5 + 3)
    have hpq : p ≠ q := by omega
    obtain ⟨t, ht, hfirst⟩ := first_occ (m := p * q) (by have := hp.two_le; have := hq.two_le; nlinarith)
    have htl : p * q ≤ t + 1 := ht ▸ F_le t
    have hqle : q ≤ p * q := Nat.le_mul_of_pos_left q (by have := hp.two_le; omega)
    have hsucc := pq_succ hp hq hpq ht (by omega)
    rw [occ_first ht hfirst] at hsucc
    have hp1 : occ t p = 1 := by
      have h1 := hone p hp (by omega) t
      have h2 : 1 ≤ occ t p := by
        unfold occ
        exact Finset.card_pos.mpr ⟨s, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hs⟩⟩
      omega
    have hq1 := hone q hq (by omega) t
    have h5 : F (t + 1) ≠ 5 := fun h => by have := hT5 (t + 1) h; omega
    exact ⟨t + 1, by omega, by omega⟩

theorem form4' : ∀ n, F n = 4 → F (n + 1) = 3 + occ n 4 := form4

/-- Every integer `≥ 3` is output by 3, and every integer `≥ 4` by 4; so large primes occur twice. -/
theorem two_sources {y : ℕ} (hy : 4 ≤ y) :
    ∃ a b, F a = 3 ∧ F (a + 1) = y ∧ F b = 4 ∧ F (b + 1) = y := by
  obtain ⟨a, ha, ha'⟩ := emits three_rec form3 (show 2 + 1 ≤ y by omega)
  obtain ⟨b, hb, hb'⟩ := emits (four_rec hT5) form4 (show 3 + 1 ≤ y by omega)
  exact ⟨a, b, ha, ha', hb, hb'⟩

theorem seven_bound : ∃ T7, ∀ n, F n = 7 → n ≤ T7 := by
  by_contra hno
  push Not at hno
  have h7 : ∀ N, ∃ n > N, F n = 7 := fun N => by
    obtain ⟨n, hn, hNn⟩ := hno N
    exact ⟨n, hNn, hn⟩
  obtain ⟨y, hyb, hy⟩ := Nat.exists_infinite_primes (T5 + 9)
  obtain ⟨a, b, ha, ha', hb, hb'⟩ := two_sources hT5 (show 4 ≤ y by omega)
  obtain ⟨c, hc, hc'⟩ := emits h7 (fun n h => prime_succ (by norm_num) h
    (by have := index_ge_three (n := n) (by omega); omega)) (show 2 + 1 ≤ y by omega)
  have hab : a + 1 ≠ b + 1 := by intro e; have : a = b := by omega
                                 subst this; omega
  have hac : a + 1 ≠ c + 1 := by intro e; have : a = c := by omega
                                 subst this; omega
  have hbc : b + 1 ≠ c + 1 := by intro e; have : b = c := by omega
                                 subst this; omega
  have h3 := three_le_occ hab hac hbc (M := a + b + c + 3) (by omega) (by omega) (by omega) ha' hb' hc'
  have := occ_le_two hT5 hy (by omega) (a + b + c + 3)
  omega

section Seven

variable {T7 : ℕ} (hT7 : ∀ n, F n = 7 → n ≤ T7)
include hT7

/-- The first occurrence of `2p` precedes every occurrence of `p`, and outputs 4. -/
theorem first_two_p {p : ℕ} (hp : p.Prime) (hpl : T5 + T7 + 10 < p) {t : ℕ} (ht : F t = 2 * p)
    (hfirst : ∀ j < t, F j ≠ 2 * p) : occ t p = 0 ∧ F (t + 1) = 4 := by
  have hp3 : 3 ≤ p := by omega
  have htl : 2 * p ≤ t + 1 := ht ▸ F_le t
  have hsucc := two_p_succ hp hp3 ht
  rw [occ_first ht hfirst] at hsucc
  have hc2 := occ_le_two hT5 hp (by omega) t
  -- 2p occurs at least twice
  obtain ⟨a, b, ha, ha', hb, hb'⟩ := two_sources hT5 (show 4 ≤ 2 * p by omega)
  have hab : a + 1 ≠ b + 1 := by intro e; have : a = b := by omega
                                 subst this; omega
  have htwo := two_le_occ hab (M := a + b + 2) (by omega) (by omega) ha' hb'
  obtain ⟨t2, -, ht2, hocc2⟩ := rank_le (v := 2 * p) (r := 2) (N := a + b + 2) (by omega) htwo
  have htt2 : t < t2 := by
    by_contra hle
    push Not at hle
    have := occ_mono' (2 * p) hle
    rw [occ_first ht hfirst] at this
    omega
  rcases (show occ t p = 0 ∨ occ t p = 1 ∨ occ t p = 2 by omega) with h0 | h1 | h2
  · exact ⟨h0, by omega⟩
  · exfalso
    have := hT5 (t + 1) (by omega)
    omega
  · exfalso
    have hs2 := two_p_succ hp hp3 ht2
    have hp2 : occ t2 p = 2 := by
      have := occ_mono' p htt2.le
      have := occ_le_two hT5 hp (by omega) t2
      omega
    rw [hp2, hocc2] at hs2
    have := hT7 (t2 + 1) (by omega)
    omega

/-- 6 never outputs a large prime. -/
theorem six_no_prime {y : ℕ} (hy : y.Prime) (hyl : T5 + T7 + 10 < y) {n : ℕ} (hn : F n = 6) :
    F (n + 1) ≠ y := by
  intro hny
  obtain ⟨a, b, ha, ha', hb, hb'⟩ := two_sources hT5 (show 4 ≤ y by omega)
  have hab : a + 1 ≠ b + 1 := by intro e; have : a = b := by omega
                                 subst this; omega
  have han : a + 1 ≠ n + 1 := by intro e; have : a = n := by omega
                                 subst this; omega
  have hbn : b + 1 ≠ n + 1 := by intro e; have : b = n := by omega
                                 subst this; omega
  have h3 := three_le_occ hab han hbn (M := a + b + n + 3) (by omega) (by omega) (by omega) ha' hb' hny
  have := occ_le_two hT5 hy (by omega) (a + b + n + 3)
  omega

/-- First occurrences of products of two completed large primes. -/
theorem pq_first {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (hpl : T5 + T7 + 10 < p)
    (hql : T5 + T7 + 10 < q) (hpq : p ≠ q) (hpM : 2 ≤ occ M p) (hqM : 2 ≤ occ M q) {t : ℕ}
    (ht : F t = p * q) (hfirst : ∀ j < t, F j ≠ p * q) :
    t < M ∧ (F (t + 1) = 3 ∨ F (t + 1) = 4 ∨ F (t + 1) = 6) := by
  have hq2 := hq.two_le
  have htl : p * q ≤ t + 1 := ht ▸ F_le t
  have hpql : 2 * p ≤ p * q := by nlinarith
  have hsucc := pq_succ hp hq hpq ht (by omega)
  rw [occ_first ht hfirst] at hsucc
  have ha := occ_le_two hT5 hp (by omega) t
  have hb := occ_le_two hT5 hq (by omega) t
  have h5 : F (t + 1) ≠ 5 := fun h => by have := hT5 (t + 1) h; omega
  have h7 : F (t + 1) ≠ 7 := fun h => by have := hT7 (t + 1) h; omega
  refine ⟨?_, by omega⟩
  by_contra hle
  push Not at hle
  have := occ_mono' p hle
  have := occ_mono' q hle
  omega

end Seven

end Five

end FactorCounting.Parent
