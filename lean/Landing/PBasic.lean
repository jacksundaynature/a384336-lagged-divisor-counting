import FactorCounting.FinalL

/-!
# A124056 (the parent sequence): successor formulas, ranked visits, emitters

For ANS-008 §6 (checked in reviews/ANS-009). `F`, `occ n d = #{j ≤ n : F j = d}` and `D` are from the
factor-counting library; `F_succ_sum : F (n+1) = ∑ d ∈ (F n).divisors, occ n d`.
-/

namespace FactorCounting.Parent

open FactorCounting

theorem index_ge_three {n : ℕ} (h : 3 ≤ F n) : 3 ≤ n := by
  by_contra hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp [F_zero] at h
  · simp [F_one] at h
  · simp [F_two] at h

theorem occ_mono' (v : ℕ) {a b : ℕ} (h : a ≤ b) : occ a v ≤ occ b v := by
  rw [occ_split v h]; omega

theorem occ_add_le (v N k : ℕ) : occ (N + k) v ≤ occ N v + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, occ_succ]
    split_ifs <;> omega

/-- The divisors of a product of two distinct primes. -/
theorem divisors_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).divisors = {1, p, q, p * q} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, -⟩
    obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := dvd_mul.mp hd
    rcases (Nat.dvd_prime hp).mp h₁ with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp h₂ with rfl | rfl <;> simp
  · have h0 : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨one_dvd _, h0⟩
    · exact ⟨Dvd.intro q rfl, h0⟩
    · exact ⟨Dvd.intro_left p rfl, h0⟩
    · exact ⟨dvd_rfl, h0⟩

/-- Successor at a product of two distinct primes. -/
theorem pq_succ {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : F n = p * q)
    (hn : 1 ≤ n) : F (n + 1) = 2 + occ n p + occ n q + occ n (p * q) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1q : (1 : ℕ) ≠ q := by omega
  have h1pq : (1 : ℕ) ≠ p * q := by nlinarith
  have hppq : p ≠ p * q := by
    intro e; have : p * 1 = p * q := by rw [mul_one]; exact e
    have := Nat.eq_of_mul_eq_mul_left (by omega) this; omega
  have hqpq : q ≠ p * q := by
    intro e; have : 1 * q = p * q := by rw [one_mul]; exact e
    have := Nat.eq_of_mul_eq_mul_right (by omega) this; omega
  rw [F_succ_sum, h, divisors_pq hp hq hpq, Finset.sum_insert (by simp [h1p, h1q, h1pq]),
    Finset.sum_insert (by simp [hpq, hppq]), Finset.sum_pair hqpq, occ_one hn]
  omega

/-- Successor at a prime: the `k`-th visit of a prime outputs `k + 2`. -/
theorem prime_succ {n p : ℕ} (hp : p.Prime) (h : F n = p) (hn : 1 ≤ n) :
    F (n + 1) = 2 + occ n p := by
  rw [F_succ_sum, h, hp.divisors, Finset.sum_pair (by have := hp.two_le; omega), occ_one hn]

theorem four_succ {n : ℕ} (h : F n = 4) : F (n + 1) = 3 + occ n 4 := by
  have hn := index_ge_three (n := n) (by omega)
  rw [F_succ_sum, h, show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), occ_one (by omega), occ_two (by omega)]
  omega

theorem two_p_succ {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (h : F n = 2 * p) :
    F (n + 1) = 3 + occ n p + occ n (2 * p) := by
  have hn := index_ge_three (n := n) (by omega)
  rw [pq_succ Nat.prime_two hp (by omega) h (by omega), occ_two (by omega)]

/-- The first occurrence of `v` has `occ = 1`. -/
theorem occ_first {t v : ℕ} (ht : F t = v) (hfirst : ∀ j < t, F j ≠ v) : occ t v = 1 := by
  unfold occ
  rw [show (Finset.range (t + 1)).filter (fun j => F j = v) = {t} by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hjv⟩
      by_contra hne
      exact hfirst j (by omega) hjv
    · rintro rfl; exact ⟨by omega, ht⟩]
  simp

/-- A ranked visit: if `r ≥ 1` occurrences of `v` happened by time `N`, the `r`-th one is at some `n ≤ N`. -/
theorem rank_le {v r N : ℕ} (hr : 1 ≤ r) (h : r ≤ occ N v) : ∃ n ≤ N, F n = v ∧ occ n v = r := by
  classical
  have hex : ∃ n, r ≤ occ n v := ⟨N, h⟩
  set n := Nat.find hex
  have hn : r ≤ occ n v := Nat.find_spec hex
  have hnN : n ≤ N := Nat.find_min' hex h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have h0' : occ 0 v ≤ 1 := by
      unfold occ; exact (Finset.card_filter_le _ _).trans (by simp)
    rw [h0] at hn hnN
    refine ⟨0, hnN, ?_, by omega⟩
    by_contra hne
    have : occ 0 v = 0 := by
      unfold occ; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj; simp at hj; subst hj; exact hne
    omega
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hprev : occ m v < r := by
      have := Nat.find_min hex (show m < n by omega)
      omega
    have hs := occ_succ m v
    rw [← hm] at hs
    refine ⟨n, hnN, ?_, ?_⟩
    · by_contra hne
      rw [hm, if_neg (by rw [← hm]; exact hne)] at hs
      rw [hm] at hn
      omega
    · split_ifs at hs <;> omega

/-- Recurrence makes the counts unbounded. -/
theorem occ_unbounded {v : ℕ} (hrec : ∀ N, ∃ n > N, F n = v) (k : ℕ) : ∃ N, k ≤ occ N v := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn, hnv⟩ := hrec N
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m + 1, ?_⟩
    rw [occ_succ, if_pos hnv]
    have := occ_mono' v (show N ≤ m by omega)
    omega

/-- Emission with a time bound: the visits of `v` up to `N` output `k + 1, …, k + occ N v`. -/
theorem emits_by {v k N x : ℕ} (hform : ∀ n, F n = v → F (n + 1) = k + occ n v)
    (hx : k + 1 ≤ x) (hxN : x ≤ k + occ N v) : ∃ n ≤ N, F n = v ∧ F (n + 1) = x := by
  obtain ⟨n, hnN, hnv, hocc⟩ := rank_le (v := v) (r := x - k) (N := N) (by omega) (by omega)
  exact ⟨n, hnN, hnv, by rw [hform n hnv, hocc]; omega⟩

theorem emits {v k x : ℕ} (hrec : ∀ N, ∃ n > N, F n = v)
    (hform : ∀ n, F n = v → F (n + 1) = k + occ n v) (hx : k + 1 ≤ x) :
    ∃ n, F n = v ∧ F (n + 1) = x := by
  obtain ⟨N, hN⟩ := occ_unbounded hrec x
  obtain ⟨n, -, h1, h2⟩ := emits_by hform hx (show x ≤ k + occ N v by omega)
  exact ⟨n, h1, h2⟩

/-- Positions with a given value give a lower bound on `occ`. -/
theorem two_le_occ {i j M y : ℕ} (hij : i ≠ j) (hi : i ≤ M) (hj : j ≤ M) (hFi : F i = y) (hFj : F j = y) :
    2 ≤ occ M y := by
  unfold occ
  have hsub : ({i, j} : Finset ℕ) ⊆ (Finset.range (M + 1)).filter (fun t => F t = y) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases ht with rfl | rfl <;> exact ⟨by omega, by assumption⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hij] at this
  exact this

theorem three_le_occ {i j k M y : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ≤ M)
    (hj : j ≤ M) (hk : k ≤ M) (hFi : F i = y) (hFj : F j = y) (hFk : F k = y) : 3 ≤ occ M y := by
  unfold occ
  have hsub : ({i, j, k} : Finset ℕ) ⊆ (Finset.range (M + 1)).filter (fun t => F t = y) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases ht with rfl | rfl | rfl <;> exact ⟨by omega, by assumption⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk] at this
  exact this

/-- Unit-step hitting for the counter `D · x`. -/
theorem D_hit {x a N y : ℕ} (haN : a ≤ N) (hy1 : D a x < y) (hy2 : y ≤ D N x) :
    ∃ t, a < t ∧ t ≤ N ∧ F t ∣ x ∧ D t x = y := by
  classical
  have ex : ∃ k, y ≤ D (a + k) x := ⟨N - a, by rw [show a + (N - a) = N by omega]; exact hy2⟩
  set k := Nat.find ex
  have hk : y ≤ D (a + k) x := Nat.find_spec ex
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk; omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev : D (a + k') x < y := by
    have := Nat.find_min ex (show k' < k by omega); omega
  have hkN : k ≤ N - a := Nat.find_min' ex (by rw [show a + (N - a) = N by omega]; exact hy2)
  have hstep := D_succ (a + k') x
  rw [show a + k' + 1 = a + k by omega] at hstep
  have hdv : F (a + k) ∣ x := by
    by_contra hnd; rw [if_neg hnd] at hstep; omega
  rw [if_pos hdv] at hstep
  exact ⟨a + k, by omega, by omega, hdv, by omega⟩

end FactorCounting.Parent
