import Landing.LSlowBase

/-!
# 7 or 12, and two related disjunctions, in A384336

For the official sequence `OMA.S_oeis_a384336.a` (0-based), without hypotheses:
* **`seven_or_twelve`**: 7 or 12 occurs infinitely often;
* **`seven_ten_eleven_or_thirteen`**: 7, 10, 11 or 13 occurs infinitely often;
* **`eight_or_twelve_or_five_visits`**: 8 occurs infinitely often, or 12 does, or infinitely many primes occur exactly
  five times;
* **`eight_or_twelve_or_prime_seven`**: 8 occurs infinitely often, or 12 does, or a prime is followed by 7 infinitely
  often.
-/

namespace FactorCounting.Slow

open Finset FactorCounting.Adjoin FactorCounting.Lag FactorCounting.Seven FactorCounting.Six

local notation3 "A" => OMA.S_oeis_a384336.a

theorem clocked_prime {v : ℕ} (hv : v.Prime) (hv3 : 3 ≤ v) : Clocked v :=
  clocked_of hv3 fun d hd h3 hne => by
    rcases (Nat.dvd_prime hv).mp hd with rfl | rfl
    · omega
    · exact absurd rfl hne

theorem min14 (h7 : {i : ℕ | A i = 7}.Finite) :
    ∀ d, d ∣ 14 → 3 ≤ d → d ≠ 14 → {i : ℕ | A i = d}.Finite := fun d hd h3 hne => by
  have hd : d ∈ (14 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  rw [show (14 : ℕ).divisors = {1, 2, 7, 14} by decide] at hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact h7
  · exact absurd rfl hne

/-- Two more emitters besides 3, 4, 5 are impossible if large primes have at most four visits. -/
theorem no_five (four : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 4) {e e' : ℕ} (he : Emits e) (he' : Emits e')
    (h1 : e' ∉ insert e ({3, 4, 5} : Finset ℕ)) (h2 : e ∉ ({3, 4, 5} : Finset ℕ)) : False := by
  have := card_le_of four (insert e' (insert e ({3, 4, 5} : Finset ℕ))) fun v hv => by
    rcases mem_insert.mp hv with rfl | hv
    · exact he'
    · rcases mem_insert.mp hv with rfl | hv
      exacts [he, em345 v hv]
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2] at this
  simp at this

/-- **7 or 12 occurs infinitely often in A384336.** -/
theorem seven_or_twelve : {i : ℕ | A i = 7}.Infinite ∨ {i : ℕ | A i = 12}.Infinite := by
  classical
  by_contra hno
  simp only [not_or, Set.not_infinite] at hno
  obtain ⟨h7, h12⟩ := hno
  have four := primes_le_four h7
  have e11 : {i : ℕ | A i = 11}.Infinite → Emits 11 := emits_prime (by norm_num) (by norm_num)
  have e13 : {i : ℕ | A i = 13}.Infinite → Emits 13 := emits_prime (by norm_num) (by norm_num)
  have e17 : {i : ℕ | A i = 17}.Infinite → Emits 17 := emits_prime (by norm_num) (by norm_num)
  have e14 : {i : ℕ | A i = 14}.Infinite → Emits 14 := fun h => emits_of (by norm_num) h (min14 h7)
  by_cases i11 : {i : ℕ | A i = 11}.Infinite
  · have f13 := Set.not_infinite.mp fun h => no_five four (e11 i11) (e13 h) (by decide) (by decide)
    have f14 := Set.not_infinite.mp fun h => no_five four (e11 i11) (e14 h) (by decide) (by decide)
    have f17 := Set.not_infinite.mp fun h => no_five four (e11 i11) (e17 h) (by decide) (by decide)
    obtain ⟨Q, hQ⟩ := setup_k (insert 11 {3, 4, 5}) {7, 12, 13, 14, 17} (by decide) (fun v hv => by
      rcases mem_insert.mp hv with rfl | hv
      exacts [e11 i11, em345 v hv]) le_rfl out_two (fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption) four
    rw [show (insert 11 {3, 4, 5} : Finset ℕ).card = 4 by decide] at hQ
    obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes Q
    obtain ⟨J, c, j₁, j₂, j₃, D, le, av, -⟩ := hQ q hq hqb 0
    exact hist11 D le fun j a b => by
      have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  rw [Set.not_infinite] at i11
  by_cases i13 : {i : ℕ | A i = 13}.Infinite
  · have f14 := Set.not_infinite.mp fun h => no_five four (e13 i13) (e14 h) (by decide) (by decide)
    exact no_slow_fourth (slow_of_hist (by norm_num) (e13 i13) (clocked_prime (by norm_num) (by norm_num)) four i11
      {7, 11, 12, 14} (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist13 D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this)
  rw [Set.not_infinite] at i13
  by_cases i14 : {i : ℕ | A i = 14}.Infinite
  · exact no_slow_fourth (slow_of_hist (by norm_num) (e14 i14) (clocked_of (by norm_num) (min14 h7)) four i11
      {7, 11, 12, 13} (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist14 D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this)
  rw [Set.not_infinite] at i14
  -- 11, 13, 14 finite: the source `p₀q`
  have hB : ∀ v ∈ ({7, 11, 12, 13, 14} : Finset ℕ), {i : ℕ | A i = v}.Finite := fun v hv => by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨P, hP⟩ := four
  obtain ⟨p₀, hpb, hp⟩ := Nat.exists_infinite_primes (P + 5)
  by_cases h4 : ∃ m, 4 ≤ C m p₀
  · exact no_three hp (by omega) (life (hP p₀ hp (by omega)) h4) (β := 6) rfl ⟨P, hP⟩ _ hB
      fun J c j₁ j₂ j₃ D le av => hist3_four D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  · push Not at h4
    exact no_three hp (by omega) (life (n := 3) (fun m => by have := h4 m; omega) (three_deliveries (by omega)))
      (β := 5) rfl ⟨P, hP⟩ _ hB fun J c j₁ j₂ j₃ D le av => hist3_three D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this

/-- **7, 10, 11 or 13 occurs infinitely often in A384336.** -/
theorem seven_ten_eleven_or_thirteen : {i : ℕ | A i = 7}.Infinite ∨ {i : ℕ | A i = 10}.Infinite ∨
    {i : ℕ | A i = 11}.Infinite ∨ {i : ℕ | A i = 13}.Infinite := by
  classical
  by_contra hno
  simp only [not_or, Set.not_infinite] at hno
  obtain ⟨h7, h10, h11, h13⟩ := hno
  have four := primes_le_four h7
  by_cases i14 : {i : ℕ | A i = 14}.Infinite
  · exact no_slow_fourth (slow_of_hist (by norm_num) (emits_of (by norm_num) i14 (min14 h7))
      (clocked_of (by norm_num) (min14 h7)) four h11 {7, 10, 11, 13} (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist14' D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this)
  rw [Set.not_infinite] at i14
  obtain ⟨P, hP⟩ := four
  by_cases h4 : ∃ p₀, p₀.Prime ∧ P + 5 ≤ p₀ ∧ ∃ m, 4 ≤ C m p₀
  · obtain ⟨p₀, hp, hpb, h4⟩ := h4
    exact no_three hp (by omega) (life (hP p₀ hp (by omega)) h4) (β := 6) rfl ⟨P, hP⟩ {7, 10, 11, 13, 14}
      (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist3_four' D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this
  · push Not at h4
    have three : ∀ p, p.Prime → P + 5 ≤ p → ∀ m, C m p ≤ 3 := fun p hp hpb m => by
      have := h4 p hp hpb m; omega
    obtain ⟨p₀, hpb, hp⟩ := Nat.exists_infinite_primes (P + 5)
    exact no_three hp (by omega) (life (three p₀ hp hpb) (three_deliveries (by omega))) (β := 5) rfl
      ⟨P + 5, three⟩ {7, 10, 11, 13} (fun v hv => by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption)
      fun J c j₁ j₂ j₃ D le av => hist3_three' D le fun j a b => by
        have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this

/-- If 8 is finite, large primes have at most five visits. -/
theorem primes_le_five (h8 : {i : ℕ | A i = 8}.Finite) : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 5 := by
  have hfin : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 5 < ((List.range n).map A).count p}.Finite := by
    by_contra hinf
    exact OMA.R_oeis_a384336_R1.ranked_successor 5 hinf h8
  obtain ⟨P, hP⟩ := hfin.bddAbove
  refine ⟨P + 3, fun p hp hpP n => ?_⟩
  by_contra hn
  push Not at hn
  have : p ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 5 < ((List.range n).map A).count p} :=
    ⟨hp, by omega, n + 1, by rw [← C_eq_cnt]; omega⟩
  have := hP this
  omega

/-- **8 or 12 occurs infinitely often in A384336, or infinitely many primes occur exactly five times.** -/
theorem eight_or_twelve_or_five_visits : {i : ℕ | A i = 8}.Infinite ∨ {i : ℕ | A i = 12}.Infinite ∨
    {p : ℕ | p.Prime ∧ {i : ℕ | A i = p}.encard = 5}.Infinite := by
  classical
  by_contra hno
  simp only [not_or, Set.not_infinite] at hno
  obtain ⟨h8, h12, h5⟩ := hno
  have i7 : {i : ℕ | A i = 7}.Infinite :=
    seven_or_twelve.resolve_right (Set.not_infinite.mpr h12)
  have e7 : Emits 7 := emits_prime (by norm_num) (by norm_num) i7
  have four : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 4 := by
    obtain ⟨P, hP⟩ := primes_le_five h8
    obtain ⟨P', hP'⟩ := h5.bddAbove
    refine ⟨P + P' + 1, fun p hp hpb n => ?_⟩
    by_contra hn
    have hle := hP p hp (by omega)
    have hn5 : C n p = 5 := by have := hle n; omega
    have hset : {i : ℕ | A i = p} = ((range (n + 1)).filter (fun j => A j = p) : Finset ℕ) := by
      ext i
      simp only [Set.mem_ofPred_eq, coe_filter, mem_range]
      refine ⟨fun hi => ⟨?_, hi⟩, fun hi => hi.2⟩
      by_contra hni
      have := C_lt (show n < i by omega) hi
      have := hle i
      omega
    have h : p ∈ {p : ℕ | p.Prime ∧ {i : ℕ | A i = p}.encard = 5} := by
      refine ⟨hp, ?_⟩
      rw [hset, Set.encard_coe_eq_coe_finsetCard]
      change ((C n p : ℕ) : ℕ∞) = 5
      rw [hn5]; rfl
    have := hP' h
    omega
  have f11 := Set.not_infinite.mp fun h =>
    no_five four e7 (emits_prime (v := 11) (by norm_num) (by norm_num) h) (by decide) (by decide)
  have f13 := Set.not_infinite.mp fun h =>
    no_five four e7 (emits_prime (v := 13) (by norm_num) (by norm_num) h) (by decide) (by decide)
  exact no_slow_fourth (slow_of_hist (by norm_num) e7 (clocked_prime (by norm_num) (by norm_num)) four f11
    {8, 11, 12, 13} (fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption)
    fun J c j₁ j₂ j₃ D le av => hist7 D le fun j a b => by
      have := av j a b; simp only [mem_insert, mem_singleton, not_or] at this; exact this)

/-- **8 or 12 occurs infinitely often in A384336, or a prime is followed by 7 infinitely often.** -/
theorem eight_or_twelve_or_prime_seven : {i : ℕ | A i = 8}.Infinite ∨ {i : ℕ | A i = 12}.Infinite ∨
    {i : ℕ | (A i).Prime ∧ A (i + 1) = 7}.Infinite := by
  classical
  rcases eight_or_twelve_or_five_visits with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  have h' := h.sdiff (Set.finite_le_nat 2)
  have ex : ∀ p ∈ {p : ℕ | p.Prime ∧ {i : ℕ | A i = p}.encard = 5} \ {n | n ≤ 2},
      ∃ s, A s = p ∧ C s p = 5 := by
    rintro p ⟨⟨hp, hc⟩, -⟩
    have hf : {i : ℕ | A i = p}.Finite := Set.finite_of_encard_eq_coe (k := 5) hc
    have h5 : hf.toFinset.card = 5 := by
      rw [hf.encard_eq_coe_toFinset_card] at hc
      exact_mod_cast hc
    have := card_le_C (n := hf.toFinset.sup id) (x := p) hf.toFinset fun t ht =>
      ⟨le_sup (f := id) ht, hf.mem_toFinset.mp ht⟩
    obtain ⟨s, -, hs, hs5⟩ := rank_occ (show 1 ≤ 5 by norm_num) (h5 ▸ this)
    exact ⟨s, hs, hs5⟩
  choose! s hs using ex
  refine Set.infinite_of_injOn_mapsTo (f := s) (fun p hp p' hp' he => ?_) (fun p hp => ?_) h'
  · rw [← (hs p hp).1, ← (hs p' hp').1, he]
  · have h2 : 2 < p := not_le.mp hp.2
    refine ⟨by rw [(hs p hp).1]; exact hp.1.1, ?_⟩
    rw [prime_succ_C hp.1.1 h2 (hs p hp).1, (hs p hp).2]

end FactorCounting.Slow
