import Landing.LSixA
import Landing.LSixEnd

/-!
# 6 occurs infinitely often, stage (b): consequences of "6 finite" (ANS-049 §§3–4)

0-based. Under `h6 : ¬ {i | A i = 6}.Infinite`:
* `primes_le_three`: large primes have at most three visits (a fourth visit outputs 6);
* `occ3`: the visits of a large prime `p` are exactly its deliveries by 3, 4 and 5; `C_prime_eq` gives the count
  at every time; `no_other_source`: no other source outputs a large prime;
* `fin_prime`: a prime `v ≥ 7` (in particular 7, 11, 13) occurs finitely often; `cutoff6`: after some `T`
  none of 6, 7, 11, 13 occurs;
* `C8_le`: `C N 8 ≤ 1 + g(c + C N 4)` (ANS-049 (10)).
-/

namespace FactorCounting.Six

open Finset FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

section W3

variable (h6 : ¬ {i : ℕ | A i = 6}.Infinite)
include h6

theorem primes_le_three : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 3 := by
  have hfin : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 3 < ((List.range n).map A).count p}.Finite := by
    by_contra hinf
    exact h6 (OMA.R_oeis_a384336_R1.ranked_successor 3 hinf)
  obtain ⟨P, hP⟩ := hfin.bddAbove
  refine ⟨P + 3, fun p hp hpP n => ?_⟩
  by_contra hn
  push Not at hn
  have : p ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 3 < ((List.range n).map A).count p} :=
    ⟨hp, by omega, n + 1, by rw [← C_eq_cnt]; omega⟩
  have := hP this
  omega

omit h6 in
theorem deliveries_distinct {p : ℕ} (hp : 5 ≤ p) :
    sA p + 1 ≠ sB p + 1 ∧ sA p + 1 ≠ sC p + 1 ∧ sB p + 1 ≠ sC p + 1 := by
  have h1 := sA_ne_sB hp
  have h2 := sA_ne_sC (show 3 ≤ p by omega)
  have h3 := sB_ne_sC hp
  exact ⟨h1, by omega, by omega⟩

/-- The visits of a large prime are its three deliveries. -/
theorem occ3 : ∃ P, ∀ p t, p.Prime → P ≤ p → A t = p → t = sA p + 1 ∨ t = sB p + 1 ∨ t = sC p + 1 := by
  obtain ⟨P, hP⟩ := primes_le_three h6
  refine ⟨P + 5, fun p t hp hPp ht => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨d1, d2, d3⟩ := deliveries_distinct (show 5 ≤ p by omega)
  set n := sA p + sB p + sC p + t + 1
  have hS := C_ge_of_positions (n := n) (p := p) {sA p + 1, sB p + 1, sC p + 1, t} (fun s hs => by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨by omega, (sA_spec (by omega)).2⟩
    · exact ⟨by omega, (sB_spec (by omega)).2⟩
    · exact ⟨by omega, (sC_spec (by omega)).2⟩
    · exact ⟨by omega, ht⟩)
  have hc : ({sA p + 1, sB p + 1, sC p + 1, t} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_pair (by omega)]
  have := hP p hp (by omega) n
  omega

/-- The count of a large prime at time `n`. -/
theorem C_prime_eq : ∃ P, ∀ p n, p.Prime → P ≤ p →
    C n p = (if sA p + 1 ≤ n then 1 else 0) + (if sB p + 1 ≤ n then 1 else 0) + (if sC p + 1 ≤ n then 1 else 0) := by
  classical
  obtain ⟨P, hP⟩ := occ3 h6
  refine ⟨P + 5, fun p n hp hPp => ?_⟩
  obtain ⟨d1, d2, d3⟩ := deliveries_distinct (show 5 ≤ p by omega)
  have hset : (range (n + 1)).filter (fun j => A j = p) =
      ({sA p + 1, sB p + 1, sC p + 1} : Finset ℕ).filter (fun j => j ≤ n) := by
    ext j
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, hA⟩
      exact ⟨hP p j hp (by omega) hA, by omega⟩
    · rintro ⟨hj | hj | hj, hjn⟩ <;> subst hj
      · exact ⟨by omega, (sA_spec (by omega)).2⟩
      · exact ⟨by omega, (sB_spec (by omega)).2⟩
      · exact ⟨by omega, (sC_spec (by omega)).2⟩
  unfold C
  rw [hset, filter_insert, filter_insert, filter_singleton]
  split_ifs <;> simp_all <;> omega

/-- No source other than 3, 4, 5 outputs a large prime. -/
theorem no_other_source : ∃ P, ∀ p t, p.Prime → P ≤ p → A (t + 1) = p → A t = 3 ∨ A t = 4 ∨ A t = 5 := by
  obtain ⟨P, hP⟩ := occ3 h6
  refine ⟨P + 5, fun p t hp hPp ht => ?_⟩
  rcases hP p (t + 1) hp (by omega) ht with h | h | h
  · left; rw [show t = sA p by omega]; exact (sA_spec (by omega)).1
  · right; left; rw [show t = sB p by omega]; exact (sB_spec (by omega)).1
  · right; right; rw [show t = sC p by omega]; exact (sC_spec (by omega)).1

/-- A prime `v ≥ 7` occurs finitely often. -/
theorem fin_prime {v : ℕ} (hv : v.Prime) (hv7 : 7 ≤ v) : {i : ℕ | A i = v}.Finite := by
  by_contra hinf
  obtain ⟨P, hP⟩ := no_other_source h6
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (P + 5)
  obtain ⟨i, hi, hi'⟩ := FactorCounting.Lag.emits hinf
    (fun _ h => OMA.R_oeis_a384336_R1.prime_successor hv (by omega) h) (show 3 ≤ q by omega)
  rcases hP q i hq (by omega) hi' with h | h | h <;> rw [hi] at h <;> omega

theorem cutoff6 : ∃ T, ∀ t, T ≤ t → A t ≠ 6 ∧ A t ≠ 7 ∧ A t ≠ 11 ∧ A t ≠ 13 := by
  have hfin : ({i : ℕ | A i = 6} ∪ {i | A i = 7} ∪ {i | A i = 11} ∪ {i | A i = 13}).Finite :=
    (((Set.not_infinite.mp h6).union (fin_prime h6 (by norm_num) le_rfl)).union
      (fin_prime h6 (by norm_num) (by norm_num))).union (fin_prime h6 (by norm_num) (by norm_num))
  obtain ⟨T, hT⟩ := hfin.bddAbove
  refine ⟨T + 1, fun t ht => ?_⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := hT (a := t) (by simp [h]); omega

/-- Prime outputs of a source other than 3, 4, 5 are bounded. -/
theorem prime_outputs_W3 : ∃ c, ∀ n y, y ≠ 3 → y ≠ 4 → y ≠ 5 →
    ((Icc 1 n).filter (fun t => A t = y ∧ (A (t + 1)).Prime)).card ≤ c := by
  classical
  obtain ⟨P, hP⟩ := no_other_source h6
  refine ⟨P, fun n y hy3 hy4 hy5 => ?_⟩
  set S := (Icc 1 n).filter (fun t => A t = y ∧ (A (t + 1)).Prime) with hS
  have hinj : Set.InjOn (fun t => A (t + 1)) (S : Set ℕ) := by
    intro t ht t' ht' he
    simp only [hS, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht ht'
    exact out_inj ht.1.1 ht'.1.1 ht.2.1 ht'.2.1 he
  have := card_le_card_of_injOn (fun t => A (t + 1)) (t := range P) (fun t ht => by
    simp only [hS, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
    simp only [coe_range, Set.mem_Iio]
    by_contra hbig
    push Not at hbig
    rcases hP (A (t + 1)) t ht.2.2 hbig rfl with h | h | h <;> rw [ht.2.1] at h <;> omega) hinj
  rwa [card_range] at this

/-- **The count of 8** (ANS-049 (10)). -/
theorem C8_le : ∃ c, ∀ N, 4 ≤ N → C N 8 ≤ 1 + g (c + C N 4) := by
  obtain ⟨c, hc⟩ := prime_outputs_W3 h6
  refine ⟨c + 6, fun N hN => ?_⟩
  have hev := event_count N 8 Nat.Prime Nat.not_prime_zero
  have hpo := hc N 8 (by norm_num) (by norm_num) (by norm_num)
  have hP := P_eq_sum N 8 (by norm_num)
  have hpd : (8 : ℕ).properDivisors = {1, 2, 4} := by decide
  rw [hpd] at hP
  simp only [sum_insert (show (1 : ℕ) ∉ ({2, 4} : Finset ℕ) by decide),
    sum_insert (show (2 : ℕ) ∉ ({4} : Finset ℕ) by decide), sum_singleton] at hP
  have h1 : C N 1 ≤ 3 := C_one_le N
  have h2 : C N 2 ≤ 2 := by
    rcases Nat.lt_or_ge N 4 with h | h
    · omega
    · rw [C_two_val h]
  set m := c + 6 + C N 4 with hm
  have hpi : ((range (Return.F N 8)).filter Nat.Prime).card ≤ m := by omega
  have hF := F_le_of_pi N 8 m (by omega) hpi
  have hCF := C_le_F N 8
  unfold g
  omega

end W3

end FactorCounting.Six
