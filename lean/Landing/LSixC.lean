import Landing.LSixB

/-!
# 6 occurs infinitely often, stage (c): first visits of `pq` and the lower bound for the 5-clock
(ANS-049 §§5–6)

0-based. Under `h6 : ¬ {i | A i = 6}.Infinite`, with `U, V, Z` the counts of 3, 4, 5 up to `N`:
* `pairs_le`: for primes `P ≤ p < q ≤ min(U, V, Z)` the first visit of `pq` outputs 3, 4, 5 or 8 at a position
  `≤ N`; hence `(#primes in [P, min])` choose 2 `≤ U + V + Z + C N 8` (ANS-049 (13)).
* `early_delivery`: for a fixed large prime `p₀` and every large prime `q`, some emitter delivers `p₀q` before the
  third visit of `q` (the rank argument: otherwise the visits of ranks 1, 4, 5 of `p₀q` give a forbidden output).
* `Z_ge`: the first visit of `2q` precedes the first visit of `q` and outputs 5; hence `π(U + 2) ≤ Z + Q`
  (ANS-049 (18)).
-/

namespace FactorCounting.Six

open Finset FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

theorem le_time_of_C_lt {x s t : ℕ} (h : C s x < C t x) : s < t := by
  by_contra hc; push Not at hc; have := C_mono x hc; omega

section W3

variable (h6 : ¬ {i : ℕ | A i = 6}.Infinite)
include h6

/-- Counts of a large prime before and after its deliveries. -/
theorem C_prime_bounds : ∃ P, ∀ p n, p.Prime → P ≤ p →
    C n p ≤ 3 ∧ (n < max (sA p) (max (sB p) (sC p)) + 1 → C n p ≤ 2) ∧
    (max (sA p) (max (sB p) (sC p)) + 1 ≤ n → C n p = 3) ∧
    (n < min (sA p) (min (sB p) (sC p)) + 1 → C n p = 0) := by
  obtain ⟨P, hP⟩ := C_prime_eq h6
  refine ⟨P, fun p n hp hPp => ?_⟩
  rw [hP p n hp hPp]
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

omit h6 in
/-- `qp` (q, p distinct primes ≥ 5) is visited at least three times eventually. -/
theorem three_deliveries {x : ℕ} (hx : 5 ≤ x) : ∃ n, 3 ≤ C n x := by
  obtain ⟨d1, d2, d3⟩ := deliveries_distinct hx
  refine ⟨sA x + sB x + sC x + 2, ?_⟩
  have := C_ge_of_positions (n := sA x + sB x + sC x + 2) (p := x) {sA x + 1, sB x + 1, sC x + 1} (fun s hs => by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨by omega, (sA_spec (by omega)).2⟩
    · exact ⟨by omega, (sB_spec (by omega)).2⟩
    · exact ⟨by omega, (sC_spec (by omega)).2⟩)
  rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
  exact this

omit h6 in
theorem pos_ge {t x : ℕ} (h : A t = x) : x ≤ t + 1 := by rw [← h]; exact A_le t

/-- If both primes are complete at the first visit of `qp`, its third visit outputs 11. -/
theorem first_visit_qp : ∃ P, ∀ p q s, p.Prime → q.Prime → P ≤ p → p < q → A s = q * p → C s (q * p) = 1 →
    C s p + C s q ≤ 5 ∧ A (s + 1) = 3 + C s p + C s q := by
  obtain ⟨P, hP⟩ := C_prime_bounds h6
  obtain ⟨T, hT⟩ := cutoff6 h6
  refine ⟨P + T + 7, fun p q s hp hq hPp hpq hs hs1 => ?_⟩
  have hx5 : 5 ≤ q * p := by nlinarith
  have hsT : T + 4 ≤ s := by have := pos_ge hs; nlinarith
  have hsucc := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) hs
  refine ⟨?_, by rw [hsucc, hs1]; omega⟩
  by_contra hc
  push Not at hc
  have hp3 := (hP p s hp (by omega)).1
  have hq3 := (hP q s hq (by omega)).1
  -- the third visit
  obtain ⟨n, hn⟩ := three_deliveries (x := q * p) hx5
  obtain ⟨s3, -, hs3, hc3⟩ := rank_occ (show 1 ≤ 3 by norm_num) hn
  have hlt : s < s3 := le_time_of_C_lt (x := q * p) (by omega)
  have hp' := C_mono p hlt.le
  have hq' := C_mono q hlt.le
  have hp3' := (hP p s3 hp (by omega)).1
  have hq3' := (hP q s3 hq (by omega)).1
  have h11 := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) hs3
  have := (hT (s3 + 1) (by omega)).2.2.1
  omega

omit h6 in
theorem primeFactors_pair {T : Finset ℕ} (hT : T.card = 2) (hpr : ∀ p ∈ T, p.Prime) :
    (T.prod id).primeFactors = T := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT
  have ha := hpr a (by simp)
  have hb := hpr b (by simp)
  rw [prod_pair hab]
  simp only [id]
  rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
  rfl

omit h6 in
theorem count_3458 (N : ℕ) : ((range (N + 1)).filter (fun j => A j = 3 ∨ A j = 4 ∨ A j = 5 ∨ A j = 8)).card ≤
    C N 3 + C N 4 + C N 5 + C N 8 := by
  unfold C
  rw [filter_or, filter_or, filter_or]
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le ((range (N + 1)).filter (fun j => A j = 4))
    (((range (N + 1)).filter (fun j => A j = 5)) ∪ (range (N + 1)).filter (fun j => A j = 8))
  have h2 := card_union_le ((range (N + 1)).filter (fun j => A j = 5)) ((range (N + 1)).filter (fun j => A j = 8))
  omega

/-- **First visits of `pq`** (ANS-049 (13)). -/
theorem pairs_le : ∃ P, ∀ N,
    (((Nat.primesLE (min (C N 3) (min (C N 4) (C N 5)))).filter (fun p => P ≤ p)).card).choose 2
      ≤ C N 3 + C N 4 + C N 5 + C N 8 := by
  classical
  obtain ⟨P₁, hP₁⟩ := first_visit_qp h6
  obtain ⟨P₂, hP₂⟩ := C_prime_bounds h6
  obtain ⟨T6, hT6⟩ := cutoff6 h6
  refine ⟨P₁ + P₂ + T6 + 7, fun N => ?_⟩
  set L := min (C N 3) (min (C N 4) (C N 5)) with hL
  set B := (Nat.primesLE L).filter (fun p => P₁ + P₂ + T6 + 7 ≤ p) with hB
  rw [← card_powersetCard 2 B]
  have hmemB : ∀ T ∈ powersetCard 2 B, T.card = 2 ∧ ∀ r ∈ T, r.Prime ∧ r ≤ L ∧ P₁ + P₂ + T6 + 7 ≤ r := by
    intro T hT
    have hT2 := mem_powersetCard.mp hT
    refine ⟨hT2.2, fun r hr => ?_⟩
    have := mem_filter.mp (hT2.1 hr)
    rw [Nat.mem_primesLE] at this
    exact ⟨this.1.2, this.1.1, this.2⟩
  have hfirst : ∀ T ∈ powersetCard 2 B, ∃ s, A s = T.prod id ∧ C s (T.prod id) = 1 := by
    intro T hT
    obtain ⟨hc, hr⟩ := hmemB T hT
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have ha := hr a (by simp)
    have hb := hr b (by simp)
    have hx : 3 ≤ ({a, b} : Finset ℕ).prod id := by
      rw [prod_pair hab]; simp only [id]; nlinarith
    obtain ⟨s, -, hs, hs1⟩ := rank_occ le_rfl (C_pos (sA_spec hx).2)
    exact ⟨s, hs, hs1⟩
  choose! S hS using hfirst
  have hdel : ∀ r, r.Prime → P₁ + P₂ + T6 + 7 ≤ r → r ≤ L → max (sA r) (max (sB r) (sC r)) + 1 ≤ N - 1 := by
    intro r hr hPr hrL
    have h3 := delivered_A (N := N) (show 3 ≤ r by omega) (le_trans hrL (min_le_left _ _))
    have h4 := delivered_B (N := N) (show 5 ≤ r by omega)
      (le_trans hrL ((min_le_right _ _).trans (min_le_left _ _)))
    have h5 := delivered_C (N := N) (show 3 ≤ r by omega)
      (le_trans hrL ((min_le_right _ _).trans (min_le_right _ _)))
    omega
  have hmaps : ∀ T ∈ powersetCard 2 B, S T + 1 ∈ (range (N + 1)).filter
      (fun j => A j = 3 ∨ A j = 4 ∨ A j = 5 ∨ A j = 8) := by
    intro T hT
    obtain ⟨hs, hs1⟩ := hS T hT
    obtain ⟨hc, hr⟩ := hmemB T hT
    obtain ⟨a, b, hab, hTab⟩ := card_eq_two.mp hc
    have ha := hr a (by rw [hTab]; simp)
    have hb := hr b (by rw [hTab]; simp)
    obtain ⟨p, q, hp, hq, hpq, hprod, hpL, hqL, hpP, hqP⟩ : ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧
        T.prod id = q * p ∧ p ≤ L ∧ q ≤ L ∧ P₁ + P₂ + T6 + 7 ≤ p ∧ P₁ + P₂ + T6 + 7 ≤ q := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, ha.1, hb.1, h, by rw [hTab, prod_pair hab]; simp [mul_comm], ha.2.1, hb.2.1, ha.2.2, hb.2.2⟩
      · exact ⟨b, a, hb.1, ha.1, h, by rw [hTab, prod_pair hab]; simp, hb.2.1, ha.2.1, hb.2.2, ha.2.2⟩
    rw [hprod] at hs hs1
    obtain ⟨hle5, hout⟩ := hP₁ p q (S T) hp hq (by omega) hpq hs hs1
    have hsN : S T + 1 ≤ N := by
      by_contra hc'
      push Not at hc'
      have h1 := (hP₂ p (S T) hp (by omega)).2.2.1 (by have := hdel p hp hpP hpL; omega)
      have h2 := (hP₂ q (S T) hq (by omega)).2.2.1 (by have := hdel q hq hqP hqL; omega)
      omega
    have hbig : T6 ≤ S T + 1 := by have := pos_ge hs; nlinarith
    have h67 := hT6 (S T + 1) hbig
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    omega
  have hinj : Set.InjOn (fun T => S T + 1) (powersetCard 2 B : Set (Finset ℕ)) := by
    intro T hT T' hT' he
    simp only at he
    have e1 := (hS T hT).1
    have e2 := (hS T' hT').1
    have hss : S T = S T' := by omega
    rw [hss] at e1
    have hpr : T.prod id = T'.prod id := by rw [← e1, ← e2]
    rw [← primeFactors_pair (hmemB T hT).1 (fun r hr => ((hmemB T hT).2 r hr).1),
      ← primeFactors_pair (hmemB T' hT').1 (fun r hr => ((hmemB T' hT').2 r hr).1), hpr]
  exact (card_le_card_of_injOn _ hmaps hinj).trans (count_3458 N)

end W3

end FactorCounting.Six
