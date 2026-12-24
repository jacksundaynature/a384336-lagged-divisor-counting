import Landing.LSix
import Landing.LSlowEnd
import Landing.LSlowHyp

/-!
# A slow fourth emitter is impossible (A384336, 0-based)

**`no_slow_fourth : SlowFourth e → False`** (`SlowFourth` in `LSlowHyp`). At a horizon `N` let `U, V, Z` be the counts of
3, 4, 5, `W` the total count of 6, …, 10, and `ℓ = min(U, V, Z, C N e - 2)`.
* `pairs_le`: for large primes `p < q ≤ ℓ` both have had their four visits before `N`, so the first visit of `pq` outputs
  one of 3, …, 10 at a position `≤ N` (otherwise it outputs 11).
* `Z_ge`: the first visit of `2q` comes before the first visit of `q` and outputs 5.
* `W_le`: prime inversion for the counts of 6, …, 10.
* With the clock inequalities, `slow_end` gives `min(U, V, Z) > 2ℓ + K` for large `U`. So when `e` delivers a large prime
  `q`, each of 3, 4, 5 has already delivered `2q`, before the fourth visit of `q`. This contradicts `late`.
-/

namespace FactorCounting.Slow

open Finset FactorCounting.Adjoin FactorCounting.Lag FactorCounting.Seven FactorCounting.Six FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

theorem G_mono {a b : ℕ} (h : a ≤ b) : G a ≤ G b := by
  unfold G
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h) (Nat.add_le_add_right (Nat.log_mono_right h) 4)

theorem le_G {y m : ℕ} (hm : 1 ≤ m) (h : Nat.primeCounting y ≤ m) : y ≤ G m := le_g hm h

/-- The total count of 6, …, 10. -/
def W (N : ℕ) : ℕ := C N 6 + C N 7 + C N 8 + C N 9 + C N 10

theorem C_one_le' (N : ℕ) : C N 1 ≤ 5 := by
  unfold C
  refine (card_le_card (t := range 5) fun j hj => ?_).trans (by simp)
  simp only [mem_filter, mem_range] at hj ⊢
  by_contra h
  have := A_ge_three (show 5 ≤ j by omega); omega

theorem C_two_le' (N : ℕ) : C N 2 ≤ 5 := by
  unfold C
  refine (card_le_card (t := range 5) fun j hj => ?_).trans (by simp)
  simp only [mem_filter, mem_range] at hj ⊢
  by_contra h
  have := A_ge_three (show 5 ≤ j by omega); omega

/-- Prime inversion (note 13, 3.2), without a logarithm of `N`. -/
theorem inv_G (N x B : ℕ) (hx : x ≠ 0) (hB : ∑ d ∈ x.properDivisors, C N d ≤ B) :
    C N x ≤ 1 + G (C N 3 + 3 + B) := by
  have hev := event_count N x Nat.Prime Nat.not_prime_zero
  have hpo := prime_outputs_uncond N x
  have hP := P_eq_sum N x hx
  have hs := FactorCounting.Final.C_shift N 2 3
  have hF := F_le_of_pi N x (C N 3 + 3 + B) (by omega) (by omega)
  have hCF := C_le_F N x
  unfold G
  omega

theorem W_le (N : ℕ) : W N ≤ 8 * (1 + G (13 + 2 * C N 3 + C N 4 + C N 5)) := by
  have h1 := C_one_le' N
  have h2 := C_two_le' N
  have key : ∀ x B, x ≠ 0 → ∑ d ∈ x.properDivisors, C N d ≤ B → B ≤ 10 + C N 3 + C N 4 + C N 5 →
      C N x ≤ 1 + G (13 + 2 * C N 3 + C N 4 + C N 5) := fun x B hx hB hB' =>
    (inv_G N x B hx hB).trans (Nat.add_le_add_left (G_mono (by omega)) 1)
  have h6 := key 6 (C N 1 + (C N 2 + C N 3)) (by norm_num) (by
    rw [show (6 : ℕ).properDivisors = {1, 2, 3} by decide, sum_insert (by decide), sum_insert (by decide),
      sum_singleton]) (by omega)
  have h7 := key 7 (C N 1) (by norm_num) (by
    rw [show (7 : ℕ).properDivisors = {1} by decide, sum_singleton]) (by omega)
  have h8 := key 8 (C N 1 + (C N 2 + C N 4)) (by norm_num) (by
    rw [show (8 : ℕ).properDivisors = {1, 2, 4} by decide, sum_insert (by decide), sum_insert (by decide),
      sum_singleton]) (by omega)
  have h9 := key 9 (C N 1 + C N 3) (by norm_num) (by
    rw [show (9 : ℕ).properDivisors = {1, 3} by decide, sum_insert (by decide), sum_singleton]) (by omega)
  have h10 := key 10 (C N 1 + (C N 2 + C N 5)) (by norm_num) (by
    rw [show (10 : ℕ).properDivisors = {1, 2, 5} by decide, sum_insert (by decide), sum_insert (by decide),
      sum_singleton]) (by omega)
  unfold W
  omega

/-- Positions with a value in `[3, 10]`. -/
theorem count_le (N : ℕ) : ((range (N + 1)).filter (fun j => 3 ≤ A j ∧ A j ≤ 10)).card ≤
    C N 3 + C N 4 + C N 5 + W N := by
  classical
  have h : ((range (N + 1)).filter (fun j => 3 ≤ A j ∧ A j ≤ 10)).card ≤ ∑ v ∈ Icc 3 10, C N v := by
    rw [card_eq_sum_card_fiberwise (f := A) (t := Icc 3 10) (fun j hj => by
      have := (mem_filter.mp (mem_coe.mp hj)).2; exact mem_coe.mpr (mem_Icc.mpr this))]
    refine sum_le_sum fun v _ => ?_
    unfold C
    refine card_le_card fun j hj => ?_
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  rw [show (Icc 3 10 : Finset ℕ) = {3, 4, 5, 6, 7, 8, 9, 10} by decide] at h
  repeat rw [sum_insert (by decide)] at h
  rw [sum_singleton] at h
  unfold W
  omega

section slow

variable {e : ℕ} (H : SlowFourth e)
include H

/-- `e` delivers a large `x ≤ C N e - 2` at a position `≤ N - 1`. -/
theorem delivery : ∃ M, ∀ x, M ≤ x → ∃ t, A t = e ∧ A (t + 1) = x ∧ ∀ N, x + 2 ≤ C N e → t + 2 ≤ N := by
  obtain ⟨M, hM⟩ := H.emits
  obtain ⟨b, T, hT⟩ := H.clocked
  refine ⟨M + T + 3, fun x hx => ?_⟩
  obtain ⟨t, h1, h2⟩ := hM x (by omega)
  refine ⟨t, h1, h2, fun N hN => ?_⟩
  have hl := pos_ge h2
  have h3 := hT t (by omega) h1
  by_contra hc
  have h4 := C_mono e (show N ≤ t + 1 by omega)
  have h5 := FactorCounting.Final.C_shift t 1 e
  omega

/-- A large prime `p ≤ min(U, V, Z, C N e - 2)` has four visits before `N`. -/
theorem complete : ∃ P, ∀ p N, p.Prime → P ≤ p → p ≤ C N 3 → p ≤ C N 4 → p ≤ C N 5 → p + 2 ≤ C N e →
    4 ≤ C (N - 1) p := by
  obtain ⟨M, hM⟩ := delivery H
  refine ⟨M + 5, fun p N hp hP h3 h4 h5 he => ?_⟩
  obtain ⟨t, h1, h2, ht⟩ := hM p (by omega)
  have ht := ht N he
  have dA := delivered_A (N := N) (show 3 ≤ p by omega) h3
  have dB := delivered_B (N := N) (show 5 ≤ p by omega) h4
  have dC := delivered_C (N := N) (show 3 ≤ p by omega) h5
  obtain ⟨d1, d2, d3⟩ := deliveries_distinct (show 5 ≤ p by omega)
  have sA' := sA_spec (show 3 ≤ p by omega)
  have sB' := sB_spec (show 5 ≤ p by omega)
  have sC' := sC_spec (show 3 ≤ p by omega)
  have h6 := H.six_le
  have nA : t ≠ sA p := by rintro rfl; rw [sA'.1] at h1; omega
  have nB : t ≠ sB p := by rintro rfl; rw [sB'.1] at h1; omega
  have nC : t ≠ sC p := by rintro rfl; rw [sC'.1] at h1; omega
  have := C_ge_of_positions (n := N - 1) (p := p) {t + 1, sA p + 1, sB p + 1, sC p + 1} (fun s hs => by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, sA'.2⟩
    · exact ⟨by omega, sB'.2⟩
    · exact ⟨by omega, sC'.2⟩)
  rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
  exact this

/-- **First visits of `pq`.** -/
theorem pairs_le : ∃ P, ∀ N,
    (((Nat.primesLE (min (min (C N 3) (min (C N 4) (C N 5))) (C N e - 2))).filter (fun p => P ≤ p)).card).choose 2
      ≤ C N 3 + C N 4 + C N 5 + W N := by
  classical
  obtain ⟨P₁, hP₁⟩ := complete H
  obtain ⟨P₂, hP₂⟩ := H.four
  obtain ⟨T, hT⟩ := cutoff_of (B := {11}) (fun v hv => by rw [mem_singleton.mp hv]; exact H.no_eleven)
  set P := P₁ + P₂ + T + 7 with hP
  refine ⟨P, fun N => ?_⟩
  set L := min (min (C N 3) (min (C N 4) (C N 5))) (C N e - 2) with hL
  set B := (Nat.primesLE L).filter (fun p => P ≤ p) with hB
  rw [← card_powersetCard 2 B]
  have hmemB : ∀ S ∈ powersetCard 2 B, S.card = 2 ∧ ∀ r ∈ S, r.Prime ∧ r ≤ L ∧ P ≤ r := by
    intro S hS
    have hS2 := mem_powersetCard.mp hS
    refine ⟨hS2.2, fun r hr => ?_⟩
    have := mem_filter.mp (hS2.1 hr)
    rw [Nat.mem_primesLE] at this
    exact ⟨this.1.2, this.1.1, this.2⟩
  have hfirst : ∀ S ∈ powersetCard 2 B, ∃ s, A s = S.prod id ∧ C s (S.prod id) = 1 := by
    intro S hS
    obtain ⟨hc, hr⟩ := hmemB S hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have ha := hr a (by simp)
    have hb := hr b (by simp)
    have hx : 3 ≤ ({a, b} : Finset ℕ).prod id := by
      rw [prod_pair hab]; simp only [id]; nlinarith
    obtain ⟨s, -, hs, hs1⟩ := rank_occ le_rfl (C_pos (sA_spec hx).2)
    exact ⟨s, hs, hs1⟩
  choose! s hs using hfirst
  have hfull : ∀ r, r.Prime → P ≤ r → r ≤ L → 4 ≤ C (N - 1) r := by
    intro r hr hPr hrL
    exact hP₁ r N hr (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmaps : ∀ S ∈ powersetCard 2 B, s S + 1 ∈ (range (N + 1)).filter (fun j => 3 ≤ A j ∧ A j ≤ 10) := by
    intro S hS
    obtain ⟨hs0, hs1⟩ := hs S hS
    obtain ⟨hc, hr⟩ := hmemB S hS
    obtain ⟨p, q, hpq, hSpq⟩ := card_eq_two.mp hc
    have hp := hr p (by rw [hSpq]; simp)
    have hq := hr q (by rw [hSpq]; simp)
    have hprod : S.prod id = q * p := by rw [hSpq, prod_pair hpq]; simp [mul_comm]
    rw [hprod] at hs0 hs1
    have hbig : T + 4 ≤ s S := by have := pos_ge hs0; have := hp.2.2; have := hq.2.2; nlinarith
    have hout := succ_qp hp.1 hq.1 (by omega) (by omega) hpq (by omega) hs0
    have h11 : A (s S + 1) ≠ 11 := fun h => hT (s S + 1) (by omega) (by rw [h]; simp)
    have p4 := hP₂ p hp.1 (by omega) (s S)
    have q4 := hP₂ q hq.1 (by omega) (s S)
    have hsN : s S + 1 ≤ N := by
      by_contra hc'
      have h1 := (hfull p hp.1 hp.2.2 hp.2.1).trans (C_mono p (show N - 1 ≤ s S by omega))
      have h2 := (hfull q hq.1 hq.2.2 hq.2.1).trans (C_mono q (show N - 1 ≤ s S by omega))
      omega
    simp only [mem_filter, mem_range]
    omega
  have hinj : Set.InjOn (fun S => s S + 1) (powersetCard 2 B : Set (Finset ℕ)) := by
    intro S hS S' hS' he
    simp only at he
    have e1 := (hs S hS).1
    have e2 := (hs S' hS').1
    have hss : s S = s S' := by omega
    rw [hss] at e1
    have hpr : S.prod id = S'.prod id := by rw [← e1, ← e2]
    rw [← primeFactors_pair (hmemB S hS).1 (fun r hr => ((hmemB S hS).2 r hr).1),
      ← primeFactors_pair (hmemB S' hS').1 (fun r hr => ((hmemB S' hS').2 r hr).1), hpr]
  exact (card_le_card_of_injOn _ hmaps hinj).trans (count_le N)

/-- **The lower bound for the count of 5.** -/
theorem Z_ge : ∃ Q, ∀ N, Nat.primeCounting (C N 3) ≤ C N 5 + Q := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := H.first
  set Q := Q₀ + 7 with hQ
  refine ⟨Q, fun N => ?_⟩
  set Qs := (Nat.primesLE (C N 3)).filter (fun q => Q ≤ q) with hQs
  have hfirst : ∀ q ∈ Qs, ∃ t, A t = q * 2 ∧ C t (q * 2) = 1 := by
    intro q hq
    have hq7 : 7 ≤ q := by have := (mem_filter.mp hq).2; omega
    obtain ⟨t, -, ht, hct⟩ := rank_occ le_rfl (C_pos (sA_spec (show 3 ≤ q * 2 by omega)).2)
    exact ⟨t, ht, hct⟩
  choose! s hs using hfirst
  have hmaps : ∀ q ∈ Qs, s q + 1 ∈ (range (N + 1)).filter (fun j => A j = 5) := by
    intro q hqmem
    obtain ⟨hqp, hQq⟩ := mem_filter.mp hqmem
    rw [Nat.mem_primesLE] at hqp
    obtain ⟨hqU, hq⟩ := hqp
    obtain ⟨hs0, hs1⟩ := hs q hqmem
    have h0 := hQ₀ q hq (by omega) (s q) hs0 hs1
    have hlate := pos_ge hs0
    have h5 := succ_q2 hq (by omega) (by omega) hs0
    have hbefore : s q < sA q + 1 := by
      by_contra hge
      have := C_pos (sA_spec (show 3 ≤ q by omega)).2
      have := C_mono q (not_lt.mp hge)
      omega
    have hsA := delivered_A (N := N) (show 3 ≤ q by omega) hqU
    simp only [mem_filter, mem_range]
    omega
  have hinj : Set.InjOn (fun q => s q + 1) (Qs : Set ℕ) := by
    intro q hq q' hq' he
    simp only at he
    have e1 := (hs q hq).1
    have e2 := (hs q' hq').1
    rw [show s q = s q' by omega] at e1
    rw [e1] at e2
    omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  have hpi : Nat.primeCounting (C N 3) ≤ Qs.card + Q := pi_le_filter (C N 3) Q
  have : ((range (N + 1)).filter (fun j => A j = 5)).card = C N 5 := rfl
  omega

/-- For large `U`, the counts of 3, 4 and 5 are more than twice the count of `e`. -/
theorem gap (K : ℕ) : ∃ U₀, ∀ N, U₀ ≤ C N 3 →
    2 * C N e + K < C N 3 ∧ 2 * C N e + K < C N 4 ∧ 2 * C N e + K < C N 5 := by
  obtain ⟨P, hP⟩ := pairs_le H
  obtain ⟨Q, hQ⟩ := Z_ge H
  obtain ⟨U₀, hU₀⟩ := slow_end P (Q + 1) 13 (K + 4)
  refine ⟨U₀, fun N hN => ?_⟩
  by_contra hcon
  set L := min (min (C N 3) (min (C N 4) (C N 5))) (C N e - 2) with hL
  set m := Nat.primeCounting L with hm
  have hq := hQ N
  have h7 : (m - P) * (m - P - 1) ≤ 2 * (C N 3 + C N 4 + C N 5 + W N) := by
    set B := ((Nat.primesLE L).filter (fun p => P ≤ p)).card with hB
    have hmB : m - P ≤ B := by have := pi_le_filter L P; omega
    calc (m - P) * (m - P - 1) ≤ B * (B - 1) := Nat.mul_le_mul hmB (by omega)
      _ = 2 * B.choose 2 := two_choose B
      _ ≤ 2 * (C N 3 + C N 4 + C N 5 + W N) := Nat.mul_le_mul_left 2 (hP N)
  have := hU₀ (C N 3) (C N 4) (C N 5) (W N) L m (le_G (by omega) (by omega)) (le_G (by omega) (clock_UZ N))
    (le_G (by omega) (clock_V N)) (le_G (by omega) (clock_Z N)) (W_le N) (le_G (by omega) (by omega)) h7
    (by omega)
  omega

/-- **A slow fourth emitter is impossible.** -/
theorem no_slow_fourth : False := by
  obtain ⟨M, hM⟩ := H.emits
  obtain ⟨b, T, hT⟩ := H.clocked
  obtain ⟨P, hP⟩ := H.four
  obtain ⟨Q, hQ⟩ := H.late
  obtain ⟨U₀, hU₀⟩ := gap H (2 * b)
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (M + T + P + Q + sA (U₀ + 3) + 10)
  obtain ⟨t, ht, ht1⟩ := hM q (by omega)
  have hl := pos_ge ht1
  have hqb' := hT t (by omega) ht
  have hU : U₀ ≤ C t 3 := by
    have h1 := C_three_sA (show 3 ≤ U₀ + 3 by omega)
    have := C_mono 3 (show sA (U₀ + 3) ≤ t by omega)
    omega
  obtain ⟨g3, g4, g5⟩ := hU₀ t hU
  have h4 := hP q hq (by omega) (t + 1)
  -- each of 3, 4, 5 delivers `2q` before `t`
  have early : ∀ d s, A d = A s → A (d + 1) = q * 2 → A (s + 1) = q * 2 → 1 ≤ d → 1 ≤ s → s + 2 ≤ t →
      C (d + 1) q < 4 := fun d s h1 h2 h3 hd hs' hst => by
    have hds : d = s := Return.out_inj hd hs' h1 rfl (h2.trans h3.symm)
    have := occ_strict (show d + 1 < t + 1 by omega) ht1
    omega
  obtain ⟨d, hd, s, hs, hs1, hs4⟩ := hQ q hq (by omega)
  have a0 : A 0 = 1 := by decide
  have pos : ∀ x, 3 ≤ A x → 1 ≤ x := fun x hx => by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · omega
    · exact h
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · have e := sA_spec (show 3 ≤ q * 2 by omega)
    have := early s (sA (q * 2)) (hs.trans e.1.symm) hs1 e.2 (pos _ (by omega)) (pos _ (by omega))
      (delivered_A (by omega) (by omega))
    omega
  · have e := sB_spec (show 5 ≤ q * 2 by omega)
    have := early s (sB (q * 2)) (hs.trans e.1.symm) hs1 e.2 (pos _ (by omega)) (pos _ (by omega))
      (delivered_B (by omega) (by omega))
    omega
  · have e := sC_spec (show 3 ≤ q * 2 by omega)
    have := early s (sC (q * 2)) (hs.trans e.1.symm) hs1 e.2 (pos _ (by omega)) (pos _ (by omega))
      (delivered_C (by omega) (by omega))
    omega

end slow

end FactorCounting.Slow
