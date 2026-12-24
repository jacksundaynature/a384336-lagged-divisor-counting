import Landing.LSlowFourth
import Landing.LFifthEnd

/-!
# A slow fifth emitter is impossible (A384336, 0-based)

`SlowFifth e`: 7 and `e > 7` are emitters whose outputs are their counts plus constants, large primes have at most five
visits, 11, 12 and 13 are finite, the third visit of `2q` comes before the first visit of `q`, and one of 3, 4, 5, 7
delivers `2q` at a time when `q` has five visits. **`no_slow_fifth : SlowFifth e → False`.** The proof follows
`no_slow_fourth`: the first visit of `pq` after five visits of both primes would output 13, and the first and the third
visit of `2q` output 5 and 7, so the counts of 3, 4, 5 and 7 are all much larger than the count of `e`.
-/

namespace FactorCounting.Slow

open Finset FactorCounting.Adjoin FactorCounting.Lag FactorCounting.Seven FactorCounting.Six FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

structure SlowFifth (e : ℕ) : Prop where
  seven_lt : 7 < e
  emits_seven : Emits 7
  clocked_seven : Clocked 7
  emits : Emits e
  clocked : Clocked e
  five : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 5
  finite : ∀ v ∈ ({11, 12, 13} : Finset ℕ), {i : ℕ | A i = v}.Finite
  third : ∃ Q, ∀ q, q.Prime → Q ≤ q → ∃ t, A t = q * 2 ∧ C t (q * 2) = 3 ∧ C t q = 0
  late : ∃ Q, ∀ q, q.Prime → Q ≤ q →
    ∃ d ∈ ({3, 4, 5, 7} : Finset ℕ), ∃ t, A t = d ∧ A (t + 1) = q * 2 ∧ 5 ≤ C (t + 1) q

/-- A clocked emitter `v` delivers a large `x ≤ C N v - 2` at a position `≤ N - 1`. -/
theorem delivery_of {v : ℕ} (em : Emits v) (clk : Clocked v) :
    ∃ M, ∀ x, M ≤ x → ∃ t, A t = v ∧ A (t + 1) = x ∧ ∀ N, x + 2 ≤ C N v → t + 2 ≤ N := by
  obtain ⟨M, hM⟩ := em
  obtain ⟨b, T, hT⟩ := clk
  refine ⟨M + T + 3, fun x hx => ?_⟩
  obtain ⟨t, h1, h2⟩ := hM x (by omega)
  refine ⟨t, h1, h2, fun N hN => ?_⟩
  have hl := pos_ge h2
  have h3 := hT t (by omega) h1
  by_contra hc
  have h4 := C_mono v (show N ≤ t + 1 by omega)
  have h5 := FactorCounting.Final.C_shift t 1 v
  omega

section fifth

variable {e : ℕ} (H : SlowFifth e)
include H

/-- A large prime `p ≤ min(U, V, Z, C N 7 - 2, C N e - 2)` has five visits before `N`. -/
theorem complete_five : ∃ P, ∀ p N, p.Prime → P ≤ p → p ≤ C N 3 → p ≤ C N 4 → p ≤ C N 5 → p + 2 ≤ C N 7 →
    p + 2 ≤ C N e → 5 ≤ C (N - 1) p := by
  obtain ⟨M, hM⟩ := delivery_of H.emits H.clocked
  obtain ⟨M', hM'⟩ := delivery_of H.emits_seven H.clocked_seven
  refine ⟨M + M' + 5, fun p N hp hP h3 h4 h5 h7 he => ?_⟩
  obtain ⟨t, h1, h2, ht⟩ := hM p (by omega)
  have ht := ht N he
  obtain ⟨u, u1, u2, hu⟩ := hM' p (by omega)
  have hu := hu N h7
  have dA := delivered_A (N := N) (show 3 ≤ p by omega) h3
  have dB := delivered_B (N := N) (show 5 ≤ p by omega) h4
  have dC := delivered_C (N := N) (show 3 ≤ p by omega) h5
  obtain ⟨d1, d2, d3⟩ := deliveries_distinct (show 5 ≤ p by omega)
  have sA' := sA_spec (show 3 ≤ p by omega)
  have sB' := sB_spec (show 5 ≤ p by omega)
  have sC' := sC_spec (show 3 ≤ p by omega)
  have h6 := H.seven_lt
  have nA : t ≠ sA p := by rintro rfl; rw [sA'.1] at h1; omega
  have nB : t ≠ sB p := by rintro rfl; rw [sB'.1] at h1; omega
  have nC : t ≠ sC p := by rintro rfl; rw [sC'.1] at h1; omega
  have mA : u ≠ sA p := by rintro rfl; rw [sA'.1] at u1; omega
  have mB : u ≠ sB p := by rintro rfl; rw [sB'.1] at u1; omega
  have mC : u ≠ sC p := by rintro rfl; rw [sC'.1] at u1; omega
  have mt : t ≠ u := by rintro rfl; omega
  have := C_ge_of_positions (n := N - 1) (p := p) {t + 1, u + 1, sA p + 1, sB p + 1, sC p + 1} (fun s hs => by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, u2⟩
    · exact ⟨by omega, sA'.2⟩
    · exact ⟨by omega, sB'.2⟩
    · exact ⟨by omega, sC'.2⟩)
  rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
    card_insert_of_notMem (by simp; omega), card_pair (by omega)] at this
  exact this

/-- **First visits of `pq`.** -/
theorem pairs_le_five : ∃ P, ∀ N,
    (((Nat.primesLE (min (min (C N 3) (min (C N 4) (C N 5))) (min (C N 7 - 2) (C N e - 2)))).filter
      (fun p => P ≤ p)).card).choose 2 ≤ C N 3 + C N 4 + C N 5 + W N := by
  classical
  obtain ⟨P₁, hP₁⟩ := complete_five H
  obtain ⟨P₂, hP₂⟩ := H.five
  obtain ⟨T, hT⟩ := cutoff_of H.finite
  set P := P₁ + P₂ + T + 7 with hP
  refine ⟨P, fun N => ?_⟩
  set L := min (min (C N 3) (min (C N 4) (C N 5))) (min (C N 7 - 2) (C N e - 2)) with hL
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
  have hfull : ∀ r, r.Prime → P ≤ r → r ≤ L → 5 ≤ C (N - 1) r := by
    intro r hr hPr hrL
    exact hP₁ r N hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
    have hne : ∀ v ∈ ({11, 12, 13} : Finset ℕ), A (s S + 1) ≠ v := fun v hv h =>
      hT (s S + 1) (by omega) (by rw [h]; exact mem_coe.mpr hv)
    have h11 := hne 11 (by decide)
    have h12 := hne 12 (by decide)
    have h13 := hne 13 (by decide)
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

/-- **The lower bounds for the counts of 5 (`i = 1`) and 7 (`i = 3`).** -/
theorem count_ge {i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3) : ∃ Q, ∀ N, Nat.primeCounting (C N 3) ≤ C N (4 + i) + Q := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := H.third
  set Q := Q₀ + 7 with hQ
  refine ⟨Q, fun N => ?_⟩
  set Qs := (Nat.primesLE (C N 3)).filter (fun q => Q ≤ q) with hQs
  have hfirst : ∀ q ∈ Qs, ∃ s, A s = q * 2 ∧ C s (q * 2) = i ∧ C s q = 0 := by
    intro q hq
    obtain ⟨hqp, hQq⟩ := mem_filter.mp hq
    rw [Nat.mem_primesLE] at hqp
    obtain ⟨t, -, h3, h0⟩ := hQ₀ q hqp.2 (by omega)
    obtain ⟨s, hst, hs, hsi⟩ := rank_occ hi (hi3.trans h3.ge)
    exact ⟨s, hs, hsi, by have := C_mono q hst; omega⟩
  choose! s hs using hfirst
  have hmaps : ∀ q ∈ Qs, s q + 1 ∈ (range (N + 1)).filter (fun j => A j = 4 + i) := by
    intro q hqmem
    obtain ⟨hqp, hQq⟩ := mem_filter.mp hqmem
    rw [Nat.mem_primesLE] at hqp
    obtain ⟨hqU, hq⟩ := hqp
    obtain ⟨hs0, hs1, h0⟩ := hs q hqmem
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
  have : ((range (N + 1)).filter (fun j => A j = 4 + i)).card = C N (4 + i) := rfl
  omega

/-- For large `U`, the counts of 3, 4, 5 and 7 are more than twice the count of `e`. -/
theorem gap_five (K : ℕ) : ∃ U₀, ∀ N, U₀ ≤ C N 3 →
    2 * C N e + K < C N 3 ∧ 2 * C N e + K < C N 4 ∧ 2 * C N e + K < C N 5 ∧ 2 * C N e + K < C N 7 := by
  obtain ⟨P, hP⟩ := pairs_le_five H
  obtain ⟨Q₁, hQ₁⟩ := count_ge H (i := 1) le_rfl (by norm_num)
  obtain ⟨Q₃, hQ₃⟩ := count_ge H (i := 3) (by norm_num) le_rfl
  obtain ⟨U₀, hU₀⟩ := slow_end_five P (Q₁ + Q₃ + 1) 13 (K + 4)
  refine ⟨U₀, fun N hN => ?_⟩
  by_contra hcon
  set L := min (min (C N 3) (min (C N 4) (C N 5))) (min (C N 7 - 2) (C N e - 2)) with hL
  set m := Nat.primeCounting L with hm
  have hq₁ : Nat.primeCounting (C N 3) ≤ C N 5 + Q₁ := hQ₁ N
  have hq₃ : Nat.primeCounting (C N 3) ≤ C N 7 + Q₃ := hQ₃ N
  have h7 : (m - P) * (m - P - 1) ≤ 2 * (C N 3 + C N 4 + C N 5 + W N) := by
    set B := ((Nat.primesLE L).filter (fun p => P ≤ p)).card with hB
    have hmB : m - P ≤ B := by have := pi_le_filter L P; omega
    calc (m - P) * (m - P - 1) ≤ B * (B - 1) := Nat.mul_le_mul hmB (by omega)
      _ = 2 * B.choose 2 := two_choose B
      _ ≤ 2 * (C N 3 + C N 4 + C N 5 + W N) := Nat.mul_le_mul_left 2 (hP N)
  have := hU₀ (C N 3) (C N 4) (C N 5) (C N 7) (W N) L m (le_G (by omega) (by omega))
    (le_G (by omega) (by omega)) (le_G (by omega) (clock_UZ N))
    (le_G (by omega) (clock_V N)) (le_G (by omega) (clock_Z N)) (W_le N) (le_G (by omega) (by omega)) h7
    (by omega)
  omega

/-- **A slow fifth emitter is impossible.** -/
theorem no_slow_fifth : False := by
  obtain ⟨M, hM⟩ := H.emits
  obtain ⟨b, T, hT⟩ := H.clocked
  obtain ⟨P, hP⟩ := H.five
  obtain ⟨Q, hQ⟩ := H.late
  obtain ⟨U₀, hU₀⟩ := gap_five H (2 * b + 2)
  obtain ⟨M₇, hM₇⟩ := delivery_of H.emits_seven H.clocked_seven
  obtain ⟨q, hqb, hq⟩ := Nat.exists_infinite_primes (M + M₇ + T + P + Q + sA (U₀ + 3) + 10)
  obtain ⟨t, ht, ht1⟩ := hM q (by omega)
  have hl := pos_ge ht1
  have hqb' := hT t (by omega) ht
  have hU : U₀ ≤ C t 3 := by
    have h1 := C_three_sA (show 3 ≤ U₀ + 3 by omega)
    have := C_mono 3 (show sA (U₀ + 3) ≤ t by omega)
    omega
  obtain ⟨g3, g4, g5, g7⟩ := hU₀ t hU
  have h4 := hP q hq (by omega) (t + 1)
  -- each of 3, 4, 5, 7 delivers `2q` before `t`
  have early : ∀ d s, A d = A s → A (d + 1) = q * 2 → A (s + 1) = q * 2 → 1 ≤ d → 1 ≤ s → s + 2 ≤ t →
      C (d + 1) q < 5 := fun d s h1 h2 h3 hd hs' hst => by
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
  rcases hd with rfl | rfl | rfl | rfl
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
  · obtain ⟨u, hu, hu1, hut⟩ := hM₇ (q * 2) (by omega)
    have := early s u (hs.trans hu.symm) hs1 hu1 (pos _ (by omega)) (pos _ (by omega)) (hut t (by omega))
    omega

end fifth

end FactorCounting.Slow
