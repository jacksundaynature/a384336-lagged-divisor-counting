import Landing.LSixC

/-!
# 6 occurs infinitely often, stage (c′): the lower bound for the 5-clock (ANS-049 §6)

0-based. Under `h6`:
* `early_delivery`: for a fixed large prime `p₀` and every large prime `q`, some emitter delivers `q p₀` before the
  third visit `τ(q)` of `q`. Otherwise the three deliveries have ranks `≥ m` and the ranks `m, m+1, m+2` are visited
  after `τ(q)` with outputs `8 + r`, so `m ≥ 6` (11 and 13 are forbidden); then the visits of ranks 1, 4, 5 force
  the forbidden output 11.
* `Z_ge`: the first visit of `2q` comes before the first visit of `q` and outputs 5; hence
  `π(C N 3 + 2) ≤ C N 5 + Q` (ANS-049 (18)).
-/

namespace FactorCounting.Six

open Finset FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

theorem occ_strict {x d d' : ℕ} (h : d < d') (h' : A d' = x) : C d x < C d' x := by
  have := C_succ (d' - 1) x
  rw [show d' - 1 + 1 = d' by omega, if_pos h'] at this
  have := C_mono x (show d ≤ d' - 1 by omega)
  omega

/-- `τ q`: the time of the last delivery of `q`. -/
noncomputable def tau (q : ℕ) : ℕ := max (sA q) (max (sB q) (sC q)) + 1

section W3

variable (h6 : ¬ {i : ℕ | A i = 6}.Infinite)
include h6

set_option maxHeartbeats 4000000 in
theorem early_delivery : ∃ p₀ Q₀, p₀.Prime ∧ 7 ≤ p₀ ∧ p₀ < Q₀ ∧ ∀ q, q.Prime → Q₀ ≤ q →
    (sA (q * p₀) + 1 < tau q ∨ sB (q * p₀) + 1 < tau q ∨ sC (q * p₀) + 1 < tau q) := by
  obtain ⟨P₂, hP₂⟩ := C_prime_bounds h6
  obtain ⟨T6, hT6⟩ := cutoff6 h6
  obtain ⟨p₀, hp₀b, hp₀⟩ := Nat.exists_infinite_primes (P₂ + 7)
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = tau p₀ := ⟨_, rfl⟩
  refine ⟨p₀, P₂ + T6 + T₀ + p₀ + 7, hp₀, by omega, by omega, fun q hq hQq => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB, hC⟩ := hcon
  set x := q * p₀ with hx
  have hx5 : 5 ≤ x := by rw [hx]; nlinarith
  have hxq : q ≤ x := by rw [hx]; nlinarith
  -- visits of x are late
  have hlate : ∀ t, A t = x → T6 + T₀ + 4 ≤ t := by
    intro t ht; have := pos_ge ht; omega
  -- output formula at a visit of x
  have hout : ∀ t, A t = x → A (t + 1) = 5 + C t q + C t x := by
    intro t ht
    have hl := hlate t ht
    have h := succ_qp hp₀ hq (by omega) (by omega) (by omega) (by omega) (show A t = q * p₀ by rw [ht])
    rw [← hx] at h
    have hp3 : C t p₀ = 3 := (hP₂ p₀ t hp₀ (by omega)).2.2.1 (by unfold tau at hT₀; omega)
    omega
  -- the three deliveries and their ranks
  obtain ⟨d1, d2, d3⟩ := deliveries_distinct hx5
  have eA := (sA_spec (show 3 ≤ x by omega)).2
  have eB := (sB_spec hx5).2
  have eC := (sC_spec (show 3 ≤ x by omega)).2
  set a := sA x + 1
  set b := sB x + 1
  set c := sC x + 1
  set n := a + b + c
  set m := min (C a x) (min (C b x) (C c x)) with hm
  have hm1 : 1 ≤ m := by
    have := C_pos eA; have := C_pos eB; have := C_pos eC; omega
  -- the three ranks are distinct, so the largest is ≥ m + 2
  have hab' : C a x ≠ C b x := by
    rcases lt_or_gt_of_ne d1 with h | h
    · exact (occ_strict h eB).ne
    · exact (occ_strict h eA).ne'
  have hac' : C a x ≠ C c x := by
    rcases lt_or_gt_of_ne d2 with h | h
    · exact (occ_strict h eC).ne
    · exact (occ_strict h eA).ne'
  have hbc' : C b x ≠ C c x := by
    rcases lt_or_gt_of_ne d3 with h | h
    · exact (occ_strict h eC).ne
    · exact (occ_strict h eB).ne'
  have hCn : m + 2 ≤ C n x := by
    have := C_mono x (show a ≤ n by omega)
    have := C_mono x (show b ≤ n by omega)
    have := C_mono x (show c ≤ n by omega)
    omega
  -- a visit of rank r ≥ m comes after dm, where q is complete
  have hafter : ∀ r, m ≤ r → r ≤ C n x → ∃ t, A t = x ∧ C t x = r ∧ C t q = 3 := by
    intro r hr hrn
    obtain ⟨t, -, ht, hct⟩ := rank_occ (by omega) hrn
    refine ⟨t, ht, hct, ?_⟩
    have htd : tau q ≤ t := by
      by_contra hlt; push Not at hlt
      have ha := occ_strict (show t < a by omega) eA
      have hb := occ_strict (show t < b by omega) eB
      have hc := occ_strict (show t < c by omega) eC
      omega
    exact (hP₂ q t hq (by omega)).2.2.1 (by unfold tau at htd; omega)
  have hforb : ∀ t, A t = x → A (t + 1) ≠ 6 ∧ A (t + 1) ≠ 7 ∧ A (t + 1) ≠ 11 ∧ A (t + 1) ≠ 13 :=
    fun t ht => hT6 (t + 1) (by have := hlate t ht; omega)
  have hm6 : 6 ≤ m := by
    obtain ⟨t0, ht0, hc0, hq0⟩ := hafter m le_rfl (by omega)
    obtain ⟨t1, ht1, hc1, hq1⟩ := hafter (m + 1) (by omega) (by omega)
    obtain ⟨t2, ht2, hc2, hq2⟩ := hafter (m + 2) (by omega) hCn
    have o0 := hout t0 ht0; have o1 := hout t1 ht1; have o2 := hout t2 ht2
    have f0 := hforb t0 ht0; have f1 := hforb t1 ht1; have f2 := hforb t2 ht2
    omega
  -- the visits of ranks 1, 4, 5
  obtain ⟨t₁, -, ht₁, hc₁⟩ := rank_occ (show 1 ≤ 1 by norm_num) (show 1 ≤ C n x by omega)
  obtain ⟨t₄, -, ht₄, hc₄⟩ := rank_occ (show 1 ≤ 4 by norm_num) (show 4 ≤ C n x by omega)
  obtain ⟨t₅, -, ht₅, hc₅⟩ := rank_occ (show 1 ≤ 5 by norm_num) (show 5 ≤ C n x by omega)
  have h14 : t₁ < t₄ := le_time_of_C_lt (x := x) (by omega)
  have h45 : t₄ < t₅ := le_time_of_C_lt (x := x) (by omega)
  have m14 := C_mono q h14.le
  have m45 := C_mono q h45.le
  have b5 := (hP₂ q t₅ hq (by omega)).1
  have o1 := hout t₁ ht₁; have o4 := hout t₄ ht₄; have o5 := hout t₅ ht₅
  have f1 := hforb t₁ ht₁; have f4 := hforb t₄ ht₄; have f5 := hforb t₅ ht₅
  omega

/-- **The lower bound for the 5-clock** (ANS-049 (18)). -/
theorem Z_ge : ∃ Q, ∀ N, Nat.primeCounting (C N 3 + 2) ≤ C N 5 + Q := by
  classical
  obtain ⟨p₀, Q₀, hp₀, hp₀7, hpQ, hE⟩ := early_delivery h6
  obtain ⟨P₂, hP₂⟩ := C_prime_bounds h6
  obtain ⟨T6, hT6⟩ := cutoff6 h6
  set Q := Q₀ + P₂ + T6 + 7 with hQ
  refine ⟨Q, fun N => ?_⟩
  set Qs := (Nat.primesLE (C N 3 + 2)).filter (fun q => Q ≤ q) with hQs
  -- first visits of 2q
  have hfirst : ∀ q ∈ Qs, ∃ t, A t = q * 2 ∧ C t (q * 2) = 1 := by
    intro q hq
    have hq7 : 7 ≤ q := by have := (mem_filter.mp hq).2; omega
    obtain ⟨t, -, ht, hct⟩ := rank_occ le_rfl (C_pos (sA_spec (show 3 ≤ q * 2 by omega)).2)
    exact ⟨t, ht, hct⟩
  choose! S hS using hfirst
  have hmaps : ∀ q ∈ Qs, S q + 1 ∈ (range (N + 1)).filter (fun j => A j = 5) := by
    intro q hqmem
    obtain ⟨hqp, hQq⟩ := mem_filter.mp hqmem
    rw [Nat.mem_primesLE] at hqp
    obtain ⟨hqU, hq⟩ := hqp
    obtain ⟨hs, hs1⟩ := hS q hqmem
    have hlate : T6 + 4 ≤ S q := by have := pos_ge hs; omega
    -- a visit of 2q before tau q
    obtain ⟨e, he, heτ⟩ : ∃ e, A e = q * 2 ∧ e < tau q := by
      rcases hE q hq (by omega) with h | h | h
      · refine ⟨sA (q * 2) + 1, (sA_spec (by omega)).2, ?_⟩
        have := sA_lt (show 3 ≤ q * 2 by omega) (show q * 2 < q * p₀ by nlinarith); omega
      · refine ⟨sB (q * 2) + 1, (sB_spec (by omega)).2, ?_⟩
        have := sB_lt (show 5 ≤ q * 2 by omega) (show q * 2 < q * p₀ by nlinarith); omega
      · refine ⟨sC (q * 2) + 1, (sC_spec (by omega)).2, ?_⟩
        have := sC_lt (show 3 ≤ q * 2 by omega) (show q * 2 < q * p₀ by nlinarith); omega
    have hSe : S q ≤ e := by
      by_contra hlt; push Not at hlt
      have := occ_strict hlt hs
      have := C_pos he
      omega
    have hc2 : C (S q) q ≤ 2 := (hP₂ q (S q) hq (by omega)).2.1 (by unfold tau at heτ; omega)
    have hsucc := succ_q2 hq (by omega) (by omega) hs
    have hf := hT6 (S q + 1) (by omega)
    have hc0 : C (S q) q = 0 := by omega
    have h5 : A (S q + 1) = 5 := by omega
    -- before the first visit of q, hence before its delivery by 3
    have hbefore : S q < sA q + 1 := by
      by_contra hge; push Not at hge
      have := C_pos (sA_spec (show 3 ≤ q by omega)).2
      have := C_mono q hge
      omega
    have hne : S q + 1 ≠ sA q + 1 := by
      intro h; have := (sA_spec (show 3 ≤ q by omega)).2; rw [← h, h5] at this; omega
    have hsA : sA q ≤ N := sA_le_of_C (show 3 ≤ q by omega) (by omega)
    simp only [mem_filter, mem_range]
    exact ⟨by omega, h5⟩
  have hinj : Set.InjOn (fun q => S q + 1) (Qs : Set ℕ) := by
    intro q hq q' hq' he
    simp only at he
    have e1 := (hS q hq).1
    have e2 := (hS q' hq').1
    rw [show S q = S q' by omega] at e1
    rw [e1] at e2
    omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  have hpi : Nat.primeCounting (C N 3 + 2) ≤ Qs.card + Q := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have := card_filter_add_card_filter_not (s := Nat.primesLE (C N 3 + 2)) (fun q => Q ≤ q)
    have h2 : ((Nat.primesLE (C N 3 + 2)).filter (fun q => ¬ Q ≤ q)).card ≤ Q := by
      have : (Nat.primesLE (C N 3 + 2)).filter (fun q => ¬ Q ≤ q) ⊆ range Q := by
        intro q hq; simp only [mem_filter] at hq; exact mem_range.mpr (by omega)
      exact (card_le_card this).trans (by simp)
    rw [hQs]; omega
  have : ((range (N + 1)).filter (fun j => A j = 5)).card = C N 5 := rfl
  omega

end W3

end FactorCounting.Six
