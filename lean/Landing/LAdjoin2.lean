import Landing.LAdjoin

/-!
# The visit-count table of `pq` (ANS-027A Lemma 2 + Theorem 4) and the timing of `A(pq)` (ANS-029B (4), (5))

Under `h5 : ¬ {i | A i = 5}.Infinite` (0-based `A`, inclusive counts `C`):

* `pq_le_six`: for large primes `p < q`, `pq` is visited at most 6 times (a 7th visit would force a forbidden output).
* `pq_two_or_six`: for large primes `p < q`, the count of `pq` is eventually 2 or eventually 6
  (ANS-027A Lemma 2 together with Theorem 4, pq part).
* `A_pq_before_B`: `sA (q*p) < sB q`, i.e. 3 delivers `pq` before 4 delivers the larger prime `q` (ANS-029B (4)).
* `pq_closed_iff`: the count of `pq` is eventually 2 iff `sB p < sA (q*p)` (ANS-029B (5)).
* `V_le_sqrt_U`: once `V = C n 4` is large, `2·⌊V/4⌋² ≤ U + 2` (ANS-029B (8), upper half: `V ≤ C√U`).

Not formalized here: the table of `p²` (μ(p²) ∈ {2, 4, 5}), the count O(Y^{1/4}) of nonclosed rough semiprimes
(ANS-029B (9)), and the assembly of ANS-033A Proposition 1.
-/

namespace FactorCounting.Adjoin

open Finset FactorCounting.Lag

local notation3 "A" => OMA.S_oeis_a384336.a

/-- Ranks are increasing in time. -/
theorem rank_lt {v i j t t' : ℕ} (h : C t v = i) (h' : C t' v = j) (hij : i < j) : t < t' := by
  by_contra hle
  push Not at hle
  have := C_mono v hle
  omega

/-- A bounded monotone count is eventually constant. -/
theorem C_eventually_const (v B : ℕ) (hB : ∀ n, C n v ≤ B) : ∃ n, ∀ m, n ≤ m → C m v = C n v := by
  classical
  have hex : ∃ k, k ≤ B ∧ ∃ n, C n v = k := ⟨C 0 v, hB 0, 0, rfl⟩
  set k := Nat.findGreatest (fun k => ∃ n, C n v = k) B with hk
  have hspec : ∃ n, C n v = k := by
    obtain ⟨k0, hk0B, hk0⟩ := hex
    exact Nat.findGreatest_spec (P := fun k => ∃ n, C n v = k) hk0B hk0
  obtain ⟨n, hn⟩ := hspec
  refine ⟨n, fun m hm => ?_⟩
  have h1 := C_mono v hm
  have h2 : C m v ≤ k := Nat.le_findGreatest (hB m) ⟨m, rfl⟩
  omega

section W2d

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

/-- **pq has at most six visits** (large primes `p < q`). -/
theorem pq_le_six : ∃ P, ∀ p q, p.Prime → q.Prime → P ≤ p → p < q → ∀ n, C n (q * p) ≤ 6 := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  refine ⟨P + T + 5, fun p q hp hq hpb hpq n => ?_⟩
  by_contra hn
  push Not at hn
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hv : ∀ j, 1 ≤ j → j ≤ 7 → ∃ t, A t = q * p ∧ C t (q * p) = j ∧
      A (t + 1) = 2 + C t p + C t q + j ∧ ¬ Forb (A (t + 1)) := by
    intro j hj1 hj7
    obtain ⟨t, -, ht, hCt⟩ := rank_occ hj1 (show j ≤ C n (q * p) by omega)
    have hl := late ht
    refine ⟨t, ht, hCt, ?_, hT _ (by omega)⟩
    rw [succ_qp hp hq (by omega) (by omega) (by omega) (by omega) ht, hCt]
  obtain ⟨t1, a1, c1, o1, f1⟩ := hv 1 (by norm_num) (by norm_num)
  obtain ⟨t2, a2, c2, o2, f2⟩ := hv 2 (by norm_num) (by norm_num)
  obtain ⟨t3, a3, c3, o3, f3⟩ := hv 3 (by norm_num) (by norm_num)
  obtain ⟨t4, a4, c4, o4, f4⟩ := hv 4 (by norm_num) (by norm_num)
  obtain ⟨t5, a5, c5, o5, f5⟩ := hv 5 (by norm_num) (by norm_num)
  obtain ⟨t6, a6, c6, o6, f6⟩ := hv 6 (by norm_num) (by norm_num)
  obtain ⟨t7, a7, c7, o7, f7⟩ := hv 7 (by norm_num) (by norm_num)
  have l12 := rank_lt c1 c2 (by norm_num)
  have l23 := rank_lt c2 c3 (by norm_num)
  have l34 := rank_lt c3 c4 (by norm_num)
  have l45 := rank_lt c4 c5 (by norm_num)
  have l56 := rank_lt c5 c6 (by norm_num)
  have l67 := rank_lt c6 c7 (by norm_num)
  have m1 := C_mono p l12.le; have m1' := C_mono q l12.le
  have m2 := C_mono p l23.le; have m2' := C_mono q l23.le
  have m3 := C_mono p l34.le; have m3' := C_mono q l34.le
  have m4 := C_mono p l45.le; have m4' := C_mono q l45.le
  have m5 := C_mono p l56.le; have m5' := C_mono q l56.le
  have m6 := C_mono p l67.le; have m6' := C_mono q l67.le
  have b1 := hP p hp (by omega) t7
  have b2 := hP q hq (by omega) t7
  unfold Forb at f1 f2 f3 f4 f5 f6 f7
  omega

omit h5 in
/-- The last visit of a value with eventually constant count `μ` comes after any of its visits. -/
theorem last_visit_after {v μ n b : ℕ} (hn : ∀ m, n ≤ m → C m v = μ) (hb : A b = v) (hμ : 1 ≤ μ) :
    ∃ t, b ≤ t ∧ A t = v ∧ C t v = μ := by
  have hCn := hn (n + b) (by omega)
  obtain ⟨t, htn, ht, hCt⟩ := rank_occ hμ (show μ ≤ C (n + b) v by omega)
  refine ⟨t, ?_, ht, hCt⟩
  by_contra hlt
  push Not at hlt
  have h1 := C_pos hb
  have h2 : C t v + 1 ≤ C b v := by
    have hs : C (b - 1) v + 1 = C b v := by
      have := C_succ (b - 1) v
      rw [show b - 1 + 1 = b by omega, if_pos hb] at this
      omega
    have := C_mono v (show t ≤ b - 1 by omega)
    omega
  have := C_mono v (show b ≤ n + b by omega)
  omega

set_option maxHeartbeats 4000000 in
/-- **ANS-027A Lemma 2 + Theorem 4 (pq part): the count of `pq` is eventually 2 or eventually 6.** -/
theorem pq_two_or_six : ∃ P, ∀ p q, p.Prime → q.Prime → P ≤ p → p < q →
    ∃ n, ∀ m, n ≤ m → (C m (q * p) = 2 ∨ C m (q * p) = 6) := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  obtain ⟨P₆, hP₆⟩ := pq_le_six h5
  obtain ⟨P₃, hP₃⟩ := mu_pq_ne3 h5
  obtain ⟨Q₁, hQ₁⟩ := sep h5 1 le_rfl
  refine ⟨P + T + P₆ + P₃ + Q₁ + 5, fun p q hp hq hpb hpq => ?_⟩
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hx5 : 5 ≤ q * p := by omega
  obtain ⟨n, hn⟩ := C_eventually_const (q * p) 6 (hP₆ p q hp hq (by omega) hpq)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = C n (q * p) := ⟨_, rfl⟩
  have hconst : ∀ m, n ≤ m → C m (q * p) = μ := fun m hm => by rw [hμ]; exact hn m hm
  -- the two deliveries
  have hAx := sA_spec (show 3 ≤ q * p by omega)
  have hBx := sB_spec hx5
  have hsep := hQ₁ (q * p) (by omega)
  rw [one_mul] at hsep
  have h2 : 2 ≤ μ := by
    have := C_two (show sA (q * p) + 1 < sB (q * p) + 1 by omega) hAx.2 hBx.2
    have := hconst (n + sB (q * p) + 1) (by omega)
    have := C_mono (q * p) (show sB (q * p) + 1 ≤ n + sB (q * p) + 1 by omega)
    omega
  -- the last visit comes after the delivery by 4, where both primes are complete
  obtain ⟨t, hbt, ht, hCt⟩ := last_visit_after hconst hBx.2 (by omega)
  have hpB := sB_spec (show 5 ≤ p by omega)
  have hqB := sB_spec (show 5 ≤ q by omega)
  have hpA := sA_spec (show 3 ≤ p by omega)
  have hqA := sA_spec (show 3 ≤ q by omega)
  have o1 : sB p < sB (q * p) := sB_lt (by omega) (by nlinarith)
  have o2 : sB q < sB (q * p) := sB_lt (by omega) (by nlinarith)
  have o3 : sA p < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have o4 : sA q < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have cp : 2 ≤ C t p := by
    rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ p by omega)) with h | h
    · exact le_trans (C_two h hpA.2 hpB.2) (C_mono p (by omega))
    · exact le_trans (C_two h hpB.2 hpA.2) (C_mono p (by omega))
  have cq : 2 ≤ C t q := by
    rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ q by omega)) with h | h
    · exact le_trans (C_two h hqA.2 hqB.2) (C_mono q (by omega))
    · exact le_trans (C_two h hqB.2 hqA.2) (C_mono q (by omega))
  have bp := hP p hp (by omega) t
  have bq := hP q hq (by omega) t
  have hl := late ht
  have hout := succ_qp hp hq (by omega) (by omega) (by omega) (by omega) ht
  have hF := hT (t + 1) (by omega)
  unfold Forb at hF
  have hμ6 := hP₆ p q hp hq (by omega) hpq n
  rw [← hμ] at hμ6
  have hne3 := hP₃ p q hp hq (by omega) hpq
  have h3 : μ ≠ 3 := fun h => hne3 ⟨n, fun m hm => by rw [hconst m hm, h]⟩
  refine ⟨n, fun m hm => ?_⟩
  rw [hconst m hm]
  omega

omit h5 in
theorem rank_eq {v t t' : ℕ} (h : C t v = C t' v) (ht : A t = v) (ht' : A t' = v) : t = t' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have hs : C (t' - 1) v + 1 = C t' v := by
      have := C_succ (t' - 1) v
      rw [show t' - 1 + 1 = t' by omega, if_pos ht'] at this
      omega
    have := C_mono v (show t ≤ t' - 1 by omega)
    omega
  · have hs : C (t - 1) v + 1 = C t v := by
      have := C_succ (t - 1) v
      rw [show t - 1 + 1 = t by omega, if_pos ht] at this
      omega
    have := C_mono v (show t' ≤ t - 1 by omega)
    omega

/-- Common setting: large primes `p < q` and the value `pq`. -/
theorem pq_setting : ∃ P, ∀ p q, p.Prime → q.Prime → P ≤ p → p < q →
    (∀ n, C n p ≤ 2) ∧ (∀ n, C n q ≤ 2) ∧ (∀ t, q * p ≤ t + 2 → ¬ Forb (A (t + 1))) ∧
    sA (q * p) < sB (q * p) ∧ (∃ n, ∀ m, n ≤ m → (C m (q * p) = 2 ∨ C m (q * p) = 6)) ∧
    (∀ t, A t = q * p → A (t + 1) = 2 + C t p + C t q + C t (q * p)) := by
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨T, hT⟩ := cutoff h5
  obtain ⟨P₂, hP₂⟩ := pq_two_or_six h5
  obtain ⟨Q₁, hQ₁⟩ := sep h5 1 le_rfl
  refine ⟨P + T + P₂ + Q₁ + 5, fun p q hp hq hpb hpq => ?_⟩
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hsep := hQ₁ (q * p) (by omega)
  rw [one_mul] at hsep
  refine ⟨hP p hp (by omega), hP q hq (by omega), fun t ht => hT (t + 1) (by omega), hsep,
    hP₂ p q hp hq (by omega) hpq, fun t ht => ?_⟩
  have := late ht
  exact succ_qp hp hq (by omega) (by omega) (by omega) (by omega) ht

/-- **ANS-029B (4)**: for large primes `p < q`, 3 delivers `pq` before 4 delivers `q`. -/
theorem A_pq_before_B : ∃ P, ∀ p q, p.Prime → q.Prime → P ≤ p → p < q → sA (q * p) < sB q := by
  classical
  obtain ⟨P, hP⟩ := pq_setting h5
  refine ⟨P + 5, fun p q hp hq hpb hpq => ?_⟩
  obtain ⟨bp, bq, hF, hsep, ⟨n, hn⟩, hform⟩ := hP p q hp hq (by omega) hpq
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  by_contra hge
  push Not at hge
  have hAx := sA_spec (show 3 ≤ q * p by omega)
  have hBx := sB_spec (show 5 ≤ q * p by omega)
  have hpB := sB_spec (show 5 ≤ p by omega)
  have hqB := sB_spec (show 5 ≤ q by omega)
  have hpA := sA_spec (show 3 ≤ p by omega)
  have hqA := sA_spec (show 3 ≤ q by omega)
  have o1 : sB p < sB q := sB_lt (by omega) hpq
  have o3 : sA p < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have o4 : sA q < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have hne : sB q ≠ sA (q * p) := by intro h; have := hqB.1; rw [h, hAx.1] at this; omega
  set a := sA (q * p) + 1 with ha
  have cp : 2 ≤ C a p := by
    rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ p by omega)) with h | h
    · exact le_trans (C_two h hpA.2 hpB.2) (C_mono p (by omega))
    · exact le_trans (C_two h hpB.2 hpA.2) (C_mono p (by omega))
  have cq : 2 ≤ C a q := by
    rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ q by omega)) with h | h
    · exact le_trans (C_two h hqA.2 hqB.2) (C_mono q (by omega))
    · exact le_trans (C_two h hqB.2 hqA.2) (C_mono q (by omega))
  have e1 := hform a hAx.2
  have f1 := hF a (by have := late hAx.2; omega)
  have b1 := bp a
  have b2 := bq a
  have hj := C_pos hAx.2
  unfold Forb at f1
  -- the visit by 4 comes later, so the count of pq exceeds C a (pq)
  have hab : a < sB (q * p) + 1 := by omega
  have hC2 := C_two hab hAx.2 hBx.2
  have hmore : C a (q * p) + 1 ≤ C (sB (q * p) + 1) (q * p) := by
    have hs : C (sB (q * p)) (q * p) + 1 = C (sB (q * p) + 1) (q * p) := by
      have := C_succ (sB (q * p)) (q * p); rw [if_pos hBx.2] at this; omega
    have := C_mono (q * p) (show a ≤ sB (q * p) by omega)
    omega
  have hlate := hn (n + sB (q * p) + 1) (by omega)
  have := C_mono (q * p) (show sB (q * p) + 1 ≤ n + sB (q * p) + 1 by omega)
  rcases hlate with h2 | h6
  · omega
  · -- six visits: the fourth comes after a and outputs 10
    obtain ⟨t4, -, ht4, hC4⟩ := rank_occ (show 1 ≤ 4 by norm_num) (show 4 ≤ C (n + sB (q * p) + 1) (q * p) by omega)
    have hj4 : C a (q * p) < 4 := by omega
    have hat4 := rank_lt (rfl : C a (q * p) = C a (q * p)) hC4 hj4
    have e4 := hform t4 ht4
    have f4 := hF t4 (by have := late ht4; omega)
    have := C_mono p hat4.le; have := C_mono q hat4.le
    have := bp t4; have := bq t4
    unfold Forb at f4
    omega

set_option maxHeartbeats 4000000 in
/-- **ANS-029B (5)**: for large primes `p < q`, `pq` is closed (count eventually 2) iff 4 delivers `p` before
3 delivers `pq`. -/
theorem pq_closed_iff : ∃ P, ∀ p q, p.Prime → q.Prime → P ≤ p → p < q →
    ((∃ n, ∀ m, n ≤ m → C m (q * p) = 2) ↔ sB p < sA (q * p)) := by
  classical
  obtain ⟨P, hP⟩ := pq_setting h5
  obtain ⟨P', hP'⟩ := A_pq_before_B h5
  obtain ⟨P₀, hP₀⟩ := primes_le_two h5
  refine ⟨P + P' + P₀ + 5, fun p q hp hq hpb hpq => ?_⟩
  obtain ⟨bp, bq, hF, hsep, ⟨n, hn⟩, hform⟩ := hP p q hp hq (by omega) hpq
  have h4 := hP' p q hp hq (by omega) hpq
  have hqp : q ≤ q * p := Nat.le_mul_of_pos_right q (by omega)
  have hAx := sA_spec (show 3 ≤ q * p by omega)
  have hBx := sB_spec (show 5 ≤ q * p by omega)
  have hpA := sA_spec (show 3 ≤ p by omega)
  have hqA := sA_spec (show 3 ≤ q by omega)
  have hpB := sB_spec (show 5 ≤ p by omega)
  have o3 : sA p < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have o4 : sA q < sA (q * p) := sA_lt (by omega) (by nlinarith)
  have hqB := sB_spec (show 5 ≤ q by omega)
  have o1 : sB p < sB (q * p) := sB_lt (by omega) (by nlinarith)
  have o2 : sB q < sB (q * p) := sB_lt (by omega) (by nlinarith)
  set a := sA (q * p) + 1 with ha
  have cpa : 1 ≤ C a p := le_trans (C_pos hpA.2) (C_mono p (by omega))
  have cqa : 1 ≤ C a q := le_trans (C_pos hqA.2) (C_mono q (by omega))
  have cq1 : C a q ≤ 1 := C_le_one_before hP₀ hq (by omega) (by omega) (by omega)
  have e1 := hform a hAx.2
  have f1 := hF a (by have := late hAx.2; omega)
  have b1 := bp a
  unfold Forb at f1
  have hj := C_pos hAx.2
  have hab : a < sB (q * p) + 1 := by omega
  have hmore : C a (q * p) + 1 ≤ C (sB (q * p) + 1) (q * p) := by
    have hs : C (sB (q * p)) (q * p) + 1 = C (sB (q * p) + 1) (q * p) := by
      have := C_succ (sB (q * p)) (q * p); rw [if_pos hBx.2] at this; omega
    have := C_mono (q * p) (show a ≤ sB (q * p) by omega)
    omega
  have hlate := hn (n + sB (q * p) + 1) (by omega)
  have hmono := C_mono (q * p) (show sB (q * p) + 1 ≤ n + sB (q * p) + 1 by omega)
  -- C a p = 2 iff sB p < sA (pq)
  have hcp : C a p = 2 ↔ sB p < sA (q * p) := by
    constructor
    · intro h
      by_contra hge
      push Not at hge
      have hsub : (range (a + 1)).filter (fun j => A j = p) ⊆ {sA p + 1} := by
        intro j hj
        simp only [mem_filter, mem_range] at hj
        rcases occ_prime hP₀ hp (by omega) (by omega) hj.2 with h' | h'
        · simp [h']
        · have : sB p ≠ sA (q * p) := by
            intro he; have := hpB.1; rw [he, hAx.1] at this; omega
          omega
      have := card_le_card hsub
      simp only [card_singleton] at this
      unfold C at h
      omega
    · intro h
      have := bp a
      have h2 : 2 ≤ C a p := by
        rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ p by omega)) with h' | h'
        · exact le_trans (C_two h' hpA.2 hpB.2) (C_mono p (by omega))
        · exact le_trans (C_two h' hpB.2 hpA.2) (C_mono p (by omega))
      omega
  rw [← hcp]
  constructor
  · rintro ⟨n', hn'⟩
    have hc2 := hn' (n' + sB (q * p) + 1) (by omega)
    have := C_mono (q * p) (show sB (q * p) + 1 ≤ n' + sB (q * p) + 1 by omega)
    -- two visits: a is the first, so it outputs 3 + C(p) + C(q), which must be 6
    omega
  · intro hcp2
    refine ⟨n, fun m hm => ?_⟩
    rcases hn m hm with h2 | h6
    · exact h2
    · exfalso
      -- six visits: the array is forced to be (0,0,1,2,2,4), which has no entry 3 at the A-visit
      have hm6 : 6 ≤ C (m + sB (q * p) + 1) (q * p) := by
        have := C_mono (q * p) (show m ≤ m + sB (q * p) + 1 by omega)
        omega
      have hv : ∀ j, 1 ≤ j → j ≤ 6 → ∃ t, A t = q * p ∧ C t (q * p) = j := by
        intro j hj1 hj6
        obtain ⟨t, -, ht, hCt⟩ := rank_occ hj1 (show j ≤ C (m + sB (q * p) + 1) (q * p) by omega)
        exact ⟨t, ht, hCt⟩
      obtain ⟨t1, a1, c1⟩ := hv 1 (by norm_num) (by norm_num)
      obtain ⟨t2, a2, c2⟩ := hv 2 (by norm_num) (by norm_num)
      obtain ⟨t3, a3, c3⟩ := hv 3 (by norm_num) (by norm_num)
      obtain ⟨t4, a4, c4⟩ := hv 4 (by norm_num) (by norm_num)
      obtain ⟨t5, a5, c5⟩ := hv 5 (by norm_num) (by norm_num)
      obtain ⟨t6, a6, c6⟩ := hv 6 (by norm_num) (by norm_num)
      have l12 := rank_lt c1 c2 (by norm_num)
      have l23 := rank_lt c2 c3 (by norm_num)
      have l34 := rank_lt c3 c4 (by norm_num)
      have l45 := rank_lt c4 c5 (by norm_num)
      have l56 := rank_lt c5 c6 (by norm_num)
      -- the sixth visit is at or after the delivery by 4, where both primes are complete
      have hcount : ∀ t, sB (q * p) + 1 ≤ t → C t p = 2 ∧ C t q = 2 := by
        intro t ht
        have hq2 : 2 ≤ C t q := by
          rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ q by omega)) with h' | h'
          · exact le_trans (C_two h' hqA.2 hqB.2) (C_mono q (by omega))
          · exact le_trans (C_two h' hqB.2 hqA.2) (C_mono q (by omega))
        have hp2 : 2 ≤ C t p := by
          rcases Nat.lt_or_gt_of_ne (sA_ne_sB (show 5 ≤ p by omega)) with h' | h'
          · exact le_trans (C_two h' hpA.2 hpB.2) (C_mono p (by omega))
          · exact le_trans (C_two h' hpB.2 hpA.2) (C_mono p (by omega))
        exact ⟨by have := bp t; omega, by have := bq t; omega⟩
      have h6B : sB (q * p) + 1 ≤ t6 := by
        by_contra hlt
        push Not at hlt
        have := C_mono (q * p) (show sB (q * p) + 1 ≤ m + sB (q * p) + 1 by omega)
        have hle6 : C (sB (q * p) + 1) (q * p) ≤ 6 := by
          rcases hn (m + sB (q * p) + 1) (by omega) with h | h <;> omega
        have hs : C (sB (q * p)) (q * p) + 1 = C (sB (q * p) + 1) (q * p) := by
          have := C_succ (sB (q * p)) (q * p); rw [if_pos hBx.2] at this; omega
        have := C_mono (q * p) (show t6 ≤ sB (q * p) by omega)
        omega
      obtain ⟨c6p, c6q⟩ := hcount t6 h6B
      -- a is one of the six visits
      have hja : C a (q * p) ≤ 5 := by omega
      have mp1 := C_mono p l12.le; have mq1 := C_mono q l12.le
      have mp2 := C_mono p l23.le; have mq2 := C_mono q l23.le
      have mp3 := C_mono p l34.le; have mq3 := C_mono q l34.le
      have mp4 := C_mono p l45.le; have mq4 := C_mono q l45.le
      have mp5 := C_mono p l56.le; have mq5 := C_mono q l56.le
      have e1' := hform t1 a1; have e2' := hform t2 a2; have e3' := hform t3 a3
      have e4' := hform t4 a4; have e5' := hform t5 a5; have e6' := hform t6 a6
      have F1 := hF t1 (le_trans (late a1) (Nat.le_succ _)); have F2 := hF t2 (le_trans (late a2) (Nat.le_succ _))
      have F3 := hF t3 (le_trans (late a3) (Nat.le_succ _)); have F4 := hF t4 (le_trans (late a4) (Nat.le_succ _))
      have F5 := hF t5 (le_trans (late a5) (Nat.le_succ _)); have F6 := hF t6 (le_trans (late a6) (Nat.le_succ _))
      unfold Forb at F1 F2 F3 F4 F5 F6
      have := bp t6; have := bq t6
      -- identify a with the visit of its rank
      have key : ∀ j t, A t = q * p → C t (q * p) = j → C a (q * p) = j → C t p + C t q = C a p + C a q := by
        intro j t ht hct hca
        have := rank_eq (show C t (q * p) = C a (q * p) by omega) ht hAx.2
        rw [this]
      rcases (show C a (q * p) = 1 ∨ C a (q * p) = 2 ∨ C a (q * p) = 3 ∨ C a (q * p) = 4 ∨ C a (q * p) = 5 by omega)
        with h | h | h | h | h
      · have := key 1 t1 a1 c1 h; omega
      · have := key 2 t2 a2 c2 h; omega
      · have := key 3 t3 a3 c3 h; omega
      · have := key 4 t4 a4 c4 h; omega
      · have := key 5 t5 a5 c5 h; omega

/-- **ANS-029B (8), upper half**: `V ≤ C√U`; precisely, once `V = C n 4` is large, `2·(V/4)² ≤ U + 2`. -/
theorem V_le_sqrt_U : ∃ V₀, ∀ n, V₀ ≤ C n 4 → 2 * (C n 4 / 4) ^ 2 ≤ C n 3 + 2 := by
  obtain ⟨P, hP⟩ := A_pq_before_B h5
  refine ⟨4 * P + 8, fun n hn => ?_⟩
  set m := C n 4 / 4 with hm
  have hm1 : P + 2 ≤ m := by omega
  obtain ⟨r, hr, hmr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  obtain ⟨s, hs, hms, hs2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * m) (by omega)
  have hrs : r < s := by omega
  have hsV : s ≤ C n 4 := by omega
  have hsB : sB s ≤ n := sB_le_of_C (by omega) (by omega)
  have hA := hP r s hr hs (by omega) hrs
  have hx : 3 ≤ s * r := by nlinarith
  have h3 := C_three_sA hx
  have hle := C_mono 3 (show sA (s * r) ≤ n by omega)
  have hlt : 2 * (m * m) < s * r := by nlinarith
  rw [sq]
  generalize s * r = X at hlt h3 hx hle
  generalize m * m = Y at hlt ⊢
  omega

end W2d

end FactorCounting.Adjoin

#print axioms FactorCounting.Adjoin.pq_le_six
#print axioms FactorCounting.Adjoin.pq_two_or_six
#print axioms FactorCounting.Adjoin.A_pq_before_B
#print axioms FactorCounting.Adjoin.pq_closed_iff
#print axioms FactorCounting.Adjoin.V_le_sqrt_U
