import Landing.LReturn
import Landing.LNumA
import Landing.LNumB
import Landing.LNumC
import Landing.LNumD

/-!
# Counter events, prime inversion and the crossing estimate (note 13, §§1.4, 3, 4)

0-based (`A i = a(i+1)`), horizon `n` = positions `0..n`, `F n y = #{j ≤ n : A j ∣ y}` (the counter of `y`).

* `event_count`: every value `v < F n y` is the pre-value of exactly one event of `y`; hence for a predicate `Pv`
  with `¬ Pv 0`, `#{v < F n y : Pv v} ≤ #{1 ≤ t ≤ n : A t = y, Pv (A (t+1))} + (F n y − C n y)` (note 13, 1.4(c)).
* `prime_outputs_uncond`: a source has at most `C (n+2) 3 + 1` prime outputs up to time `n` (first visits of odd
  primes are followed by 3).
* `prime_outputs_W2` (under `h5`): a source `y ∉ {3, 4}` has at most `P'` prime outputs, `P'` independent of `n, y`.
* identities: `P_eq_sum` (`F − C = Σ_{proper d} C d`), `AN_eq_sum`, `H_eq_sum`.
-/

namespace FactorCounting.Cross

open Finset FactorCounting.Adjoin FactorCounting.Return

local notation3 "A" => OMA.S_oeis_a384336.a

theorem F_zero (y : ℕ) : Return.F 0 y = if A 0 ∣ y then 1 else 0 := by
  unfold Return.F Cs
  rw [show range (0 + 1) = {0} from rfl, filter_singleton]
  split_ifs with h <;> simp [h]

theorem F_succ (t y : ℕ) : Return.F (t + 1) y = Return.F t y + if A (t + 1) ∣ y then 1 else 0 := by
  unfold Return.F Cs
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem F_succ_le (t y : ℕ) : Return.F (t + 1) y ≤ Return.F t y + 1 := by
  rw [F_succ]; split_ifs <;> omega

/-- The first time the counter exceeds `v`: there the counter equals `v + 1` and an event happens. -/
theorem first_time {n y v : ℕ} (hv : v < Return.F n y) :
    ∃ t, t ≤ n ∧ Return.F t y = v + 1 ∧ A t ∣ y ∧ (t = 0 → v = 0) := by
  classical
  have hex : ∃ t, v < Return.F t y := ⟨n, hv⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hex := ⟨_, rfl⟩
  have hspec : v < Return.F t y := by rw [ht]; exact Nat.find_spec hex
  have htn : t ≤ n := by rw [ht]; exact Nat.find_min' hex hv
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    rw [F_zero] at hspec
    by_cases hd : A 0 ∣ y
    · rw [if_pos hd] at hspec
      exact ⟨0, htn, by rw [F_zero, if_pos hd]; omega, hd, fun _ => by omega⟩
    · rw [if_neg hd] at hspec; omega
  · have hprev : ¬ v < Return.F (t - 1) y := by
      rw [ht] at hpos ⊢; exact Nat.find_min hex (by omega)
    have hs := F_succ (t - 1) y
    rw [show t - 1 + 1 = t by omega] at hs
    refine ⟨t, htn, ?_, ?_, fun h => by omega⟩
    · split_ifs at hs <;> omega
    · by_contra hd
      rw [if_neg hd] at hs
      omega

theorem F_split (n y : ℕ) :
    ((range (n + 1)).filter (fun t => A t ∣ y ∧ A t ≠ y)).card + C n y = Return.F n y := by
  classical
  unfold Return.F Cs C
  rw [← card_union_of_disjoint]
  · congr 1
    ext t
    simp only [mem_union, mem_filter, mem_range]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, by rw [h2]⟩
    · rintro ⟨h1, h2⟩
      by_cases h : A t = y
      · right; exact ⟨h1, h⟩
      · left; exact ⟨h1, h2, h⟩
  · rw [disjoint_filter]
    intro t _ h1 h2
    exact h1.2 h2

/-- **Event count** (note 13, 1.4(c)). -/
theorem event_count (n y : ℕ) (Pv : ℕ → Prop) [DecidablePred Pv] (h0 : ¬ Pv 0) :
    ((range (Return.F n y)).filter Pv).card ≤
      ((Icc 1 n).filter (fun t => A t = y ∧ Pv (A (t + 1)))).card + (Return.F n y - C n y) := by
  classical
  have hft : ∀ v ∈ (range (Return.F n y)).filter Pv, ∃ t, t ≤ n ∧ Return.F t y = v + 1 ∧ A t ∣ y ∧ (t = 0 → v = 0) := by
    intro v hv
    simp only [mem_filter, mem_range] at hv
    exact first_time hv.1
  choose! T hT using hft
  set S1 := (Icc 1 n).filter (fun t => A t = y ∧ Pv (A (t + 1)))
  set S2 := (range (n + 1)).filter (fun t => A t ∣ y ∧ A t ≠ y)
  have hS2 : S2.card = Return.F n y - C n y := Nat.eq_sub_of_add_eq (F_split n y)
  have hmaps : ∀ v ∈ (range (Return.F n y)).filter Pv, T v ∈ S1 ∪ S2 := by
    intro v hv
    obtain ⟨htn, hFt, hd, h0'⟩ := hT v hv
    have hPv : Pv v := (mem_filter.mp hv).2
    simp only [S1, S2, mem_union, mem_filter, mem_Icc, mem_range]
    by_cases hy : A (T v) = y
    · left
      have ht1 : 1 ≤ T v := by
        by_contra h; have := h0' (by omega); rw [this] at hPv; exact h0 hPv
      have e := succ_F (T v) ht1
      rw [hy] at e
      have : A (T v + 1) = v := by omega
      exact ⟨⟨ht1, htn⟩, hy, by rw [this]; exact hPv⟩
    · right; exact ⟨by omega, hd, hy⟩
  have hinj : Set.InjOn T ((range (Return.F n y)).filter Pv : Set ℕ) := by
    intro v hv v' hv' he
    have e1 := (hT v hv).2.1
    have e2 := (hT v' hv').2.1
    rw [he] at e1; omega
  have := (card_le_card_of_injOn T hmaps hinj).trans (card_union_le S1 S2)
  omega

/-- The number of primes `< Return.F n y`. -/
theorem primeCounting_F (n y : ℕ) (h : 1 ≤ Return.F n y) :
    Nat.primeCounting (Return.F n y - 1) = ((range (Return.F n y)).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, show Return.F n y - 1 + 1 = Return.F n y by omega]

/-- Prime outputs: at most `C (n+2) 3 + 1`, unconditionally. -/
theorem prime_outputs_uncond (n y : ℕ) :
    ((Icc 1 n).filter (fun t => A t = y ∧ (A (t + 1)).Prime)).card ≤ C (n + 2) 3 + 1 := by
  classical
  set S := (Icc 1 n).filter (fun t => A t = y ∧ (A (t + 1)).Prime) with hS
  -- the outputs are distinct primes visited at positions ≤ n + 1
  have hinj : Set.InjOn (fun t => A (t + 1)) (S : Set ℕ) := by
    intro t ht t' ht' he
    simp only [hS, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht ht'
    exact out_inj ht.1.1 ht'.1.1 ht.2.1 ht'.2.1 he
  set I := S.image (fun t => A (t + 1)) with hI
  have hIc : I.card = S.card := card_image_of_injOn hinj
  have hIodd : (I.filter (fun p => p ≠ 2)).card ≤ C (n + 2) 3 := by
    have hocc : ∀ p ∈ I.filter (fun p => p ≠ 2), ∃ s, s ≤ n + 1 ∧ A s = p ∧ C s p = 1 := by
      intro p hp
      simp only [hI, mem_filter, mem_image, hS, mem_Icc] at hp
      obtain ⟨⟨t, ⟨⟨_, htn⟩, _, _⟩, rfl⟩, _⟩ := hp
      exact rank_occ le_rfl ((C_pos (i := t + 1) rfl).trans (C_mono _ (by omega)))
    choose! s hs using hocc
    unfold C
    apply card_le_card_of_injOn (fun p => s p + 1)
    · intro p hp
      obtain ⟨hsn, hsp, hs1⟩ := hs p hp
      have hpr : p.Prime ∧ p ≠ 2 := by
        simp only [hI, coe_filter, mem_image, hS, mem_filter, Set.mem_ofPred_eq] at hp
        obtain ⟨⟨t, ⟨_, _, hpr⟩, rfl⟩, h2⟩ := hp
        exact ⟨hpr, h2⟩
      have h2p : 2 < p := by have := hpr.1.two_le; omega
      have := prime_succ_C hpr.1 h2p hsp
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, by omega⟩
    · intro p hp p' hp' he
      simp only at he
      have hss : s p = s p' := by omega
      rw [← (hs p hp).2.1, ← (hs p' hp').2.1, hss]
  have hsplit : I.card ≤ (I.filter (fun p => p ≠ 2)).card + 1 := by
    have := card_filter_add_card_filter_not (s := I) (fun p => p ≠ 2)
    have h2 : (I.filter (fun p => ¬ p ≠ 2)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simp only [mem_filter, not_not] at ha hb
      rw [ha.2, hb.2]
    omega
  omega

section W2

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

/-- Under `h5`, a source other than 3 and 4 has boundedly many prime outputs. -/
theorem prime_outputs_W2 : ∃ P', ∀ n y, y ≠ 3 → y ≠ 4 →
    ((Icc 1 n).filter (fun t => A t = y ∧ (A (t + 1)).Prime)).card ≤ P' := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  refine ⟨P + 5, fun n y hy3 hy4 => ?_⟩
  set S := (Icc 1 n).filter (fun t => A t = y ∧ (A (t + 1)).Prime) with hS
  have hinj : Set.InjOn (fun t => A (t + 1)) (S : Set ℕ) := by
    intro t ht t' ht' he
    simp only [hS, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht ht'
    exact out_inj ht.1.1 ht'.1.1 ht.2.1 ht'.2.1 he
  have := card_le_card_of_injOn (fun t => A (t + 1)) (t := range (P + 5)) (fun t ht => by
    simp only [hS, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
    simp only [coe_range, Set.mem_Iio]
    by_contra hbig
    push Not at hbig
    rcases occ_prime hP ht.2.2 (by omega) (by omega) (rfl : A (t + 1) = A (t + 1)) with h' | h'
    · have := (sA_spec (show 3 ≤ A (t + 1) by omega)).1
      rw [show sA (A (t + 1)) = t by omega, ht.2.1] at this; exact hy3 this
    · have := (sB_spec (show 5 ≤ A (t + 1) by omega)).1
      rw [show sB (A (t + 1)) = t by omega, ht.2.1] at this; exact hy4 this) hinj
  rwa [card_range] at this

end W2

/-! ## Identities -/

theorem P_eq_sum (n y : ℕ) (hy : y ≠ 0) : Return.F n y - C n y = ∑ d ∈ y.properDivisors, C n d := by
  rw [F_eq_sum n y hy, ← Nat.cons_self_properDivisors hy, sum_cons]
  omega

theorem AN_eq_sum (N Q : ℕ) : AN N Q = ∑ v ∈ range (Q + 1), C N v := by
  unfold AN Cs C
  rw [card_eq_sum_card_fiberwise (f := A) (t := range (Q + 1))]
  · apply sum_congr rfl
    intro v hv
    congr 1
    ext j
    simp only [mem_filter, mem_range] at hv ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [coe_range, Set.mem_Iio]
    omega

theorem H_eq_sum (N : ℕ) : H N = ∑ x ∈ Icc 1 (N + 1), (C N x : ℚ) / x := by
  unfold H C
  rw [← sum_fiberwise_of_maps_to (s := range (N + 1)) (t := Icc 1 (N + 1)) (g := A)
    (f := fun j => (1 : ℚ) / A j)]
  · apply sum_congr rfl
    intro x _
    rw [sum_congr rfl (g := fun _ => (1 : ℚ) / x) (fun j hj => by rw [(mem_filter.mp hj).2])]
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  · intro j hj
    have hj' : j < N + 1 := mem_range.mp hj
    exact mem_Icc.mpr ⟨FactorCounting.Occupancy.A_pos j, by have := A_le j; omega⟩

end FactorCounting.Cross
