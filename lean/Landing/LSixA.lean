import Landing.LFinal

/-!
# 6 occurs infinitely often, stage (a): the 5-stream and the clock inequalities (ANS-049 §§1–2)

0-based (`A i = a(i+1)`), `C N v = #{j ≤ N : A j = v}`, `U = C N 3`, `V = C N 4`, `Z = C N 5`.

* `five_emits`, `sC`: since 5 recurs (`five_infinite`) and its `j`-th visit outputs `j + 2`, 5 delivers every
  `x ≥ 3`, at the position `sC x` (`C_five_sC`, `sC_le_of_C`, `sC_lt`).
* `delivered_A`, `delivered_B`, `delivered_C`: a value `x ≤ C N e` (`e = 3, 5`; `x ≤ C N 4` for `e = 4`) is
  delivered by `e` at a position `≤ N − 1`.
* `kth_visits_le`: the primes `p ≥ 7` with at least `k` visits (`k = 1, 2, 3`) up to `N − 1` number at most
  `C N (k + 2)` (the `k`-th visit of a prime outputs `k + 2`).
* **Clock inequalities** (ANS-049 (5), (7)): `π(V) ≤ U + 3`, `π(Z) ≤ U + 3`, `π(min(U, Z)) ≤ V + 3`, and
  `π(min(U, V, Z)) ≤ Z + 3`.
-/

namespace FactorCounting.Six

open Finset FactorCounting.Adjoin

local notation3 "A" => OMA.S_oeis_a384336.a

theorem five_succ_C {i : ℕ} (h : A i = 5) : A (i + 1) = 2 + C i 5 :=
  prime_succ_C (by norm_num) (by norm_num) h

theorem five_emits {x : ℕ} (hx : 3 ≤ x) : ∃ i, A i = 5 ∧ A (i + 1) = x := by
  exact FactorCounting.Lag.emits FactorCounting.five_infinite
    (fun _ hi => OMA.R_oeis_a384336_R1.prime_successor (by norm_num) (by norm_num) hi) hx

theorem five_order {i i' : ℕ} (h : A i = 5) (h' : A i' = 5) : i < i' ↔ A (i + 1) < A (i' + 1) := by
  rw [five_succ_C h, five_succ_C h']
  constructor
  · intro hlt
    have h2 : C i 5 + 1 ≤ C i' 5 := by
      have hs : C (i' - 1) 5 + 1 = C i' 5 := by
        have := C_succ (i' - 1) 5
        rw [show i' - 1 + 1 = i' by omega, if_pos h'] at this
        omega
      have := C_mono 5 (show i ≤ i' - 1 by omega)
      omega
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have := C_mono 5 hge
    omega

/-- The delivery of `x ≥ 3` by 5. -/
noncomputable def sC (x : ℕ) : ℕ := if h : 3 ≤ x then Nat.find (five_emits h) else 0

theorem sC_spec {x : ℕ} (hx : 3 ≤ x) : A (sC x) = 5 ∧ A (sC x + 1) = x := by
  unfold sC; rw [dif_pos hx]; exact Nat.find_spec (five_emits hx)

theorem sC_lt {x y : ℕ} (hx : 3 ≤ x) (hxy : x < y) : sC x < sC y := by
  have h1 := sC_spec hx
  have h2 := sC_spec (show 3 ≤ y by omega)
  exact (five_order h1.1 h2.1).mpr (by rw [h1.2, h2.2]; exact hxy)

theorem C_five_sC {x : ℕ} (hx : 3 ≤ x) : C (sC x) 5 = x - 2 := by
  have h := sC_spec hx
  have := five_succ_C h.1
  rw [h.2] at this
  omega

theorem sC_le_of_C {x n : ℕ} (hx : 3 ≤ x) (h : x - 2 ≤ C n 5) : sC x ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 := C_five_sC hx
  have hs := sC_spec hx
  have : C (sC x - 1) 5 + 1 = C (sC x) 5 := by
    have := C_succ (sC x - 1) 5
    rw [show sC x - 1 + 1 = sC x by omega, if_pos hs.1] at this
    omega
  have := C_mono 5 (show n ≤ sC x - 1 by omega)
  omega

theorem sA_ne_sC {x : ℕ} (hx : 3 ≤ x) : sA x ≠ sC x := by
  intro h
  have h1 := (sA_spec hx).1
  have h2 := (sC_spec hx).1
  rw [h] at h1; omega

theorem sB_ne_sC {x : ℕ} (hx : 5 ≤ x) : sB x ≠ sC x := by
  intro h
  have h1 := (sB_spec hx).1
  have h2 := (sC_spec (show 3 ≤ x by omega)).1
  rw [h] at h1; omega

/-! ## Deliveries before the horizon -/

theorem delivered_A {N x : ℕ} (hx : 3 ≤ x) (hxN : x ≤ C N 3) : sA x + 2 ≤ N := by
  have hs := FactorCounting.Final.C_shift (N - 2) 2 3
  have hN : 2 ≤ N := by
    by_contra h; push Not at h
    have : C N 3 = 0 := by
      unfold C; rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj; simp only [mem_range] at hj
      have hj1 : j ≤ 1 := by omega
      interval_cases j <;> decide
    omega
  rw [show N - 2 + 2 = N by omega] at hs
  have := sA_le_of_C (n := N - 2) hx (by omega)
  omega

theorem delivered_C {N x : ℕ} (hx : 3 ≤ x) (hxN : x ≤ C N 5) : sC x + 2 ≤ N := by
  have hs := FactorCounting.Final.C_shift (N - 2) 2 5
  have hN : 2 ≤ N := by
    by_contra h; push Not at h
    have : C N 5 = 0 := by
      unfold C; rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj; simp only [mem_range] at hj
      have hj1 : j ≤ 1 := by omega
      interval_cases j <;> decide
    omega
  rw [show N - 2 + 2 = N by omega] at hs
  have := sC_le_of_C (n := N - 2) hx (by omega)
  omega

theorem delivered_B {N x : ℕ} (hx : 5 ≤ x) (hxN : x ≤ C N 4) : sB x + 2 ≤ N := by
  have hs := FactorCounting.Final.C_shift (N - 2) 2 4
  have hN : 2 ≤ N := by
    by_contra h; push Not at h
    have : C N 4 = 0 := by
      unfold C; rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj; simp only [mem_range] at hj
      have hj1 : j ≤ 1 := by omega
      interval_cases j <;> decide
    omega
  rw [show N - 2 + 2 = N by omega] at hs
  have := sB_le_of_C (n := N - 2) hx (by omega)
  omega

/-! ## k-th visits of primes -/

/-- The primes `p ≥ 7` with at least `k` visits up to `N - 1` number at most `C N (k + 2)`. -/
theorem kth_visits_le (N k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ k ≤ C (N - 1) p) : S.card ≤ C N (k + 2) := by
  classical
  have hocc : ∀ p ∈ S, ∃ s, s ≤ N - 1 ∧ A s = p ∧ C s p = k := fun p hp => rank_occ hk (hS p hp).2.2
  choose! s hs using hocc
  unfold C
  apply card_le_card_of_injOn (fun p => s p + 1)
  · intro p hp
    obtain ⟨hsN, hsp, hsk⟩ := hs p hp
    obtain ⟨hpr, h7, hkp⟩ := hS p hp
    have hN : 1 ≤ N := by
      by_contra h; push Not at h
      rw [show N - 1 = 0 by omega] at hkp
      have : C 0 p = 0 := by
        unfold C; rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj; simp only [mem_range] at hj
        rw [show j = 0 by omega]; have : A 0 = 1 := by decide
        omega
      omega
    have := prime_succ_C hpr (by omega) hsp
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, by omega⟩
  · intro p hp p' hp' he
    simp only at he
    have hss : s p = s p' := by omega
    rw [← (hs p hp).2.1, ← (hs p' hp').2.1, hss]

/-- The primes in `[7, X]`. -/
def P7 (X : ℕ) : Finset ℕ := (Nat.primesLE X).filter (fun p => 7 ≤ p)

theorem pi_le_P7 (X : ℕ) : Nat.primeCounting X ≤ (P7 X).card + 3 := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  have := card_filter_add_card_filter_not (s := Nat.primesLE X) (fun p => 7 ≤ p)
  have h3 : ((Nat.primesLE X).filter (fun p => ¬ 7 ≤ p)).card ≤ 3 := by
    have : (Nat.primesLE X).filter (fun p => ¬ 7 ≤ p) ⊆ {2, 3, 5} := by
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp
      obtain ⟨⟨_, hpp⟩, h7⟩ := hp
      have h2 := hpp.two_le
      simp only [mem_insert, mem_singleton]
      interval_cases p <;> simp_all <;> revert hpp <;> decide
    exact (card_le_card this).trans (card_le_three)
  unfold P7; omega

theorem mem_P7 {X p : ℕ} (hp : p ∈ P7 X) : p.Prime ∧ 7 ≤ p ∧ p ≤ X := by
  unfold P7 at hp
  simp only [mem_filter, Nat.mem_primesLE] at hp
  exact ⟨hp.1.2, hp.2, hp.1.1⟩

/-- Three distinct positions with value `p` up to `n` give `C n p ≥ 3`. -/
theorem C_ge_of_positions {n p : ℕ} (S : Finset ℕ) (hS : ∀ t ∈ S, t ≤ n ∧ A t = p) : S.card ≤ C n p := by
  unfold C
  apply card_le_card
  intro t ht
  simp only [mem_filter, mem_range]
  exact ⟨by have := (hS t ht).1; omega, (hS t ht).2⟩

/-- **Clock inequality** `π(V) ≤ U + 3` (first visits via the 4-stream). -/
theorem clock_V (N : ℕ) : Nat.primeCounting (C N 4) ≤ C N 3 + 3 := by
  have h := kth_visits_le N 1 le_rfl (P7 (C N 4)) (fun p hp => by
    obtain ⟨hpr, h7, hpX⟩ := mem_P7 hp
    refine ⟨hpr, h7, ?_⟩
    have hd := delivered_B (show 5 ≤ p by omega) hpX
    have := C_ge_of_positions (n := N - 1) (p := p) {sB p + 1} (fun t ht => by
      rw [mem_singleton] at ht; rw [ht]; exact ⟨by omega, (sB_spec (by omega)).2⟩)
    simpa using this)
  have := pi_le_P7 (C N 4)
  rw [show (1 : ℕ) + 2 = 3 from rfl] at h
  omega

/-- **Clock inequality** `π(Z) ≤ U + 3` (first visits via the 5-stream). -/
theorem clock_Z (N : ℕ) : Nat.primeCounting (C N 5) ≤ C N 3 + 3 := by
  have h := kth_visits_le N 1 le_rfl (P7 (C N 5)) (fun p hp => by
    obtain ⟨hpr, h7, hpX⟩ := mem_P7 hp
    refine ⟨hpr, h7, ?_⟩
    have hd := delivered_C (show 3 ≤ p by omega) hpX
    have := C_ge_of_positions (n := N - 1) (p := p) {sC p + 1} (fun t ht => by
      rw [mem_singleton] at ht; rw [ht]; exact ⟨by omega, (sC_spec (by omega)).2⟩)
    simpa using this)
  have := pi_le_P7 (C N 5)
  rw [show (1 : ℕ) + 2 = 3 from rfl] at h
  omega

/-- **Clock inequality** `π(min(U, Z)) ≤ V + 3` (ANS-049 (7): second visits via the 3- and 5-streams). -/
theorem clock_UZ (N : ℕ) : Nat.primeCounting (min (C N 3) (C N 5)) ≤ C N 4 + 3 := by
  have h := kth_visits_le N 2 (by norm_num) (P7 (min (C N 3) (C N 5))) (fun p hp => by
    obtain ⟨hpr, h7, hpX⟩ := mem_P7 hp
    refine ⟨hpr, h7, ?_⟩
    have hA := delivered_A (show 3 ≤ p by omega) (le_trans hpX (min_le_left _ _))
    have hC := delivered_C (show 3 ≤ p by omega) (le_trans hpX (min_le_right _ _))
    have hne : sA p + 1 ≠ sC p + 1 := by have := sA_ne_sC (show 3 ≤ p by omega); omega
    have := C_ge_of_positions (n := N - 1) (p := p) {sA p + 1, sC p + 1} (fun t ht => by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨by omega, (sA_spec (by omega)).2⟩
      · exact ⟨by omega, (sC_spec (by omega)).2⟩)
    rw [card_pair hne] at this
    exact this)
  have := pi_le_P7 (min (C N 3) (C N 5))
  rw [show (2 : ℕ) + 2 = 4 from rfl] at h
  omega

end FactorCounting.Six
