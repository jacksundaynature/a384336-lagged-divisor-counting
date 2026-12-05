import Landing.LCofinite
import OMAReductions.R_oeis_a384336_R1

/-!
# OEIS A384336: consequences of Theorem L (lag 1) and the Slot Lemma (notes/06_a384336_H2.md §6.2)

`a = OMA.S_oeis_a384336.a` (`a 0 = 1`, `a 1 = 2`, `a (i+1) = #{j < i : a j ∣ a i}` for `i ≥ 1`).

* `a_eq_c`: `a = c id` (the lag-1 sequence of `Landing.LGen` for `g = id`).
* `a384336_H1`: some value occurs infinitely often (H1 of `oeis-a384336.R1`).
* `a384336_cofinite`: every sufficiently large integer occurs (Theorem L(ii), no use of R1 beyond
  `successor_eq`).
* `a384336_ge_three`: every `m ≥ 3` occurs (the visits of 3 output `3, 4, 5, …` with no gaps).
* `a384336_range`: the set of values is exactly the positive integers.
* `a384336_twice`: every `m ≥ 5` occurs at least twice (once after a 3, once after a 4); 3 and 4 occur
  infinitely often (`three_and_four_recur`).
* `slot_lemma`: Lemma 6.2 of notes/06, for the actual sequence, in a slightly stronger form: the `B + 1` target
  integers need only be `≥ 5` (not `> B + 5`).
-/

namespace FactorCounting.Lag

open OMA.R_oeis_a384336_R1

local notation3 "A" => OMA.S_oeis_a384336.a

theorem a_eq_c_at (n : ℕ) : A n = c id n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => decide
    | 1, _ => decide
    | m + 2, ih =>
      rw [successor_eq (m + 1) (by omega), c_succ (by omega), Dg]
      have hmap : (List.range (m + 1)).map A = (List.range (m + 1)).map (c id) :=
        List.map_congr_left (fun j hj => ih j (by simp at hj; omega))
      rw [hmap, ih (m + 1) (by omega), List.filter_map, List.length_map, ← List.countP_eq_length_filter]
      have h1 := countP_range_eq (fun j => c id j ∣ c id (m + 1)) (m + 1)
      have h2 : ((Finset.range (m + 1 + 1)).filter (fun j => id (c id j) ∣ id (c id (m + 1)))).card =
          ((Finset.range (m + 1)).filter (fun j => c id j ∣ c id (m + 1))).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos (dvd_refl _),
          Finset.card_insert_of_notMem (by simp)]
        rfl
      rw [h2, ← h1]
      simp only [Function.comp_def, Nat.add_sub_cancel]

theorem a_eq_c : (fun n => A n) = c id := funext a_eq_c_at

theorem a384336_H1 : H1 := by
  obtain ⟨s, hs⟩ := theoremL1 id ⟨fun _ _ => dvd_rfl⟩
  refine ⟨s, Set.infinite_of_forall_exists_gt fun N => ?_⟩
  obtain ⟨n, hn, h⟩ := hs N
  exact ⟨n, by simpa [a_eq_c_at] using h, hn⟩

/-- Theorem L(ii) for A384336. -/
theorem a384336_cofinite : ∃ M, ∀ m, M ≤ m → ∃ i, A i = m := by
  obtain ⟨M, hM⟩ := theoremL2 (g := id) ⟨fun _ _ => dvd_rfl⟩
  exact ⟨M, fun m hm => by obtain ⟨n, hn⟩ := hM m hm; exact ⟨n, by rw [a_eq_c_at]; exact hn⟩⟩

/-- A recurring value whose successor is `k` plus its earlier visits outputs every `x ≥ k`. -/
theorem emits {v k : ℕ} (hr : {i : ℕ | A i = v}.Infinite)
    (hnext : ∀ i, A i = v → A (i + 1) = k + ((List.range i).map A).count v) {x : ℕ} (hx : k ≤ x) :
    ∃ i, A i = v ∧ A (i + 1) = x := by
  obtain ⟨n, hn⟩ := unbounded_count v hr (x - k + 1)
  obtain ⟨i, hi, hc⟩ := ranked_visit v (x - k) (n := n) (by omega)
  exact ⟨i, hi, by rw [hnext i hi, hc]; omega⟩

theorem three_emits {x : ℕ} (hx : 3 ≤ x) : ∃ i, A i = 3 ∧ A (i + 1) = x :=
  emits (three_and_four_recur a384336_H1).1
    (fun _ hi => prime_successor Nat.prime_three (by decide) hi) hx

theorem four_emits {x : ℕ} (hx : 5 ≤ x) : ∃ i, A i = 4 ∧ A (i + 1) = x :=
  emits (three_and_four_recur a384336_H1).2 (fun _ hi => four_successor hi) hx

/-- Every `m ≥ 3` occurs. -/
theorem a384336_ge_three {m : ℕ} (hm : 3 ≤ m) : ∃ i, A i = m := by
  obtain ⟨i, -, h⟩ := three_emits hm
  exact ⟨i + 1, h⟩

/-- The values of A384336 are exactly the positive integers. -/
theorem a384336_range : Set.range (fun i => A i) = {m | 1 ≤ m} := by
  ext m
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    rw [a_eq_c_at]
    exact c_pos rfl i
  · intro hm
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact a384336_ge_three h

/-- Every `m ≥ 5` occurs at least twice; 3 and 4 occur infinitely often. -/
theorem a384336_twice {m : ℕ} (hm : 5 ≤ m) : ∃ i j, i < j ∧ A i = m ∧ A j = m := by
  obtain ⟨i, hi3, hi⟩ := three_emits (show 3 ≤ m by omega)
  obtain ⟨j, hj4, hj⟩ := four_emits hm
  have hne : i + 1 ≠ j + 1 := by
    intro h
    have : i = j := by omega
    subst this
    omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨i + 1, j + 1, h, hi, hj⟩
  · exact ⟨j + 1, i + 1, h, hj, hi⟩

theorem a384336_three_four_infinite :
    {i : ℕ | A i = 3}.Infinite ∧ {i : ℕ | A i = 4}.Infinite :=
  three_and_four_recur a384336_H1

/-! ## Slot Lemma (notes/06 §6.2) -/

lemma c_id_two : c id 2 = 1 := by decide
lemma c_id_three : c id 3 = 1 := by decide

/-- After index 4 every term is at least 3. -/
lemma c_id_ge_three {j : ℕ} (hj : 5 ≤ j) : 3 ≤ c id j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [c_succ (by omega)]
  have hsub : ({0, 2, 3, n} : Finset ℕ) ⊆
      (Finset.range (n + 1)).filter (fun i => id (c id i) ∣ id (c id n)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_range, id]
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by rw [c_zero]; exact one_dvd _⟩
    · exact ⟨by omega, by rw [c_id_two]; exact one_dvd _⟩
    · exact ⟨by omega, by rw [c_id_three]; exact one_dvd _⟩
    · exact ⟨by omega, dvd_rfl⟩
  have hcard : ({0, 2, 3, n} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
  have := Finset.card_le_card hsub
  unfold Dg
  omega

/-- Slot Lemma, in terms of `c id`. -/
theorem slot_lemma_c {x B N t : ℕ} (hx : 3 ≤ x)
    (hB : ((Finset.range (N + 1)).filter (fun j => 3 ≤ c id j ∧ c id j ∣ x ∧ c id j ≠ x)).card ≤ B)
    (ht : t ≤ N) (htx : c id t = x) (S : Finset ℕ) (hS : S.card = B + 1)
    (hS5 : ∀ p ∈ S, 5 ≤ p) (hSl : ∀ p ∈ S, p ≤ c id (t + 1)) :
    ∃ p ∈ S, ∃ s ≤ t, c id s = x ∧ c id (s + 1) = p := by
  classical
  by_contra hno
  push Not at hno
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; rw [c_zero] at htx; omega
    · exact h
  have hDt : c id (t + 1) = Dg id t x - 1 := by rw [c_succ ht1, htx]; rfl
  have hex : ∀ p ∈ S, ∃ s, 0 < s ∧ s ≤ t ∧ id (c id s) ∣ x ∧ Dg id s x = p + 1 := by
    intro p hp
    have h0 := Dg_zero_le (g := id) x
    have h5 := hS5 p hp
    have hl := hSl p hp
    exact gen_counter_hit_exists (Nat.zero_le t) (by omega) (by omega)
  choose! σ hσ using hex
  have hmaps : ∀ p ∈ S, σ p ∈
      (Finset.range (N + 1)).filter (fun j => 3 ≤ c id j ∧ c id j ∣ x ∧ c id j ≠ x) := by
    intro p hp
    obtain ⟨h0, hle, hd, hD⟩ := hσ p hp
    have h5 := hS5 p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    have hσ5 : 5 ≤ σ p := by
      by_contra h
      have := Dg_le (g := id) (σ p) x
      omega
    refine ⟨by omega, c_id_ge_three hσ5, hd, fun hcx => hno p hp (σ p) hle hcx ?_⟩
    rw [c_succ (by omega), hcx]
    change Dg id (σ p) x - 1 = p
    omega
  have hinj : Set.InjOn σ (S : Set ℕ) := by
    intro p hp q hq hpq
    have h1 := (hσ p hp).2.2.2
    have h2 := (hσ q hq).2.2.2
    rw [hpq] at h1
    omega
  have := Finset.card_le_card_of_injOn σ hmaps hinj
  omega

/-- **Slot Lemma** (notes/06 §6.2) for A384336. Let `x ≥ 3`, and let `B` bound the number of visits, up to
time `N`, of proper divisors `≥ 3` of `x`. If `x` is visited at time `t ≤ N` with successor `A (t+1)`, then
among any `B + 1` integers in `[5, A (t+1)]` some one is the successor of a visit of `x` at a time `≤ t`. -/
theorem slot_lemma {x B N t : ℕ} (hx : 3 ≤ x)
    (hB : ((Finset.range (N + 1)).filter (fun j => 3 ≤ A j ∧ A j ∣ x ∧ A j ≠ x)).card ≤ B)
    (ht : t ≤ N) (htx : A t = x) (S : Finset ℕ) (hS : S.card = B + 1)
    (hS5 : ∀ p ∈ S, 5 ≤ p) (hSl : ∀ p ∈ S, p ≤ A (t + 1)) :
    ∃ p ∈ S, ∃ s ≤ t, A s = x ∧ A (s + 1) = p := by
  simp only [a_eq_c_at] at hB htx hSl ⊢
  exact slot_lemma_c hx hB ht htx S hS hS5 hSl

end FactorCounting.Lag
