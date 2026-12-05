import Landing.LA384336

/-!
# A384336: a third recurring value, 5 or 6

Checks of reviews/ANS-005-blind-followup.md §2 (an independent AI model's result).

* `semiprime_successor`: if `p ≠ q` are odd primes and `i` is the first occurrence of `p * q`, then
  `a (i+1) = 3 + #{j < i : a j = p} + #{j < i : a j = q}`.
* `lemma1`: if infinitely many odd primes occur exactly `s` times, some value in `[s+3, 2s+3]` recurs.
* `five_or_six`: 5 or 6 occurs infinitely often (no hypothesis).
-/

namespace FactorCounting.Lag

open OMA.R_oeis_a384336_R1

local notation3 "A" => OMA.S_oeis_a384336.a

/-- Occurrence counts as cardinalities. -/
theorem cnt_eq_card (n v : ℕ) :
    ((List.range n).map A).count v = ((Finset.range n).filter (fun i => A i = v)).card := by
  rw [List.count_eq_countP, List.countP_map, ← countP_range_eq (fun i => A i = v) n]
  congr 1

theorem cnt_mono (v : ℕ) {n m : ℕ} (h : n ≤ m) :
    ((List.range n).map A).count v ≤ ((List.range m).map A).count v := by
  rw [cnt_eq_card, cnt_eq_card]
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem A_ge_three {i : ℕ} (hi : 5 ≤ i) : 3 ≤ A i := by
  rw [a_eq_c_at]; exact c_id_ge_three hi

theorem A_eq_one_iff (i : ℕ) : A i = 1 ↔ (i = 0 ∨ i = 2 ∨ i = 3) := by
  rcases Nat.lt_or_ge i 5 with h | h
  · interval_cases i <;> decide
  · have := A_ge_three h
    constructor
    · intro h1; omega
    · intro h1; omega

/-- 1 occurs exactly three times, at 0, 2, 3. -/
theorem ones_count (n : ℕ) : ((List.range (n + 4)).map A).count 1 = 3 := by
  rw [cnt_eq_card]
  have : (Finset.range (n + 4)).filter (fun i => A i = 1) = {0, 2, 3} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, A_eq_one_iff, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  rw [this]
  rfl

/-- The divisors of `p * q` are `1, p, q, p * q`. -/
theorem filter_pq (L : List ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (L.filter (fun x => decide (x ∣ p * q))).length =
      L.count 1 + L.count p + L.count q + L.count (p * q) := by
  have h1p : (1 : ℕ) ≠ p := (Nat.Prime.one_lt hp).ne
  have h1q : (1 : ℕ) ≠ q := (Nat.Prime.one_lt hq).ne
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpp : p ≠ p * q := by
    intro h; have : p * 1 = p * q := by rw [mul_one]; exact h
    have := Nat.eq_of_mul_eq_mul_left (by omega) this; omega
  have hqq : q ≠ p * q := by
    intro h; have : 1 * q = p * q := by rw [one_mul]; exact h
    have := Nat.eq_of_mul_eq_mul_right (by omega) this; omega
  have h1pq : (1 : ℕ) ≠ p * q := by
    intro h; have := Nat.mul_le_mul hp2 hq2; omega
  have key : ∀ x : ℕ, (if x ∣ p * q then 1 else 0) =
      (if x = 1 then 1 else 0) + (if x = p then 1 else 0) + (if x = q then 1 else 0) +
        (if x = p * q then 1 else 0) := by
    intro x
    by_cases hx1 : x = 1
    · subst hx1; simp [h1p, h1q, h1pq]
    by_cases hxp : x = p
    · subst hxp; simp [hx1, hpq, hpp, Dvd.intro q rfl]
    by_cases hxq : x = q
    · subst hxq; simp [hx1, hxp, hqq, Dvd.intro_left p rfl]
    by_cases hxpq : x = p * q
    · subst hxpq; simp [hx1, hxp, hxq]
    have hnd : ¬ x ∣ p * q := by
      intro hd
      obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := dvd_mul.mp hd
      rcases (Nat.dvd_prime hp).mp h₁ with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp h₂ with rfl | rfl <;> simp_all
    simp [hnd, hx1, hxp, hxq, hxpq]
  induction L with
  | nil => simp
  | cons x xs ih =>
    have e1 : ((x :: xs).filter (fun x => decide (x ∣ p * q))).length =
        (xs.filter (fun x => decide (x ∣ p * q))).length + (if x ∣ p * q then 1 else 0) := by
      by_cases h : x ∣ p * q <;> simp [List.filter_cons, h]
    have e2 : ∀ a, (x :: xs).count a = xs.count a + (if x = a then 1 else 0) := by
      intro a; by_cases h : x = a <;> simp [List.count_cons, h]
    rw [e1, e2, e2, e2, e2, ih, key x]
    omega

/-- The first occurrence of a product of two distinct odd primes. -/
theorem semiprime_successor {i p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q)
    (hpq : p ≠ q) (hi : A i = p * q) (hfirst : ∀ j < i, A j ≠ p * q) :
    A (i + 1) = 3 + ((List.range i).map A).count p + ((List.range i).map A).count q := by
  have hbig : 3 ≤ p * q := by nlinarith
  have hi5 : 5 ≤ i := by
    by_contra h
    have : A i ≤ 2 := by interval_cases i <;> decide
    omega
  have hones := ones_count (i - 4)
  rw [Nat.sub_add_cancel (by omega)] at hones
  have hzero : ((List.range i).map A).count (p * q) = 0 := by
    rw [cnt_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj; exact hfirst j (Finset.mem_range.mp hj)
  rw [successor_eq _ (by omega), hi, filter_pq _ hp hq hpq, hones, hzero]
  omega

/-- If infinitely many odd primes occur exactly `s` times, some value in `[s+3, 2s+3]` recurs. -/
theorem lemma1 (s : ℕ)
    (hS : {p : ℕ | p.Prime ∧ 2 < p ∧ (∃ n, s ≤ ((List.range n).map A).count p) ∧
      ∀ n, ((List.range n).map A).count p ≤ s}.Infinite) :
    ∃ v, s + 3 ≤ v ∧ v ≤ 2 * s + 3 ∧ {i : ℕ | A i = v}.Infinite := by
  classical
  obtain ⟨p, ⟨hp, hp2, ⟨n₀, hn₀⟩, hpS⟩⟩ := hS.nonempty
  have hpeq : ∀ n, n₀ ≤ n → ((List.range n).map A).count p = s := fun n hn =>
    le_antisymm (hpS n) (hn₀.trans (cnt_mono p hn))
  -- the successors of first occurrences of `p * q`
  have hU : {j : ℕ | s + 3 ≤ A j ∧ A j ≤ 2 * s + 3}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    obtain ⟨q, ⟨hq, hq2, -, hqS⟩, hqb⟩ := hS.exists_gt (max (max n₀ b) p + 2)
    have hpq : p ≠ q := by omega
    have hex : ∃ i, A i = p * q := a384336_ge_three (by nlinarith)
    let i := Nat.find hex
    have hi : A i = p * q := Nat.find_spec hex
    have hfirst : ∀ j < i, A j ≠ p * q := fun j hj => Nat.find_min hex hj
    have hsucc := semiprime_successor hp hq hp2 hq2 hpq hi hfirst
    have hle : p * q ≤ i + 1 := by rw [← hi, a_eq_c_at]; exact c_le i
    have hqi : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
    rw [hpeq i (by omega)] at hsucc
    have := hqS i
    exact ⟨i + 1, ⟨by omega, by omega⟩, by omega⟩
  by_contra hno
  push Not at hno
  apply hU
  have hfin : (⋃ v ∈ Finset.Icc (s + 3) (2 * s + 3), {i : ℕ | A i = v}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun v hv => by
      have hv' := Finset.mem_Icc.mp hv
      exact hno v hv'.1 hv'.2
  apply hfin.subset
  intro j hj
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, exists_prop]
  exact ⟨A j, ⟨hj.1, hj.2⟩, rfl⟩

/-- Three distinct positions with value `v` give count at least 3. -/
theorem three_visits {i j k v : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : A i = v) (hj : A j = v) (hk : A k = v) :
    ∃ n, 2 < ((List.range n).map A).count v := by
  refine ⟨max i (max j k) + 1, ?_⟩
  rw [cnt_eq_card]
  have hsub : ({i, j, k} : Finset ℕ) ⊆
      (Finset.range (max i (max j k) + 1)).filter (fun t => A t = v) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases ht with rfl | rfl | rfl <;> refine ⟨by omega, by assumption⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk] at this
  omega

/-- **Proposition 2 of ANS-005**: 5 or 6 occurs infinitely often. -/
theorem five_or_six : {i : ℕ | A i = 5}.Infinite ∨ {i : ℕ | A i = 6}.Infinite := by
  classical
  by_cases hthrice : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 2 < ((List.range n).map A).count p}.Infinite
  · exact Or.inl (ranked_successor 2 hthrice)
  have h3 := (three_and_four_recur a384336_H1).1
  have h4 := (three_and_four_recur a384336_H1).2
  have htwice := primes_visited_twice h3
  have hexact : {p : ℕ | p.Prime ∧ 2 < p ∧ (∃ n, 2 ≤ ((List.range n).map A).count p) ∧
      ∀ n, ((List.range n).map A).count p ≤ 2}.Infinite := by
    apply (htwice.sdiff (Set.not_infinite.mp hthrice)).mono
    rintro p ⟨⟨hp, hp2, n, hn⟩, hnot⟩
    refine ⟨hp, hp2, ⟨n, by omega⟩, fun m => ?_⟩
    by_contra hm
    exact hnot ⟨hp, hp2, m, by omega⟩
  obtain ⟨v, hv1, hv2, hv⟩ := lemma1 2 hexact
  rcases (show v = 5 ∨ v = 6 ∨ v = 7 by omega) with rfl | rfl | rfl
  · exact Or.inl hv
  · exact Or.inr hv
  · -- 7 recurs: then 3, 4, 7 each output every large prime, so the large primes occur three times
    exfalso
    apply hthrice
    refine Set.infinite_of_forall_exists_gt fun b => ?_
    obtain ⟨P, hPb, hP⟩ := Nat.exists_infinite_primes (b + 8)
    obtain ⟨i3, hi3, hi3'⟩ := three_emits (show 3 ≤ P by omega)
    obtain ⟨i4, hi4, hi4'⟩ := four_emits (show 5 ≤ P by omega)
    obtain ⟨i7, hi7, hi7'⟩ := emits hv (fun _ hi => prime_successor (by norm_num) (by norm_num) hi)
      (show 3 ≤ P by omega)
    have d34 : i3 + 1 ≠ i4 + 1 := by intro h; have : i3 = i4 := by omega
                                     subst this; omega
    have d37 : i3 + 1 ≠ i7 + 1 := by intro h; have : i3 = i7 := by omega
                                     subst this; omega
    have d47 : i4 + 1 ≠ i7 + 1 := by intro h; have : i4 = i7 := by omega
                                     subst this; omega
    exact ⟨P, ⟨hP, by omega, three_visits d34 d37 d47 hi3' hi4' hi7'⟩, by omega⟩

end FactorCounting.Lag
