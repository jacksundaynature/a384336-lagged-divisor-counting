import FactorCounting.Basic

/-!
# Lag-1 class-map sequences (D_1 of notes/03_theorem.md)

For a class map `g` put `c 0 = 1`, `c 1 = 2` and, for `n ≥ 1`,
`c (n+1) = #{ j ≤ n - 1 : g (c j) ∣ g (c n) } = Dg g n (g (c n)) - 1`
(the current term is not counted). For `g = id` this is OEIS A384336 (`Bridge.lean`).

This file is `FactorCounting/Gen.lean` with the output lowered by one. Changes:
* `c_succ` holds for `n ≥ 1` and reads `Dg g n (g (c g n)) - 1`;
* `c_pos` needs `g 1 = 1` (then `c 0 = 1` is counted in every counter);
* the successor lemmas (`class_succ_diff`, `class_succ_lt`, `class_freeze`, `succ_of_class_one`) need the
  earlier index to be `≥ 1`; pair injectivity holds on indices `≥ 1`.
-/

namespace FactorCounting.Lag

variable (g : ℕ → ℕ)

/-- The next term after the list `l` (the last entry itself included). -/
def nextG (l : List ℕ) : ℕ := l.countP fun x => decide (g x ∣ g (l.getLastD 1))

/-- The first `n + 1` terms. -/
def preG : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 2]
  | n + 2 => preG (n + 1) ++ [nextG g (preG (n + 1)) - 1]

/-- The `n`-th term. -/
def c (n : ℕ) : ℕ := (preG g n).getLastD 1

/-- Class occurrences. -/
def cocc (n d : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c g j) = d)).card

/-- Class counter. -/
def Dg (n x : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => g (c g j) ∣ x)).card

variable {g}

lemma c_succ_next (n : ℕ) : c g (n + 2) = nextG g (preG g (n + 1)) - 1 := by simp [c, preG]

lemma c_zero : c g 0 = 1 := rfl

lemma c_one : c g 1 = 2 := rfl

lemma preG_eq_map (n : ℕ) : preG g n = (List.range (n + 1)).map (c g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range_succ, List.map_append, ← ih]
      simp [preG, c_succ_next]

theorem c_succ {n : ℕ} (hn : 1 ≤ n) : c g (n + 1) = Dg g n (g (c g n)) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [c_succ_next, nextG, show (preG g (m + 1)).getLastD 1 = c g (m + 1) from rfl, preG_eq_map,
    List.countP_map, Dg]
  congr 1
  exact countP_range_eq (fun j => g (c g j) ∣ g (c g (m + 1))) (m + 1 + 1)

lemma Dg_le (n x : ℕ) : Dg g n x ≤ n + 1 := by
  unfold Dg; exact (Finset.card_filter_le _ _).trans (by simp)

lemma Dg_self_pos (n : ℕ) : 1 ≤ Dg g n (g (c g n)) := by
  unfold Dg; exact Finset.card_pos.mpr ⟨n, by simp⟩

theorem c_le (n : ℕ) : c g n ≤ n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [c_zero, c_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [c_succ (by omega)]; have := Dg_le (g := g) m (g (c g m)); omega

/-- With `g 1 = 1` the seed term `c 0 = 1` and the current term are both counted. -/
lemma Dg_self_two (hg1 : g 1 = 1) {n : ℕ} (hn : 1 ≤ n) : 2 ≤ Dg g n (g (c g n)) := by
  unfold Dg
  have h2 : ({0, n} : Finset ℕ) ⊆ (Finset.range (n + 1)).filter (fun j => g (c g j) ∣ g (c g n)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp [c_zero, hg1]
    · simp
  have := Finset.card_le_card h2
  rw [Finset.card_pair (by omega)] at this
  exact this

theorem c_pos (hg1 : g 1 = 1) (n : ℕ) : 0 < c g n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [c_zero, c_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [c_succ (by omega)]; have := Dg_self_two hg1 (show 1 ≤ m by omega); omega

lemma Dg_split {a b : ℕ} (x : ℕ) (hab : a ≤ b) :
    Dg g b x = Dg g a x + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ x)).card := by
  unfold Dg
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma cocc_split {a b : ℕ} (d : ℕ) (hab : a ≤ b) :
    cocc g b d = cocc g a d + ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) = d)).card := by
  unfold cocc
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma Dg_succ (n x : ℕ) : Dg g (n + 1) x = Dg g n x + if g (c g (n + 1)) ∣ x then 1 else 0 := by
  rw [Dg_split x (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma cocc_succ (n d : ℕ) : cocc g (n + 1) d = cocc g n d + if g (c g (n + 1)) = d then 1 else 0 := by
  rw [cocc_split d (Nat.le_succ n)]
  congr 1
  rw [show Finset.Ico (n + 1) (n + 1 + 1) = {n + 1} by simp, Finset.filter_singleton]
  split_ifs <;> simp

lemma Dg_mono {a b : ℕ} (x : ℕ) (hab : a ≤ b) : Dg g a x ≤ Dg g b x := by
  rw [Dg_split x hab]; omega

/-- Class counter as a sum of class counts over divisors. -/
theorem Dg_eq_sum (n : ℕ) {x : ℕ} (hx : x ≠ 0) : Dg g n x = ∑ d ∈ x.divisors, cocc g n d := by
  unfold Dg cocc
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => g (c g j)) (t := x.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Nat.dvd_of_mem_divisors hd⟩, h2⟩
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨hj.2, hx⟩

/-- Successors of two occurrences of the same class: exact difference (earlier index `≥ 1`). -/
theorem class_succ_diff {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h : g (c g a) = g (c g b)) :
    c g (b + 1) = c g (a + 1) +
      ((Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ g (c g b))).card := by
  rw [c_succ (by omega), c_succ ha, h, Dg_split _ hab]
  have := Dg_self_pos (g := g) a
  rw [h] at this
  omega

theorem class_succ_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (h : g (c g a) = g (c g b)) :
    c g (a + 1) < c g (b + 1) := by
  rw [class_succ_diff ha hab.le h]
  have : b ∈ (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ g (c g b)) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hab, by omega⟩, dvd_rfl⟩
  have := Finset.card_pos.mpr ⟨b, this⟩
  omega

/-- Pair injectivity on indices `≥ 1`. -/
theorem class_pair_injOn : Set.InjOn (fun n => (g (c g n), c g (n + 1))) {n | 1 ≤ n} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := class_succ_lt ha h h1; omega
  · have := class_succ_lt hb h h1.symm; omega

/-- **Freeze lemma for classes** (earlier index `≥ 1`). -/
theorem class_freeze {a b s : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (ha : g (c g a) = s) (hb : g (c g b) = s)
    (hfree : ∀ j, a < j → j ≤ b → g (c g j) ∣ s → g (c g j) = s) :
    c g (b + 1) + cocc g a s = c g (a + 1) + cocc g b s := by
  rw [class_succ_diff ha1 hab (ha.trans hb.symm), hb, cocc_split s hab]
  have : (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) ∣ s) =
      (Finset.Ico (a + 1) (b + 1)).filter (fun j => g (c g j) = s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hfree j (by omega) (by omega) h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ dvd_rfl⟩
  rw [this]; omega

end FactorCounting.Lag
