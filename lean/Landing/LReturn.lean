import Landing.LAdjoin

/-!
# The finite return inequality and the maximal-counter bound (ANS-043A Lemmas 2–3, Corollary 4)

0-based (`A i = a(i+1)`); the horizon `N` means positions `0..N`. `C N v = #{j ≤ N : A j = v}`.
All statements here are unconditional.

* `F n y = #{j ≤ n : A j ∣ y}` is the counter of `y` (= `Σ_{d ∣ y} C n d`, `F_eq_sum`); the recurrence is
  `A (t+1) + 1 = F t (A t)` for `t ≥ 1` (`succ_F`). Outputs at repeated visits strictly increase (`out_lt`).
* `HX N G X = Σ_{j ≤ N, G (A j)} ⌊X / A j⌋` and `HG N G = Σ_{j ≤ N, G (A j)} 1 / A j` (the low-rank harmonic mass
  `Σ_{d ∈ G} C(d)/d`); `HX ≤ X · HG` (`HX_le`).
* **Lemma 2** (`avg`): for divisor-closed `G`, `Σ_{0 < y ≤ X, G y} F N y ≤ HX N G X`.
* **Lemma 3** (`return_ineq`): for every `x` and `Q`, with `X = F N x - 1`,
  `Q · (C N x − 3 − b_G(X) − A_N(Q)) ≤ HX N G X`, where `b_G(X) = #{0 < n ≤ X : ¬ G n}` and
  `A_N(Q) = #{j ≤ N : A j ≤ Q}`. Sources are the positions `1 ≤ t`, `t + 2 ≤ N` (three positions lost); their first
  successors `A (t+1) ≤ X` are distinct; the second successors `A (t+2) + 1 = F (t+1) (A (t+1)) ≤ F N (A (t+1))`
  sit at distinct positions `t + 2 ≤ N`.
* **Corollary 4** (`max_counter`, `max_le_TJ`, `max_bound`): if `C N v ≤ J` for all `v`, `C N x = J`,
  `τ(A j) ≤ T` for `j ≤ N`, `4·T·b_G(X) ≤ X` for `X ≤ N`, `G` divisor-closed with `G 1`, and `4·T·HG ≤ Q`, then
  `J ≤ 2·A_N(Q) + 6`; every `A j` with `j ≤ N + 1` is `≤ T·J`; and every such `A j` is `≤ 16·T²·HG·H` with
  `H = Σ_{j ≤ N} 1/A j`.
-/

namespace FactorCounting.Return

open Finset FactorCounting.Adjoin

local notation3 "A" => OMA.S_oeis_a384336.a

/-- The counter `F n y = #{j ≤ n : A j ∣ y}`. -/
def F (n y : ℕ) : ℕ := Cs n (· ∣ y)

theorem F_mono (y : ℕ) {n m : ℕ} (h : n ≤ m) : F n y ≤ F m y := Cs_mono n _ h

theorem F_le (n y : ℕ) : F n y ≤ n + 1 := by
  unfold F Cs
  exact (card_filter_le _ _).trans (by simp)

theorem succ_F (t : ℕ) (ht : 1 ≤ t) : A (t + 1) + 1 = F t (A t) := succ_Cs t ht

/-- A later divisor event increases the counter. -/
theorem F_lt {t t' y : ℕ} (htt : t < t') (h : A t' ∣ y) : F t y < F t' y := by
  unfold F Cs
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨by omega, hj.2⟩
  · intro hsub
    have := hsub (show t' ∈ (range (t' + 1)).filter (fun j => A j ∣ y) by simp [h])
    simp only [mem_filter, mem_range] at this
    omega

/-- Outputs at repeated visits strictly increase. -/
theorem out_lt {t t' x : ℕ} (ht : 1 ≤ t) (htt : t < t') (h : A t = x) (h' : A t' = x) :
    A (t + 1) < A (t' + 1) := by
  have e1 := succ_F t ht
  have e2 := succ_F t' (by omega)
  rw [h] at e1; rw [h'] at e2
  have := F_lt htt (show A t' ∣ x by rw [h'])
  omega

theorem out_inj {t t' x : ℕ} (ht : 1 ≤ t) (ht' : 1 ≤ t') (h : A t = x) (h' : A t' = x)
    (he : A (t + 1) = A (t' + 1)) : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · have := out_lt ht hlt h h'; omega
  · exact heq
  · have := out_lt ht' hgt h' h; omega

/-- `F n y = Σ_{d ∣ y} C n d`. -/
theorem F_eq_sum (n y : ℕ) (hy : y ≠ 0) : F n y = ∑ d ∈ y.divisors, C n d := by
  unfold F Cs C
  rw [card_eq_sum_card_fiberwise (f := A) (t := y.divisors)]
  · apply sum_congr rfl
    intro d hd
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact Nat.dvd_of_mem_divisors hd⟩, h3⟩
  · intro j hj
    have hj' := mem_filter.mp (mem_coe.mp hj)
    exact mem_coe.mpr (Nat.mem_divisors.mpr ⟨hj'.2, hy⟩)

/-- `F n y ≤ τ(y) · J` when every count is `≤ J`. -/
theorem F_le_tau (n y J : ℕ) (hy : y ≠ 0) (hJ : ∀ v, C n v ≤ J) : F n y ≤ y.divisors.card * J := by
  rw [F_eq_sum n y hy]
  calc ∑ d ∈ y.divisors, C n d ≤ ∑ _d ∈ y.divisors, J := sum_le_sum (fun d _ => hJ d)
    _ = y.divisors.card * J := by rw [sum_const, smul_eq_mul]

/-! ## Lemma 2 -/

/-- `HX N G X = Σ_{j ≤ N, G (A j)} ⌊X / A j⌋`. -/
def HX (N : ℕ) (G : ℕ → Prop) [DecidablePred G] (X : ℕ) : ℕ :=
  ∑ j ∈ (range (N + 1)).filter (fun j => G (A j)), X / A j

/-- The `G`-harmonic mass `Σ_{j ≤ N, G (A j)} 1 / A j`. -/
def HG (N : ℕ) (G : ℕ → Prop) [DecidablePred G] : ℚ :=
  ∑ j ∈ (range (N + 1)).filter (fun j => G (A j)), (1 : ℚ) / A j

/-- The harmonic mass `H = Σ_{j ≤ N} 1 / A j = Σ_n C(n)/n`. -/
def H (N : ℕ) : ℚ := ∑ j ∈ range (N + 1), (1 : ℚ) / A j

/-- Divisor-closed (on positive integers). -/
def DivClosed (G : ℕ → Prop) : Prop := ∀ a b, a ∣ b → 0 < b → G b → G a

theorem avg (N X : ℕ) (G : ℕ → Prop) [DecidablePred G] (hG : DivClosed G) :
    ∑ y ∈ (Ioc 0 X).filter G, F N y ≤ HX N G X := by
  have hF : ∀ y, F N y = ∑ j ∈ range (N + 1), if A j ∣ y then 1 else 0 := by
    intro y; unfold F Cs; rw [card_filter]
  simp_rw [hF]
  rw [sum_comm]
  unfold HX
  rw [sum_filter]
  apply sum_le_sum
  intro j _
  rw [← card_filter]
  split_ifs with hj
  · have hs : ((Ioc 0 X).filter G).filter (fun y => A j ∣ y) ⊆ (Ioc 0 X).filter (fun y => A j ∣ y) := by
      intro y hy
      simp only [mem_filter] at hy ⊢
      exact ⟨hy.1.1, hy.2⟩
    exact (card_le_card hs).trans (Nat.Ioc_filter_dvd_card_eq_div X (A j)).le
  · apply le_of_eq
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hd
    simp only [mem_filter, mem_Ioc] at hy
    exact hj (hG _ _ hd hy.1.1 hy.2)

theorem HX_le (N X : ℕ) (G : ℕ → Prop) [DecidablePred G] : (HX N G X : ℚ) ≤ X * HG N G := by
  unfold HX HG
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro j _
  calc ((X / A j : ℕ) : ℚ) ≤ (X : ℚ) / (A j : ℚ) := Nat.cast_div_le
    _ = X * (1 / A j) := by ring

/-! ## Lemma 3 -/

/-- `b_G(X) = #{0 < n ≤ X : ¬ G n}`. -/
def bG (G : ℕ → Prop) [DecidablePred G] (X : ℕ) : ℕ := ((Ioc 0 X).filter (fun n => ¬ G n)).card

/-- `A_N(Q) = #{j ≤ N : A j ≤ Q}`. -/
def AN (N Q : ℕ) : ℕ := Cs N (· ≤ Q)

theorem return_ineq (N Q x : ℕ) (G : ℕ → Prop) [DecidablePred G] (hG : DivClosed G) :
    Q * (C N x - 3 - bG G (F N x - 1) - AN N Q) ≤ HX N G (F N x - 1) := by
  classical
  set X := F N x - 1 with hXdef
  set I := (range (N + 1)).filter (fun t => 1 ≤ t ∧ t + 2 ≤ N ∧ A t = x) with hI
  -- the sources
  have hCI : C N x ≤ I.card + 3 := by
    have hsub : (range (N + 1)).filter (fun j => A j = x) ⊆ I ∪ {0, N - 1, N} := by
      intro j hj
      simp only [mem_filter, mem_range] at hj
      simp only [hI, mem_union, mem_filter, mem_range, mem_insert, mem_singleton]
      by_cases h1 : 1 ≤ j ∧ j + 2 ≤ N
      · left; exact ⟨hj.1, h1.1, h1.2, hj.2⟩
      · right; omega
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h3 : ({0, N - 1, N} : Finset ℕ).card ≤ 3 := card_le_three
    unfold C; omega
  -- first successors
  have hy_le : ∀ t ∈ I, 0 < A (t + 1) ∧ A (t + 1) ≤ X := by
    intro t ht
    simp only [hI, mem_filter, mem_range] at ht
    have e := succ_F t ht.2.1
    rw [ht.2.2.2] at e
    have := F_mono x (show t ≤ N by omega)
    exact ⟨FactorCounting.Occupancy.A_pos _, by omega⟩
  have hinj : Set.InjOn (fun t => A (t + 1)) I := by
    intro t ht t' ht' he
    simp only [hI, coe_filter, mem_range, Set.mem_ofPred_eq] at ht ht'
    exact out_inj ht.2.1 ht'.2.1 ht.2.2.2 ht'.2.2.2 he
  set I1 := I.filter (fun t => ¬ G (A (t + 1))) with hI1
  set I2 := I.filter (fun t => G (A (t + 1)) ∧ Q < F N (A (t + 1))) with hI2
  set I3 := I.filter (fun t => G (A (t + 1)) ∧ F N (A (t + 1)) ≤ Q) with hI3
  have hsplit : I.card ≤ I1.card + I2.card + I3.card := by
    have hs : I ⊆ I1 ∪ I2 ∪ I3 := by
      intro t ht
      simp only [hI1, hI2, hI3, mem_union, mem_filter]
      by_cases hg : G (A (t + 1))
      · by_cases hq : Q < F N (A (t + 1))
        · left; right; exact ⟨ht, hg, hq⟩
        · right; exact ⟨ht, hg, by omega⟩
      · left; left; exact ⟨ht, hg⟩
    exact (card_le_card hs).trans ((card_union_le _ _).trans (by
      have := card_union_le I1 I2; omega))
  -- group 1
  have h1 : I1.card ≤ bG G X := by
    unfold bG
    apply card_le_card_of_injOn (fun t => A (t + 1))
    · intro t ht
      simp only [hI1, coe_filter, Set.mem_ofPred_eq] at ht
      have := hy_le t ht.1
      simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq]
      exact ⟨⟨this.1, this.2⟩, ht.2⟩
    · exact hinj.mono (by intro t ht; simp only [hI1, coe_filter, Set.mem_ofPred_eq] at ht; exact ht.1)
  -- group 3
  have h3 : I3.card ≤ AN N Q := by
    unfold AN Cs
    apply card_le_card_of_injOn (fun t => t + 2)
    · intro t ht
      simp only [hI3, hI, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at ht
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      have e := succ_F (t + 1) (by omega)
      rw [show t + 1 + 1 = t + 2 from rfl] at e
      have hm := F_mono (A (t + 1)) (show t + 1 ≤ N by omega)
      exact ⟨by omega, by omega⟩
    · intro t _ t' _ he; simp only at he; omega
  -- group 2
  have h2 : Q * I2.card ≤ HX N G X := by
    have hsum : Q * I2.card ≤ ∑ t ∈ I2, F N (A (t + 1)) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro t ht
      simp only [hI2, mem_filter] at ht
      exact ht.2.2.le
    have himg : ∑ t ∈ I2, F N (A (t + 1)) = ∑ y ∈ I2.image (fun t => A (t + 1)), F N y := by
      rw [sum_image]
      intro t ht t' ht' he
      exact hinj (by simp only [hI2, coe_filter, Set.mem_ofPred_eq] at ht; exact ht.1)
        (by simp only [hI2, coe_filter, Set.mem_ofPred_eq] at ht'; exact ht'.1) he
    have hsub : I2.image (fun t => A (t + 1)) ⊆ (Ioc 0 X).filter G := by
      intro y hy
      simp only [mem_image] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      simp only [hI2, mem_filter] at ht
      have := hy_le t ht.1
      simp only [mem_filter, mem_Ioc]
      exact ⟨⟨this.1, this.2⟩, ht.2.1⟩
    calc Q * I2.card ≤ ∑ t ∈ I2, F N (A (t + 1)) := hsum
      _ = ∑ y ∈ I2.image (fun t => A (t + 1)), F N y := himg
      _ ≤ ∑ y ∈ (Ioc 0 X).filter G, F N y := sum_le_sum_of_subset hsub
      _ ≤ HX N G X := avg N X G hG
  have hle : C N x - 3 - bG G X - AN N Q ≤ I2.card := by omega
  calc Q * (C N x - 3 - bG G X - AN N Q) ≤ Q * I2.card := Nat.mul_le_mul_left Q hle
    _ ≤ HX N G X := h2

/-! ## Corollary 4 -/

theorem A_zero : A 0 = 1 := by decide
theorem A_one : A 1 = 2 := by decide

theorem HG_nonneg (N : ℕ) (G : ℕ → Prop) [DecidablePred G] : 0 ≤ HG N G := by
  unfold HG; apply sum_nonneg; intro j _; positivity

theorem HG_ge_one (N : ℕ) (G : ℕ → Prop) [DecidablePred G] (hG1 : G 1) : 1 ≤ HG N G := by
  unfold HG
  have h0 : (0 : ℕ) ∈ (range (N + 1)).filter (fun j => G (A j)) := by
    simp only [mem_filter, mem_range, A_zero]; exact ⟨by omega, hG1⟩
  calc (1 : ℚ) = 1 / (A 0 : ℚ) := by rw [A_zero]; norm_num
    _ ≤ ∑ j ∈ (range (N + 1)).filter (fun j => G (A j)), (1 : ℚ) / A j :=
      single_le_sum (f := fun j => (1 : ℚ) / A j) (fun j _ => by positivity) h0

theorem max_counter (N Q T J x : ℕ) (G : ℕ → Prop) [DecidablePred G] (hG : DivClosed G) (hG1 : G 1)
    (hJ : ∀ v, C N v ≤ J) (hx : C N x = J) (hτ : ∀ j, j ≤ N → (A j).divisors.card ≤ T)
    (hb : ∀ X, X ≤ N → 4 * T * bG G X ≤ X) (hQ : 4 * (T : ℚ) * HG N G ≤ Q) :
    J ≤ 2 * AN N Q + 6 := by
  classical
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · omega
  -- `x` is visited
  obtain ⟨j, hjN, hjx⟩ : ∃ j, j ≤ N ∧ A j = x := by
    by_contra hno
    push Not at hno
    have : C N x = 0 := by
      unfold C; rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj; simp only [mem_range] at hj; exact hno j (by omega)
    omega
  have hx0 : x ≠ 0 := by have := FactorCounting.Occupancy.A_pos j; omega
  have hτx : x.divisors.card ≤ T := by rw [← hjx]; exact hτ j hjN
  have hT0 : 0 < T := by
    have : 0 < x.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx0⟩
    omega
  set X := F N x - 1 with hXdef
  have hFx : F N x ≤ T * J :=
    (F_le_tau N x J hx0 hJ).trans (Nat.mul_le_mul_right J hτx)
  have hXN : X ≤ N := by have := F_le N x; omega
  have hXlt : X + 1 ≤ T * J := by
    have : 1 ≤ F N x := by
      unfold F Cs
      apply card_pos.mpr
      exact ⟨j, by simp [hjN, hjx]⟩
    omega
  have hbX := hb X hXN
  -- 4 b < J
  have hb4 : 4 * bG G X < J := by
    by_contra hc; push Not at hc
    have : T * J ≤ T * (4 * bG G X) := Nat.mul_le_mul_left T hc
    nlinarith
  -- the return inequality
  have hr := return_ineq N Q x G hG
  rw [← hXdef, hx] at hr
  have hrq : ((Q * (J - 3 - bG G X - AN N Q) : ℕ) : ℚ) ≤ X * HG N G :=
    (Nat.cast_le.mpr hr).trans (HX_le N X G)
  -- 4 T (J - 3 - b - A) ≤ X
  have hkey : 4 * T * (J - 3 - bG G X - AN N Q) ≤ X := by
    rcases Nat.eq_zero_or_pos (J - 3 - bG G X - AN N Q) with hz | hz
    · rw [hz]; omega
    have hQpos : (0 : ℚ) < Q := by
      have hT' : (1 : ℚ) ≤ T := by exact_mod_cast hT0
      have h1 := HG_ge_one N G hG1
      nlinarith
    have hc : ((J - 3 - bG G X - AN N Q : ℕ) : ℚ) * Q ≤ X * HG N G := by
      have := hrq; push_cast at this; linarith
    have hc2 : 4 * (T : ℚ) * ((J - 3 - bG G X - AN N Q : ℕ) : ℚ) * Q ≤ X * Q := by
      have hT' : (0 : ℚ) ≤ 4 * T := by positivity
      calc 4 * (T : ℚ) * ((J - 3 - bG G X - AN N Q : ℕ) : ℚ) * Q
          = 4 * T * (((J - 3 - bG G X - AN N Q : ℕ) : ℚ) * Q) := by ring
        _ ≤ 4 * T * (X * HG N G) := mul_le_mul_of_nonneg_left hc hT'
        _ = X * (4 * T * HG N G) := by ring
        _ ≤ X * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have : 4 * (T : ℚ) * ((J - 3 - bG G X - AN N Q : ℕ) : ℚ) ≤ X :=
      le_of_mul_le_mul_right (by linarith) hQpos
    exact_mod_cast this
  -- conclude
  have h4 : 4 * (J - 3 - bG G X - AN N Q) < J := by
    by_contra hc; push Not at hc
    have : T * J ≤ T * (4 * (J - 3 - bG G X - AN N Q)) := Nat.mul_le_mul_left T hc
    nlinarith
  omega

/-- Every value through position `N + 1` is an output of a source visited by time `N`: `A j ≤ T · J`. -/
theorem max_le_TJ (N T J : ℕ) (hN : 1 ≤ N) (hJ : ∀ v, C N v ≤ J)
    (hτ : ∀ j, j ≤ N → (A j).divisors.card ≤ T) : ∀ j, j ≤ N + 1 → A j ≤ T * J := by
  intro j hj
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hT : 2 ≤ T := by
      have := hτ 1 hN
      rw [A_one] at this
      have h2d : (2 : ℕ).divisors.card = 2 := by decide
      omega
    have hJ1 : 1 ≤ J := by
      have := hJ 1
      have : 1 ≤ C N 1 := (C_pos (i := 0) A_zero).trans (C_mono 1 (Nat.zero_le N))
      omega
    have hA : A j ≤ 2 := by
      interval_cases j
      · rw [A_zero]; omega
      · rw [A_one]
    nlinarith
  · have e := succ_F (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at e
    have hm := F_mono (A (j - 1)) (show j - 1 ≤ N by omega)
    have hpos := FactorCounting.Occupancy.A_pos (j - 1)
    have hl := F_le_tau N (A (j - 1)) J (by omega) hJ
    have ht := Nat.mul_le_mul_right J (hτ (j - 1) (by omega))
    omega

theorem H_ge_one (N : ℕ) : 1 ≤ H N := by
  unfold H
  calc (1 : ℚ) = 1 / (A 0 : ℚ) := by rw [A_zero]; norm_num
    _ ≤ ∑ j ∈ range (N + 1), (1 : ℚ) / A j :=
      single_le_sum (f := fun j => (1 : ℚ) / A j) (fun j _ => by positivity) (by simp)

/-- `A_N(Q) ≤ Q · H`. -/
theorem AN_le (N Q : ℕ) : (AN N Q : ℚ) ≤ Q * H N := by
  unfold AN Cs H
  rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
  calc ∑ j ∈ (range (N + 1)).filter (fun j => A j ≤ Q), ((1 : ℕ) : ℚ)
      ≤ ∑ j ∈ (range (N + 1)).filter (fun j => A j ≤ Q), (Q : ℚ) * (1 / A j) := by
        apply sum_le_sum
        intro j hj
        simp only [mem_filter] at hj
        have hp : (0 : ℚ) < A j := by exact_mod_cast FactorCounting.Occupancy.A_pos j
        have hq : (A j : ℚ) ≤ Q := by exact_mod_cast hj.2
        rw [mul_one_div, le_div_iff₀ hp]; push_cast; linarith
    _ ≤ ∑ j ∈ range (N + 1), (Q : ℚ) * (1 / A j) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro j _ _; positivity

/-- **Corollary 4 (ANS-043A (9))**: `A j ≤ 16 · T² · HG · H` for every `j ≤ N + 1`. -/
theorem max_bound (N T J x : ℕ) (G : ℕ → Prop) [DecidablePred G] (hG : DivClosed G) (hG1 : G 1)
    (hN : 1 ≤ N) (hJ : ∀ v, C N v ≤ J) (hx : C N x = J) (hτ : ∀ j, j ≤ N → (A j).divisors.card ≤ T)
    (hb : ∀ X, X ≤ N → 4 * T * bG G X ≤ X) :
    ∀ j, j ≤ N + 1 → (A j : ℚ) ≤ 16 * (T : ℚ) ^ 2 * HG N G * H N := by
  intro j hj
  set Q := ⌈4 * (T : ℚ) * HG N G⌉₊ with hQdef
  have hQ : 4 * (T : ℚ) * HG N G ≤ Q := Nat.le_ceil _
  have hQ' : (Q : ℚ) < 4 * (T : ℚ) * HG N G + 1 := Nat.ceil_lt_add_one (by
    have := HG_nonneg N G; positivity)
  have hmc := max_counter N Q T J x G hG hG1 hJ hx hτ hb hQ
  have hTJ := max_le_TJ N T J hN hJ hτ j hj
  have hT1 : (1 : ℚ) ≤ T := by
    have := hτ 1 hN
    rw [A_one] at this
    have h2d : (2 : ℕ).divisors.card = 2 := by decide
    exact_mod_cast (show 1 ≤ T by omega)
  have hHG := HG_ge_one N G hG1
  have hH := H_ge_one N
  have hA := AN_le N Q
  have h1 : (A j : ℚ) ≤ T * J := by exact_mod_cast hTJ
  have h2 : (J : ℚ) ≤ 2 * AN N Q + 6 := by exact_mod_cast hmc
  have h3 : (J : ℚ) ≤ 2 * (Q * H N) + 6 := by linarith
  have h4 : (Q : ℚ) * H N ≤ (4 * T * HG N G + 1) * H N :=
    mul_le_mul_of_nonneg_right hQ'.le (by linarith)
  have h5 : (A j : ℚ) ≤ T * (2 * ((4 * T * HG N G + 1) * H N) + 6) := by
    have hT0 : (0 : ℚ) ≤ T := by linarith
    calc (A j : ℚ) ≤ T * J := h1
      _ ≤ T * (2 * (Q * H N) + 6) := mul_le_mul_of_nonneg_left h3 hT0
      _ ≤ T * (2 * ((4 * T * HG N G + 1) * H N) + 6) := by
        apply mul_le_mul_of_nonneg_left _ hT0; linarith
  have h6 : (T : ℚ) * (2 * ((4 * T * HG N G + 1) * H N) + 6) ≤ 16 * (T : ℚ) ^ 2 * HG N G * H N := by
    have a1 : (T : ℚ) * H N ≤ T * HG N G * H N := by
      have : (T : ℚ) * H N * 1 ≤ T * H N * HG N G :=
        mul_le_mul_of_nonneg_left hHG (by positivity)
      linarith
    have a2 : (T : ℚ) * HG N G * H N ≤ T ^ 2 * HG N G * H N := by
      have hp : (0 : ℚ) ≤ HG N G * H N := by positivity
      have : (T : ℚ) * (HG N G * H N) ≤ T ^ 2 * (HG N G * H N) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hp
      linarith
    have a3 : (T : ℚ) ≤ T * H N := by nlinarith
    nlinarith
  linarith

/-- Values through position `N` are `≤ N` (`N ≥ 2`). -/
theorem A_le_N {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N) : A j ≤ N := by
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j
    · rw [A_zero]; omega
    · rw [A_one]; omega
  · have := FactorCounting.Occupancy.A_succ_card (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    have hc := card_filter_le (range (j - 1)) (fun i => A i ∣ A (j - 1))
    rw [card_range] at hc
    omega

/-- The divisor hypothesis from `T = max_{1 ≤ n ≤ N} τ(n)` (the form of ANS-043A). -/
theorem tau_of_max {N T : ℕ} (hN : 2 ≤ N) (hT : ∀ n, 1 ≤ n → n ≤ N → n.divisors.card ≤ T) :
    ∀ j, j ≤ N → (A j).divisors.card ≤ T :=
  fun j hj => hT _ (FactorCounting.Occupancy.A_pos j) (A_le_N hN hj)

end FactorCounting.Return
