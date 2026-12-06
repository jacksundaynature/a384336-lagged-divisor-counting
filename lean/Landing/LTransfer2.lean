import Landing.LTransfer

/-!
# The transfer and the low-rank mass (note 13, 5.1, 5.2)

0-based. `Hr N = Σ_{1 ≤ x ≤ N+1} C N x / x` (= `H N`, `Hr_eq`), `hN N = Σ_{1 ≤ x ≤ N+1} 1/x`,
`rr N K x = #{1 ≤ t ≤ N : A t = x, Ω(A (t+1)) ≤ K}`.

* `extract_one`, `extraction`: `Hr ≤ 2 Σ_x rr x / x + 2 hN` under a rank tail `ε` with `ε ≤ 1/4`, `ε hN ≤ 1/4`.
* `rr_sum_le`: `Σ_x rr x ≤ AN (N+2) Q` when every value of rank `≤ K` has counter `≤ Q` at time `N + 1`.
* `transfer`: `Hr N ≤ 2 Q^{9/10} (Bc N K₀ + Bc (N+2) K₀) Zs + 2 hN`.
* `HG_le`: `H_G ≤ Bc N K₀ · Σ_{r ≤ K} ((17/4) S_{N+1})^r` for `G = {Ω ≤ K}`.
-/

namespace FactorCounting.Final

open Finset FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

noncomputable def Hr (N : ℕ) : ℝ := ∑ x ∈ Icc 1 (N + 1), (C N x : ℝ) / x
noncomputable def hN (N : ℕ) : ℝ := ∑ x ∈ Icc 1 (N + 1), (1 : ℝ) / x
def rr (N K x : ℕ) : ℕ := ((Icc 1 N).filter (fun t => A t = x ∧ (A (t + 1)).primeFactorsList.length ≤ K)).card

theorem Hr_eq (N : ℕ) : ((H N : ℚ) : ℝ) = Hr N := by
  rw [H_eq_sum]; unfold Hr; push_cast; rfl

theorem hN_nonneg (N : ℕ) : 0 ≤ hN N := by unfold hN; positivity

theorem F_eq_C_add (N x : ℕ) (hx : x ≠ 0) :
    Return.F N x = C N x + ∑ d ∈ x.properDivisors, C N d := by
  have h1 := P_eq_sum N x hx
  have h2 := C_le_F N x
  omega

/-- The per-source extraction inequality. -/
theorem extract_one {N K x : ℕ} {ε : ℝ} (hx : 1 ≤ x) (hε : 0 ≤ ε) (ht : Tail N K ε) :
    (1 - ε) * (C N x : ℝ) ≤ ε * ∑ d ∈ x.properDivisors, (C N d : ℝ) + rr N K x + 1 := by
  classical
  have hF := F_eq_C_add N x (by omega)
  set P := ∑ d ∈ x.properDivisors, C N d with hP
  rcases Nat.eq_zero_or_pos (Return.F N x) with h0 | hpos
  · have hC : C N x = 0 := by omega
    rw [hC]; push_cast
    have : (0 : ℝ) ≤ ε * ∑ d ∈ x.properDivisors, (C N d : ℝ) := by positivity
    linarith
  set y := Return.F N x - 1 with hy
  have hyN : y ≤ N := by have := Return.F_le N x; omega
  -- event count with `Pv v = v ≠ 0 ∧ Ω v ≤ K`
  have hev := event_count N x (fun v => v ≠ 0 ∧ v.primeFactorsList.length ≤ K) (by simp)
  have hset : (Icc 1 N).filter (fun t => A t = x ∧ (A (t + 1) ≠ 0 ∧ (A (t + 1)).primeFactorsList.length ≤ K))
      = (Icc 1 N).filter (fun t => A t = x ∧ (A (t + 1)).primeFactorsList.length ≤ K) := by
    apply filter_congr
    intro t _
    have := FactorCounting.Occupancy.A_pos (t + 1)
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, h3⟩
  rw [hset] at hev
  have hrange : (range (Return.F N x)).filter (fun v => v ≠ 0 ∧ v.primeFactorsList.length ≤ K) =
      (Icc 1 y).filter (fun v => v.primeFactorsList.length ≤ K) := by
    ext v; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hrange] at hev
  have hsplit := card_filter_add_card_filter_not (s := Icc 1 y) (fun v => v.primeFactorsList.length ≤ K)
  have hnot : (Icc 1 y).filter (fun v => ¬ v.primeFactorsList.length ≤ K) =
      (Icc 1 y).filter (fun v => K < v.primeFactorsList.length) := by
    apply filter_congr; intro v _; omega
  rw [hnot, Nat.card_Icc] at hsplit
  have htail := ht y hyN
  -- real arithmetic
  have hev' : ((((Icc 1 y).filter (fun v => v.primeFactorsList.length ≤ K)).card : ℕ) : ℝ) ≤
      (rr N K x : ℝ) + P := by
    have : ((Icc 1 y).filter (fun v => v.primeFactorsList.length ≤ K)).card ≤ rr N K x + P := by
      unfold rr; omega
    exact_mod_cast this
  have hsplit' : ((((Icc 1 y).filter (fun v => v.primeFactorsList.length ≤ K)).card : ℕ) : ℝ) +
      ((((Icc 1 y).filter (fun v => K < v.primeFactorsList.length)).card : ℕ) : ℝ) = (y : ℝ) := by
    have : ((Icc 1 y).filter (fun v => v.primeFactorsList.length ≤ K)).card +
      ((Icc 1 y).filter (fun v => K < v.primeFactorsList.length)).card = y := by omega
    exact_mod_cast this
  have hyR : (y : ℝ) = (C N x : ℝ) + (P : ℝ) - 1 := by
    have : y + 1 = C N x + P := by omega
    have : ((y + 1 : ℕ) : ℝ) = ((C N x + P : ℕ) : ℝ) := by rw [this]
    push_cast at this; linarith
  have hPR : (P : ℝ) = ∑ d ∈ x.properDivisors, (C N d : ℝ) := by rw [hP]; push_cast; rfl
  rw [← hPR]
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hε1 : ε * (y : ℝ) ≥ 0 := by positivity
  -- (1 - ε) y ≤ rr + P
  have key : (1 - ε) * (y : ℝ) ≤ (rr N K x : ℝ) + P := by nlinarith
  have hC0 : (0 : ℝ) ≤ C N x := Nat.cast_nonneg _
  nlinarith

/-- `Σ_{x ≤ N+1} P(x)/x ≤ hN · Hr`. -/
theorem sum_P_le (N : ℕ) :
    ∑ x ∈ Icc 1 (N + 1), (∑ d ∈ x.properDivisors, (C N d : ℝ)) / x ≤ hN N * Hr N := by
  have e : ∑ x ∈ Icc 1 (N + 1), (∑ d ∈ x.properDivisors, (C N d : ℝ)) / x =
      ∑ x ∈ Icc 1 (N + 1), ∑ d ∈ x.properDivisors, (C N d : ℝ) / x := by
    apply sum_congr rfl; intro x _; rw [sum_div]
  rw [e, FactorCounting.Num.double_sum_swap (N + 1) (fun d n => (C N d : ℝ) / n)]
  unfold Hr
  rw [mul_sum]
  calc ∑ d ∈ Icc 1 ((N + 1) / 2), ∑ m ∈ Icc 2 ((N + 1) / d), (C N d : ℝ) / ((d * m : ℕ) : ℝ)
      ≤ ∑ d ∈ Icc 1 ((N + 1) / 2), hN N * ((C N d : ℝ) / d) := by
        apply sum_le_sum
        intro d hd
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
        have e2 : ∑ m ∈ Icc 2 ((N + 1) / d), (C N d : ℝ) / ((d * m : ℕ) : ℝ) =
            ((C N d : ℝ) / d) * ∑ m ∈ Icc 2 ((N + 1) / d), (1 : ℝ) / m := by
          rw [mul_sum]; apply sum_congr rfl; intro m _; push_cast; field_simp
        rw [e2, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold hN
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm; simp only [mem_Icc] at hm ⊢
          exact ⟨by omega, hm.2.trans (Nat.div_le_self _ _)⟩
        · intro _ _ _; positivity
    _ ≤ ∑ d ∈ Icc 1 (N + 1), hN N * ((C N d : ℝ) / d) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd; simp only [mem_Icc] at hd ⊢; exact ⟨hd.1, by omega⟩
        · intro d _ _; have := hN_nonneg N; positivity

/-- **Extraction** (note 13, 5.1). -/
theorem extraction {N K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hεh : ε * hN N ≤ 1 / 4)
    (ht : Tail N K ε) :
    Hr N ≤ 2 * ∑ x ∈ Icc 1 (N + 1), (rr N K x : ℝ) / x + 2 * hN N := by
  have hsum : ∑ x ∈ Icc 1 (N + 1), (1 - ε) * (C N x : ℝ) / x ≤
      ∑ x ∈ Icc 1 (N + 1), (ε * (∑ d ∈ x.properDivisors, (C N d : ℝ)) / x + (rr N K x : ℝ) / x + 1 / x) := by
    apply sum_le_sum
    intro x hx
    have hx1 := (mem_Icc.mp hx).1
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
    have h := extract_one hx1 hε ht (N := N) (K := K)
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right h hxpos.le
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have e1 : ∑ x ∈ Icc 1 (N + 1), (1 - ε) * (C N x : ℝ) / x = (1 - ε) * Hr N := by
    unfold Hr; rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  have e2 : ∑ x ∈ Icc 1 (N + 1), ε * (∑ d ∈ x.properDivisors, (C N d : ℝ)) / x =
      ε * ∑ x ∈ Icc 1 (N + 1), (∑ d ∈ x.properDivisors, (C N d : ℝ)) / x := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  rw [e1, e2] at hsum
  have hP := sum_P_le N
  have hHr : 0 ≤ Hr N := by unfold Hr; positivity
  have h3 : ε * ∑ x ∈ Icc 1 (N + 1), (∑ d ∈ x.properDivisors, (C N d : ℝ)) / x ≤ ε * (hN N * Hr N) :=
    mul_le_mul_of_nonneg_left hP hε
  have h4 : ε * (hN N * Hr N) ≤ 1 / 4 * Hr N := by
    have : ε * (hN N * Hr N) = (ε * hN N) * Hr N := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hεh hHr
  have e3 : ∑ x ∈ Icc 1 (N + 1), (1 : ℝ) / x = hN N := rfl
  rw [e3] at hsum
  have h5 : ε * Hr N ≤ 1 / 4 * Hr N := mul_le_mul_of_nonneg_right hε4 hHr
  linarith

theorem rr_le_C (N K x : ℕ) : rr N K x ≤ C N x := by
  unfold rr C
  apply card_le_card
  intro t ht
  simp only [mem_filter, mem_Icc, mem_range] at ht ⊢
  exact ⟨by omega, ht.2.1⟩

/-- The second successors of low-rank first successors sit at distinct positions with small values. -/
theorem rr_sum_le {N K Q : ℕ}
    (hQ : ∀ y, 1 ≤ y → y.primeFactorsList.length ≤ K → Return.F (N + 1) y ≤ Q) :
    ∑ x ∈ Icc 1 (N + 1), rr N K x ≤ AN (N + 2) Q := by
  classical
  set E := (Icc 1 N).filter (fun t => (A (t + 1)).primeFactorsList.length ≤ K) with hE
  have hfib := card_eq_sum_card_fiberwise (f := A) (s := E) (t := Icc 1 (N + 1)) (by
    intro t ht
    simp only [hE, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨FactorCounting.Occupancy.A_pos t, by have := A_le t; omega⟩)
  have heq : ∑ x ∈ Icc 1 (N + 1), rr N K x = E.card := by
    rw [hfib]
    apply sum_congr rfl
    intro x _
    unfold rr
    rw [hE, filter_filter]
    congr 1
    apply filter_congr
    intro t _
    exact and_comm
  rw [heq]
  unfold AN Cs
  apply card_le_card_of_injOn (fun t => t + 2)
  · intro t ht
    simp only [hE, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
    have e := succ_F (t + 1) (by omega)
    rw [show t + 1 + 1 = t + 2 from rfl] at e
    have hm := Return.F_mono (A (t + 1)) (show t + 1 ≤ N + 1 by omega)
    have hq := hQ (A (t + 1)) (FactorCounting.Occupancy.A_pos _) ht.2
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, by omega⟩
  · intro t _ t' _ he; simp only at he; omega

/-- `Σ_{x ≤ Q} C x / x ≤ Q^{9/10} Σ_{x ≤ Q} C x x^{-19/10}`. -/
theorem harm_le_rpow (N Q : ℕ) :
    ∑ x ∈ Icc 1 Q, (C N x : ℝ) / x ≤ (Q : ℝ) ^ ((9 : ℝ) / 10) * ∑ x ∈ Icc 1 Q, (C N x : ℝ) * (x : ℝ) ^ (-((19 : ℝ) / 10)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
  have hxQ : (x : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hx).2
  have hxpos : (0 : ℝ) < x := by linarith
  have e : (1 : ℝ) / x = (x : ℝ) ^ ((9 : ℝ) / 10) * (x : ℝ) ^ (-((19 : ℝ) / 10)) := by
    rw [← Real.rpow_add hxpos, show (9 : ℝ) / 10 + -((19 : ℝ) / 10) = -1 by norm_num, Real.rpow_neg_one,
      one_div]
  have h1 : (x : ℝ) ^ ((9 : ℝ) / 10) ≤ (Q : ℝ) ^ ((9 : ℝ) / 10) :=
    Real.rpow_le_rpow hxpos.le hxQ (by norm_num)
  have hC : (0 : ℝ) ≤ C N x := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (x : ℝ) ^ (-((19 : ℝ) / 10)) := by positivity
  rw [div_eq_mul_one_div, e]
  calc (C N x : ℝ) * ((x : ℝ) ^ ((9 : ℝ) / 10) * (x : ℝ) ^ (-((19 : ℝ) / 10)))
      = (x : ℝ) ^ ((9 : ℝ) / 10) * ((C N x : ℝ) * (x : ℝ) ^ (-((19 : ℝ) / 10))) := by ring
    _ ≤ (Q : ℝ) ^ ((9 : ℝ) / 10) * ((C N x : ℝ) * (x : ℝ) ^ (-((19 : ℝ) / 10))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Transfer** (note 13, 5.1). -/
theorem transfer {N K K₀ Q : ℕ} {ε : ℝ} (hQ1 : 1 ≤ Q) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hεh : ε * hN N ≤ 1 / 4) (ht : Tail N K ε) (ht0 : Tail N K₀ (1 / 34)) (ht2 : Tail (N + 2) K₀ (1 / 34))
    (hQ : ∀ y, 1 ≤ y → y.primeFactorsList.length ≤ K → Return.F (N + 1) y ≤ Q) :
    Hr N ≤ 2 * ((Q : ℝ) ^ ((9 : ℝ) / 10) * ((Bc N K₀ + Bc (N + 2) K₀) * Zs)) + 2 * hN N := by
  have hex := extraction hε hε4 hεh ht
  -- split the weighted sum at Q
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hsplit : ∑ x ∈ Icc 1 (N + 1), (rr N K x : ℝ) / x ≤
      ∑ x ∈ Icc 1 Q, (C N x : ℝ) / x + (∑ x ∈ Icc 1 (N + 1), (rr N K x : ℝ)) / Q := by
    rw [sum_div]
    have hterm : ∀ x ∈ Icc 1 (N + 1), (rr N K x : ℝ) / x ≤
        (if x ≤ Q then (C N x : ℝ) / x else 0) + (rr N K x : ℝ) / Q := by
      intro x hx
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
      have hr0 : (0 : ℝ) ≤ rr N K x := Nat.cast_nonneg _
      split_ifs with h
      · have : (rr N K x : ℝ) ≤ C N x := by exact_mod_cast rr_le_C N K x
        have : (rr N K x : ℝ) / x ≤ (C N x : ℝ) / x := div_le_div_of_nonneg_right this (by linarith)
        have : 0 ≤ (rr N K x : ℝ) / Q := by positivity
        linarith
      · have hxQ : (Q : ℝ) ≤ x := by exact_mod_cast (show Q ≤ x by omega)
        rw [zero_add]
        exact div_le_div_of_nonneg_left hr0 hQpos hxQ
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib]
    apply add_le_add _ le_rfl
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢; omega
    · intro x _ _; positivity
  have hrr : (∑ x ∈ Icc 1 (N + 1), (rr N K x : ℝ)) ≤ AN (N + 2) Q := by
    have := rr_sum_le hQ (N := N); exact_mod_cast this
  have hAN : (AN (N + 2) Q : ℝ) / Q ≤ ∑ x ∈ Icc 1 Q, (C (N + 2) x : ℝ) / x := by
    rw [AN_eq_Icc, Nat.cast_sum, sum_div]
    apply sum_le_sum
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
    have hxQ : (x : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hx).2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hxQ
  have h1 := (harm_le_rpow N Q).trans (mul_le_mul_of_nonneg_left (dir19 ht0 Q) (by positivity))
  have h2 := (harm_le_rpow (N + 2) Q).trans (mul_le_mul_of_nonneg_left (dir19 ht2 Q) (by positivity))
  have h3 : (∑ x ∈ Icc 1 (N + 1), (rr N K x : ℝ)) / Q ≤ (AN (N + 2) Q : ℝ) / Q :=
    div_le_div_of_nonneg_right hrr hQpos.le
  have hRw : ∑ x ∈ Icc 1 (N + 1), (rr N K x : ℝ) / x ≤
      (Q : ℝ) ^ ((9 : ℝ) / 10) * ((Bc N K₀ + Bc (N + 2) K₀) * Zs) := by
    have e : (Q : ℝ) ^ ((9 : ℝ) / 10) * ((Bc N K₀ + Bc (N + 2) K₀) * Zs) =
        (Q : ℝ) ^ ((9 : ℝ) / 10) * (Bc N K₀ * Zs) + (Q : ℝ) ^ ((9 : ℝ) / 10) * (Bc (N + 2) K₀ * Zs) := by ring
    rw [e]; linarith
  linarith

/-- `H_G` as a sum over values. -/
theorem HG_eq (N K : ℕ) :
    ((HG N (fun n => n.primeFactorsList.length ≤ K) : ℚ) : ℝ) =
      ∑ x ∈ (Icc 1 (N + 1)).filter (fun n => n.primeFactorsList.length ≤ K), (C N x : ℝ) / x := by
  unfold HG C
  push_cast
  rw [← sum_fiberwise_of_maps_to (s := (range (N + 1)).filter (fun j => (A j).primeFactorsList.length ≤ K))
    (t := (Icc 1 (N + 1)).filter (fun n => n.primeFactorsList.length ≤ K)) (g := A)
    (f := fun j => (1 : ℝ) / A j)]
  · apply sum_congr rfl
    intro x hx
    rw [sum_congr rfl (g := fun _ => (1 : ℝ) / x) (fun j hj => by rw [(mem_filter.mp hj).2])]
    rw [sum_const, nsmul_eq_mul, mul_one_div, filter_filter]
    congr 3
    apply filter_congr
    intro j _
    have hxK := (mem_filter.mp hx).2
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by rw [h]; exact hxK, h⟩
  · intro j hj
    have hj' := mem_filter.mp (mem_coe.mp hj)
    have hjN := mem_range.mp hj'.1
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨FactorCounting.Occupancy.A_pos j, by have := A_le j; omega⟩, hj'.2⟩)

/-- **Low-rank mass** (note 13, 5.2). -/
theorem HG_le {N K K₀ : ℕ} (ht0 : Tail N K₀ (1 / 34)) :
    ((HG N (fun n => n.primeFactorsList.length ≤ K) : ℚ) : ℝ) ≤
      Bc N K₀ * ∑ r ∈ range (K + 1), ((17 / 4 : ℝ) * ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) ^ r := by
  rw [HG_eq]
  have hle := FactorCounting.Num.sum_Omega_le_le (17 / 4) (by norm_num) (N + 1) K
  calc ∑ x ∈ (Icc 1 (N + 1)).filter (fun n => n.primeFactorsList.length ≤ K), (C N x : ℝ) / x
      ≤ ∑ x ∈ (Icc 1 (N + 1)).filter (fun n => n.primeFactorsList.length ≤ K),
          Bc N K₀ * (FactorCounting.Num.Ymaj (17 / 4) x / x) := by
        apply sum_le_sum
        intro x hx
        have hx1 := (mem_Icc.mp (mem_filter.mp hx).1).1
        have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (env ht0 x hx1) hxpos.le
    _ = Bc N K₀ * ∑ x ∈ (Icc 1 (N + 1)).filter (fun n => n.primeFactorsList.length ≤ K),
          FactorCounting.Num.Ymaj (17 / 4) x / x := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Bc_nonneg N K₀)

end FactorCounting.Final
